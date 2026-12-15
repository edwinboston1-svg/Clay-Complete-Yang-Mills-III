/-
  Aperanton.TheOutsideLimitOnEveryFlatTestIsFixedByItsLatticeMoments4D
  Every flat test of the outside statement of the continuum limit is, in every seminorm of that
  statement, a limit of finite complex combinations of tensors of separated families.  A family
  with the clauses of that statement is therefore fixed on every flat test by its values on the
  tensors of separated families, and the limit of the outside statement is on every flat test a
  limit of finite combinations of the lattice moments of separated families.
-/
import Aperanton.FlatTestsOfTheOutsideStatementAreLimitsOfTestsCarriedByDistinctPoints4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The outside limit on every flat test is fixed by its lattice moments

## What it proves
* `LO0` (`seminorm_sub_le`, `flat_sub`): the seminorm of a difference of smooth tests is at most
  the sum of the seminorms, and a difference of flat tests is flat.
* `LO1` (`exists_sepSpan_near_of_flat`): **THE DENSITY.** FOR a flat test `F`, every order `k`
  and every `ε > 0`: some `G` in the complex span `SepSpan n` of the tensors of the separated
  families has `WilsonOS.seminorm k (F - G) ≤ ε`.
* `LO2` (`eq_on_flat_of_eq_on_separated`): **THE UNIQUENESS.** Two families with
  `WilsonOS.EuclideanAxioms` that agree on the tensors of the separated families agree on every
  flat test.
* `LO3` (`lattice_origin_of_flat`): **THE LATTICE ORIGIN.** FROM the clauses of the outside
  statement for one limit `S`: for every flat test `F` of `N + 1` points and every `ε > 0`, one
  finite complex combination of the lattice moments of separated families is, from some cutoff
  on, within `ε` of `S F`.
* `LO4` (`outside_limits_are_fixed_by_the_lattice`): FROM the outside statement for SU(2): for
  every admitted `L` and `g₀` one limit `S` with the clauses of `OutsideLimitData`, the lattice
  origin `LO3` on every flat test, and the uniqueness `LO2` against every family with the clauses
  of `WilsonOS.EuclideanAxioms`.

## Its use
The values of the limit of the outside statement on the tests of that statement are not an
extension chosen beyond the lattice: the lattice moments of separated families fix them.

## From which hypotheses
`LO0`, `LO1`: none beyond the ones named.  `LO2`: the clauses `normalized`, `linear` and `growth`
of the two families.  `LO3`: `OutsideLimitData`.  `LO4`: the outside statement
`Wilson.ContinuumLimitFor (specialUnitary 2)`.  Both are hypotheses in this library.
-/

namespace Aperanton.OutsideLatticeOrigin

open Filter Topology Set MeasureTheory
open scoped ContDiff ENNReal
open YangMills YangMills.Wilson
open Aperanton.OutsideFlat Aperanton.OutsidePairing Aperanton.OutsideGrowth
open Aperanton.OutsideNonTrivial Aperanton.OutsideDerivatives Aperanton.OutsideDense
open Aperanton.OutsideCutoff Aperanton.OutsideGap

noncomputable section

variable {n : ℕ}

/-- **`LO0`.** The seminorm of a difference of smooth tests. -/
theorem seminorm_sub_le {k : ℕ} {A B : WilsonOS.Test n} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) :
    WilsonOS.seminorm k (A - B) ≤ WilsonOS.seminorm k A + WilsonOS.seminorm k B := by
  have key : ∀ (x : WilsonOS.Config n) (α : WilsonOS.Index n), (∑ i, ∑ μ, α i μ) ≤ k →
      ENNReal.ofReal ((1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) *
        ‖WilsonOS.partialDeriv α (A - B) x‖) ≤
        WilsonOS.seminorm k A + WilsonOS.seminorm k B := by
    intro x α hα
    rw [partialDeriv_sub α hA hB]
    have hw : 0 ≤ (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) := by positivity
    have h1 : (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) *
        ‖(WilsonOS.partialDeriv α A - WilsonOS.partialDeriv α B) x‖ ≤
        (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) * ‖WilsonOS.partialDeriv α A x‖ +
          (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) * ‖WilsonOS.partialDeriv α B x‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hw (norm_nonneg _))]
    exact add_le_add (le_seminorm k A x α hα) (le_seminorm k B x α hα)
  have hdef : WilsonOS.seminorm k (A - B) =
      ⨆ (x : WilsonOS.Config n) (α : WilsonOS.Index n) (_ : (∑ i, ∑ μ, α i μ) ≤ k),
        ENNReal.ofReal ((1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) *
          ‖WilsonOS.partialDeriv α (A - B) x‖) := rfl
  rw [hdef]
  exact iSup_le fun x => iSup_le fun α => iSup_le fun hα => key x α hα

/-- **`LO0`.** A difference of flat tests is flat. -/
theorem flat_sub {A B : WilsonOS.Test n} (hA : WilsonOS.Flat A) (hB : WilsonOS.Flat B) :
    WilsonOS.Flat (A - B) := by
  change WilsonOS.FlatOutside _ (A - B)
  refine ⟨hA.1.sub hB.1, fun k hk => ?_, fun x hx α => ?_⟩
  · exact lt_of_le_of_lt (seminorm_sub_le hA.1 hB.1)
      (ENNReal.add_lt_top.mpr ⟨hA.2.1 k hk, hB.2.1 k hk⟩)
  · rw [partialDeriv_sub α hA.1 hB.1, Pi.sub_apply, hA.2.2 x hx α, hB.2.2 x hx α, sub_zero]

/-- **`LO1`. THE DENSITY.** A flat test of the outside statement is, in every seminorm of that
statement, a limit of finite complex combinations of tensors of separated families. -/
theorem exists_sepSpan_near_of_flat {F : WilsonOS.Test n} (hF : WilsonOS.Flat F) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G ∈ SepSpan n, WilsonOS.seminorm k (F - G) ≤ ENNReal.ofReal ε := by
  obtain ⟨G₁, hG₁, hb₁⟩ := exists_carriedInj_near_of_flat hF k (half_pos hε)
  obtain ⟨G, hG, hb⟩ := exists_sepSpan_near hG₁ k (half_pos hε)
  refine ⟨G, hG, ?_⟩
  have hGc := carriedInj_of_mem_sepSpan hG
  have hsplit : F - G = (F - G₁) + (G₁ - G) := by abel
  rw [hsplit]
  refine (seminorm_add_le (hF.1.sub hG₁.1) (hG₁.1.sub hGc.1)).trans ?_
  have hsum : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [hsum]
  exact add_le_add hb₁ hb

variable {S S' : WilsonOS.Family}

/-- **`LO2`. THE UNIQUENESS.** Two families with the clauses of the outside statement that agree
on the tensors of the separated families agree on every flat test. -/
theorem eq_on_flat_of_eq_on_separated (hS : WilsonOS.EuclideanAxioms S)
    (hS' : WilsonOS.EuclideanAxioms S')
    (h : ∀ (N : ℕ) (f : Fin N → Point → ℝ), Separated f →
      S N (WilsonOS.tensor f) = S' N (WilsonOS.tensor f))
    {N : ℕ} {F : WilsonOS.Test N} (hF : WilsonOS.Flat F) : S N F = S' N F := by
  cases N with
  | zero => rw [hS.normalized, hS'.normalized]
  | succ m =>
    obtain ⟨k, Cm, hCm, hb⟩ := growth_form hS m
    obtain ⟨k', Cm', hCm', hb'⟩ := growth_form hS' m
    have key : ∀ e : ℝ, 0 < e → ‖S (m + 1) F - S' (m + 1) F‖ ≤ (Cm + Cm') * e := by
      intro e he
      obtain ⟨G, hG, hGb⟩ := exists_sepSpan_near_of_flat hF (max k k') he
      have hGf := flat_of_carriedInj (carriedInj_of_mem_sepSpan hG)
      have hFG := flat_sub hF hGf
      have e1 : ‖S (m + 1) (F - G)‖ ≤ Cm * e :=
        hb _ hFG e he.le ((seminorm_mono (le_max_left k k') _).trans hGb)
      have e2 : ‖S' (m + 1) (F - G)‖ ≤ Cm' * e :=
        hb' _ hFG e he.le ((seminorm_mono (le_max_right k k') _).trans hGb)
      have hSG : S (m + 1) G = S' (m + 1) G := S_eq_on_sepSpan hS hS' (h (m + 1)) hG
      have h1 : S (m + 1) F = S (m + 1) (F - G) + S (m + 1) G := by
        rw [← S_add hS (m + 1) hFG hGf, sub_add_cancel]
      have h2 : S' (m + 1) F = S' (m + 1) (F - G) + S' (m + 1) G := by
        rw [← S_add hS' (m + 1) hFG hGf, sub_add_cancel]
      rw [h1, h2, hSG, add_sub_add_right_eq_sub, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add e1 e2)
    have hzero : ‖S (m + 1) F - S' (m + 1) F‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun e he => ?_
      rw [zero_add]
      have hpos : 0 < Cm + Cm' + 1 := by positivity
      refine (key (e / (Cm + Cm' + 1)) (div_pos he hpos)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      nlinarith [mul_nonneg (add_nonneg hCm hCm') he.le]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- **`LO3`. THE LATTICE ORIGIN.** FROM the clauses of the outside statement for one limit `S`:
for every flat test `F` and every `ε > 0`, one finite complex combination of the lattice moments
of separated families is, from some cutoff on, within `ε` of `S F`. -/
theorem lattice_origin_of_flat {L M : ℕ+} {g₀ : ℝ} {K m : ℕ → ℕ+} {v : ℕ → ℕ → ℕ+}
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S) {N : ℕ}
    {F : WilsonOS.Test (N + 1)} (hF : WilsonOS.Flat F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (a : Fin p → ℂ) (f : Fin p → Fin (N + 1) → Point → ℝ),
      (∀ c, Separated (f c)) ∧ ∀ᶠ j in atTop,
        ‖S (N + 1) F - ∑ c, a c * (centeredMoment (specialUnitary 2) L (m j) (K j)
          ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ (f c) : ℂ)‖ < ε := by
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, hS, -⟩ := hD'
  obtain ⟨k, Cm, hCm, hb⟩ := growth_form hS N
  have hpos : 0 < 2 * (Cm + 1) := by positivity
  obtain ⟨G₁, hG₁, hb₁⟩ := exists_carriedInj_near_of_flat hF k (div_pos hε hpos)
  have hG₁f := flat_of_carriedInj hG₁
  have hFG := flat_sub hF hG₁f
  have e1 : ‖S (N + 1) (F - G₁)‖ ≤ Cm * (ε / (2 * (Cm + 1))) :=
    hb _ hFG _ (div_pos hε hpos).le hb₁
  have e1' : ‖S (N + 1) F - S (N + 1) G₁‖ < ε / 2 := by
    have h1 : S (N + 1) F = S (N + 1) (F - G₁) + S (N + 1) G₁ := by
      rw [← S_add hS (N + 1) hFG hG₁f, sub_add_cancel]
    rw [h1, add_sub_cancel_right]
    refine e1.trans_lt ?_
    rw [← mul_div_assoc, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  obtain ⟨p, a, f, hf, hev⟩ := lattice_origin_of_carriedInj hD hG₁ (half_pos hε)
  refine ⟨p, a, f, hf, hev.mono fun j hj => ?_⟩
  have htri : S (N + 1) F - ∑ c, a c * (centeredMoment (specialUnitary 2) L (m j) (K j)
      ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ (f c) : ℂ) =
      (S (N + 1) F - S (N + 1) G₁) +
        (S (N + 1) G₁ - ∑ c, a c * (centeredMoment (specialUnitary 2) L (m j) (K j)
          ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ (f c) : ℂ)) := by
    ring
  rw [htri]
  refine (norm_add_le _ _).trans_lt ?_
  linarith

/-- **`LO4`.** FROM the outside statement for SU(2): for every admitted `L` and `g₀` there is one
limit `S` with the clauses of `OutsideLimitData` whose value on every flat test is a limit of
finite combinations of the lattice moments of separated families, and which is the only family
with the clauses of `WilsonOS.EuclideanAxioms` that has its values on the tensors of the separated
families. -/
theorem outside_limits_are_fixed_by_the_lattice (hOut : ContinuumLimitFor (specialUnitary 2)) :
    ∃ L₀ : ℕ, ∀ L : ℕ+, Odd (L : ℕ) → L₀ ≤ (L : ℕ) →
      ∃ (M : ℕ+) (δ : ℝ), 8 ≤ physicalSide L M ∧ 0 < δ ∧
        ∀ g₀ ∈ Set.Ioo (0 : ℝ) δ, ∃ (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family),
          OutsideLimitData (specialUnitary 2) L M g₀ K m v S ∧
          (∀ (N : ℕ) (F : WilsonOS.Test (N + 1)), WilsonOS.Flat F → ∀ ε : ℝ, 0 < ε →
            ∃ (p : ℕ) (a : Fin p → ℂ) (f : Fin p → Fin (N + 1) → Point → ℝ),
              (∀ c, Separated (f c)) ∧ ∀ᶠ j in atTop,
                ‖S (N + 1) F - ∑ c, a c * (centeredMoment (specialUnitary 2) L (m j) (K j)
                  ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ (f c) : ℂ)‖ < ε) ∧
          (∀ S' : WilsonOS.Family, WilsonOS.EuclideanAxioms S' →
            (∀ (N : ℕ) (f : Fin N → Point → ℝ), Separated f →
              S' N (WilsonOS.tensor f) = S N (WilsonOS.tensor f)) →
            ∀ (N : ℕ) (F : WilsonOS.Test N), WilsonOS.Flat F → S' N F = S N F) := by
  obtain ⟨L₀, h⟩ := outsideLimitData_of_continuumLimitFor hOut
  refine ⟨L₀, fun L ho hL => ?_⟩
  obtain ⟨M, δ, h8, hδ, hmain⟩ := h L ho hL
  refine ⟨M, δ, h8, hδ, fun g₀ hg₀ => ?_⟩
  obtain ⟨K, m, v, S, hD⟩ := hmain g₀ hg₀
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, hS, -⟩ := hD'
  exact ⟨K, m, v, S, hD, fun N F hF ε hε => lattice_origin_of_flat hD hF hε,
    fun S' hS' hagree N F hF => eq_on_flat_of_eq_on_separated hS' hS hagree hF⟩

end

end Aperanton.OutsideLatticeOrigin
