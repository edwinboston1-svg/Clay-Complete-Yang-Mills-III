/-
  Aperanton/ColdBoxWeightedHotEnd4D.lean -- the largest sector under the weighted test; (W) contains
  (B); the weighted test has a hot end.

  Rows P8.5, K7.4 and K8 of the Clay spec page's section 74 (staked alone, `8ac3dc44d3`,
  2026-11-18 16:20 EST, before any line of this file).  The objects are those of
  `SectorPurityOptions`, `ColdBoxCompanionSpecs4D` and `ColdBoxOptionEvaluation4D`.

  P8.5  In a finite family with `n` sectors a sector whose weight is the largest weighs at least
        `1/n`; under (W) at `ε` its purity is at least `1 − n ε`.
  K7.4  (W) CONTAINS (B): for the family of the kernel (any group, any representation, twists of
        sign type over `A`, `β ≥ 0`, every side) the sector of the trivial character weighs at
        least `1 / card A`; under (W) at `ε` its purity is at least `1 − card A · ε`; so (W) at
        `ε` with `card A · ε < 1` gives (B) at `−log (1 − card A · ε)`.
  K8    THE WEIGHTED TEST HAS A HOT END: for SU(2) with its fundamental carrier, every side `L`
        and every `ε < 1/8`, there is a coupling above which the box of side `L` is not cold in
        the weighted mean at `ε`; and not cold sector by sector at `ε` when `1 − exp (−ε) < 1/8`.
        From K7.4 and `CentreFluxSU2Hot4D.su2NeutralDefect_hot` (seat iii-6f; the hot growth of
        the swap defect of SU(2) is the neutral sector's).

  A HOT-END STATEMENT.  It gives no cold box, no light flux and no pure sector at any coupling.
  The four-dimensional continuum gap is not proved.
-/
import Aperanton.ColdBoxOptionEvaluation4D
import Aperanton.CentreFluxSU2Hot4D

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

/-! ## P8.5. The largest sector -/

/-- **P8.5**: a sector whose weight is the largest weighs at least `1 / card`. -/
theorem inv_card_le_weight_of_max {h : ι → ℝ} (hH : 0 < ∑ k, h k) {q₀ : ι}
    (hmax : ∀ q, weight h q ≤ weight h q₀) : (Fintype.card ι : ℝ)⁻¹ ≤ weight h q₀ := by
  have hsum : ∑ q, weight h q = 1 := sum_weight hH
  have hle : ∑ q, weight h q ≤ (Finset.univ : Finset ι).card • weight h q₀ :=
    Finset.sum_le_card_nsmul _ _ _ fun q _ ↦ hmax q
  rw [hsum, Finset.card_univ, nsmul_eq_mul] at hle
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (card_pos_of_sum_pos hH)
  rw [inv_eq_one_div, div_le_iff₀ hcard, mul_comm]
  exact hle

/-- **P8.5**: under (W) at `ε` a sector whose weight is the largest has the purity at least
`1 − card · ε`. -/
theorem secPurity_ge_of_weightedCold_of_max {h f : ι → ℝ} (hh : ∀ q, 0 ≤ h q)
    (hfh : ∀ q, f q ≤ h q ^ 2) (hH : 0 < ∑ k, h k) {ε : ℝ} (hW : WeightedCold h f ε) {q₀ : ι}
    (hmax : ∀ q, weight h q ≤ weight h q₀) :
    1 - (Fintype.card ι : ℝ) * ε ≤ secPurity h f q₀ := by
  have hw := inv_card_le_weight_of_max hH hmax
  have h1 := weight_mul_impurity_le hh hfh hW q₀
  have hp1 : 0 ≤ 1 - secPurity h f q₀ := sub_nonneg.mpr (secPurity_le_one hfh q₀)
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (card_pos_of_sum_pos hH)
  have h3 : (Fintype.card ι : ℝ)⁻¹ * (1 - secPurity h f q₀) ≤ ε :=
    (mul_le_mul_of_nonneg_right hw hp1).trans h1
  have h4 : 1 - secPurity h f q₀ ≤ (Fintype.card ι : ℝ) * ε := by
    have h5 := mul_le_mul_of_nonneg_left h3 hcard.le
    rw [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul] at h5
    exact h5
  linarith

end

end Aperanton.SectorPurity

namespace Aperanton.ColdBoxCompanionSpecs4D

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorPurity

noncomputable section

/-! ## K7.4. (W) contains (B) -/

section Neutral

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

variable {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}

/-- **K7.4**: the sector of the trivial character weighs at least `1 / card A`. -/
theorem weight_zero_ge_inv_card (β : ℝ) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G}
    (hτ0 : τ 0 = 1) : (Fintype.card A : ℝ)⁻¹ ≤ weight (secH G R β L τ) 0 := by
  have h := inv_card_le_weight_of_max (sum_secH_pos G R β L hτ0) (q₀ := (0 : AddChar A ℂ))
    fun ψ ↦ weight_le_weight_zero G R β L hτ0 ψ
  rw [AddChar.card_eq] at h
  exact h

/-- **K7.4, (W) CONTAINS (B).** Under (W) at `ε` the sector of the trivial character has the
purity at least `1 − card A · ε`. -/
theorem neutral_purity_ge_of_weightedCold (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (T : SignTwists G R A) {ε : ℝ}
    (hW : WeightedCold (secH G R β L T.τ) (secF G R β L T.τ) ε) :
    1 - (Fintype.card A : ℝ) * ε ≤
      secPurity (secH G R β L T.τ) (secF G R β L T.τ) 0 := by
  have h := secPurity_ge_of_weightedCold_of_max (fun ψ ↦ secH_nonneg G R hβ L T ψ)
    (fun ψ ↦ secF_le_sq G R hβ L T ψ) (sum_secH_pos G R β L T.hτ0) hW
    (q₀ := (0 : AddChar A ℂ)) fun ψ ↦ weight_le_weight_zero G R β L T.hτ0 ψ
  rw [AddChar.card_eq] at h
  exact h

/-- **K7.4**: (W) at `ε` with `card A · ε < 1` gives (B) at `−log (1 − card A · ε)`. -/
theorem sectorCold_zero_of_weightedCold (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (T : SignTwists G R A) {ε : ℝ}
    (hW : WeightedCold (secH G R β L T.τ) (secF G R β L T.τ) ε)
    (hε : (Fintype.card A : ℝ) * ε < 1) :
    SectorCold (secH G R β L T.τ) (secF G R β L T.τ) 0
      (-Real.log (1 - (Fintype.card A : ℝ) * ε)) := by
  have hpos : 0 < 1 - (Fintype.card A : ℝ) * ε := by linarith
  unfold SectorCold
  rw [neg_neg, Real.exp_log hpos]
  exact neutral_purity_ge_of_weightedCold G R hβ L T hW

end Neutral

/-! ## K8. The weighted test has a hot end -/

section SU2Hot

open Aperanton.CentreFluxSU2Hot4D

/-- **K8, THE WEIGHTED TEST HAS A HOT END.** For SU(2), every side and every `ε < 1/8`, there
is a coupling above which the box is not cold in the weighted mean at `ε`. -/
theorem su2_not_weightedCold_hot (L : ℕ) [NeZero L] {ε : ℝ} (hε : ε < 1 / 8) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
      ¬ WeightedCold (secH SU2Group su2FundRep β L su2Twist)
        (secF SU2Group su2FundRep β L su2Twist) ε := by
  obtain ⟨c, hc, hhot⟩ := su2NeutralDefect_hot L
  have h8 : 0 < 1 - 8 * ε := by linarith
  have hcpos : 0 < c * (1 - 8 * ε) := mul_pos hc h8
  refine ⟨max 1 (1 / (c * (1 - 8 * ε))) + 1, fun β hβ hW ↦ ?_⟩
  have hβ1 : 1 ≤ β := by
    have h := le_max_left (1 : ℝ) (1 / (c * (1 - 8 * ε)))
    linarith
  have hβ2 : 1 / (c * (1 - 8 * ε)) < β := by
    have h := le_max_right (1 : ℝ) (1 / (c * (1 - 8 * ε)))
    linarith
  have hβ0 : (0 : ℝ) ≤ β := by linarith
  -- (W) gives the purity of the trivial sector
  have hp := neutral_purity_ge_of_weightedCold SU2Group su2FundRep hβ0 L su2SignTwists hW
  have hcard : (Fintype.card SU2Twists : ℝ) = 8 := by
    rw [card_su2Twists]
    norm_num
  rw [hcard] at hp
  -- hence the neutral defect is at most `−log (1 − 8 ε)`
  have hB : SectorCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) 0 (-Real.log (1 - 8 * ε)) := by
    unfold SectorCold
    rw [neg_neg, Real.exp_log h8]
    exact hp
  have hD : su2NeutralDefect β L ≤ -Real.log (1 - 8 * ε) :=
    (sectorCold_zero_iff_neutral_defect_le SU2Group su2FundRep β L su2Twist _).mp hB
  have hexp : Real.exp (su2NeutralDefect β L) ≤ (1 - 8 * ε)⁻¹ := by
    calc Real.exp (su2NeutralDefect β L) ≤ Real.exp (-Real.log (1 - 8 * ε)) :=
          Real.exp_le_exp.mpr hD
      _ = (1 - 8 * ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log h8]
  -- against the hot growth of the neutral defect
  have h1 := hhot β hβ1
  have hsq : 1 ≤ Real.sqrt β := Real.one_le_sqrt.mpr hβ1
  have h2 : c * β ≤ c * β * Real.sqrt β :=
    le_mul_of_one_le_right (mul_nonneg hc.le hβ0) hsq
  have h3 : c * β ≤ (1 - 8 * ε)⁻¹ := h2.trans (h1.trans hexp)
  have h4 : (1 - 8 * ε)⁻¹ < c * β := by
    have h5 : 1 < β * (c * (1 - 8 * ε)) := (div_lt_iff₀ hcpos).mp hβ2
    have e : c * β * (1 - 8 * ε) = β * (c * (1 - 8 * ε)) := by ring
    rw [inv_eq_one_div, div_lt_iff₀ h8, e]
    exact h5
  exact absurd h3 (not_le.mpr h4)

/-- **K8**: and for every `ε` with `1 − exp (−ε) < 1/8` there is a coupling above which the box
is not cold sector by sector at `ε`. -/
theorem su2_not_sectorwiseCold_hot (L : ℕ) [NeZero L] {ε : ℝ}
    (hε : 1 - Real.exp (-ε) < 1 / 8) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
      ¬ SectorwiseCold (secH SU2Group su2FundRep β L su2Twist)
        (secF SU2Group su2FundRep β L su2Twist) ε := by
  obtain ⟨β₀, h⟩ := su2_not_weightedCold_hot L hε
  refine ⟨max β₀ 0, fun β hβ hC ↦ ?_⟩
  have hβ0 : (0 : ℝ) ≤ β := (le_max_right β₀ 0).trans hβ
  exact h β ((le_max_left β₀ 0).trans hβ)
    (weightedCold_of_sectorwiseCold_sec SU2Group su2FundRep hβ0 L su2SignTwists hC)

end SU2Hot

end

end Aperanton.ColdBoxCompanionSpecs4D

#print axioms Aperanton.SectorPurity.inv_card_le_weight_of_max
#print axioms Aperanton.SectorPurity.secPurity_ge_of_weightedCold_of_max
#print axioms Aperanton.ColdBoxCompanionSpecs4D.weight_zero_ge_inv_card
#print axioms Aperanton.ColdBoxCompanionSpecs4D.neutral_purity_ge_of_weightedCold
#print axioms Aperanton.ColdBoxCompanionSpecs4D.sectorCold_zero_of_weightedCold
#print axioms Aperanton.ColdBoxCompanionSpecs4D.su2_not_weightedCold_hot
#print axioms Aperanton.ColdBoxCompanionSpecs4D.su2_not_sectorwiseCold_hot
