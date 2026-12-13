/-
  Aperanton.ThreeFormsOfTheAnchorAreRuledOut4D
  Three forms in which the anchor of the second statement might be supplied are ruled out.
-/
import Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option linter.style.header false

/-!
# Three forms of the anchor are ruled out

WHAT IT PROVES. The disjunction of three forms of the anchor is false. (1) Cold boxes of bounded
side at unbounded couplings, for every simple group: the anchor's side must grow with the
threshold. (2) An admissible threshold of the kernel's SU(2) at or below 1/9, which is four times
the reach 1/36 of the proved one-link window: the proved strong-coupling window cannot supply the
anchor for SU(2). (3) A box of half the side that is still cold at the last cold coupling of a
box: no induction on the scale at a fixed coupling reaches the cold edge. FROM WHICH HYPOTHESES:
none. ITS STRENGTH: a tool of the second statement; it proves nothing toward the anchor, and it
says where the anchor cannot come from.

The kernel accepted this text on 2026-12-11 (the check `641f4a39ae09`). `Target` is the
statement as it was fixed before the proof was read; `refutation` is the proof.
-/

namespace Aperanton.ThreeFormsOfTheAnchorAreRuledOut4D

/-- The statement that was put to the kernel, which `refutation` shows to be false. -/
def Target : Prop :=
  ((∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ :
    CompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G) (_ : MeasurableSpace G) (_ :
    BorelSpace G) (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) (N_max :
    ℕ), ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧ N ≤ N_max ∧
    Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80) ∨ (∃ (hfaith :
    Function.Injective
    Aperanton.ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup.carrier.rep.ρ) (β_uv : ℝ),
    Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
    (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup
    Aperanton.ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup hfaith) ≤ β_uv ∧ β_uv ≤ 1 / 9)
    ∨ (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ :
    CompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G) (_ : MeasurableSpace G) (_ :
    BorelSpace G) (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) (N : ℕ), 0
    < N ∧ Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
    (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N)) N ≤ 1 / 80))

theorem hot_beyond_of_bounded_sides (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) (n : ℕ) :
    ∃ B : ℝ, ∀ β : ℝ, B < β → ∀ N : ℕ, 0 < N → N ≤ n →
      (1 : ℝ) / 80 < Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq β N := by
  induction n with
  | zero =>
    refine ⟨0, fun β _ N hN hle => ?_⟩
    exact absurd hN (by omega)
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨b, hb⟩ :=
      Aperanton.SimpleLieMatrixReduction4D.exists_hot_threshold_of G L
        (show 0 < n + 1 from Nat.succ_pos n)
    refine ⟨max B b, fun β hβ N hN hle => ?_⟩
    rcases Nat.lt_or_ge N (n + 1) with hlt | hge
    · exact hB β (lt_of_le_of_lt (le_max_left B b) hβ) N hN (by omega)
    · have hEq : N = n + 1 := by omega
      rw [hEq]
      exact hb β (lt_of_le_of_lt (le_max_right B b) hβ)

open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D in
theorem half_side_not_cold_at_next_lastCold (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {N : ℕ} (hN : 0 < N) :
    ¬ (Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
        (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N)) N ≤ 1 / 80) := by
  intro h
  have h75 :=
    one_div_seventy_five_le_at_lastColdOf_double
      G L hN
  linarith

theorem refutation : ¬ Target := by
  unfold Target
  rintro (⟨G, i1, i2, i3, i4, i5, i6, i7, i8, L, Nmax, h⟩ | ⟨hfaith, β_uv, h1, h2⟩ |
    ⟨G, i1, i2, i3, i4, i5, i6, i7, i8, L, N, hN, hcold⟩)
  · obtain ⟨B, hB⟩ := @hot_beyond_of_bounded_sides G i1 i2 i3 i4 i5 i6 i7 i8 L Nmax
    obtain ⟨β, hβ, N, hN, hle, hcold⟩ := h (B + 1)
    have hhot := hB β (by linarith) N hN hle
    linarith
  · have hc : (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup
        Aperanton.ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup hfaith).c_R = 4 :=
      Aperanton.ClayCompleteJaffeWittenTarget4D.killingRatio_su2_eq_four
    have h1' : 11 / (24 * Real.pi ^ 2) *
        (Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier.ofSimpleLieGroup
          Aperanton.ClayYangMillsDefs.su2IsCompactConnectedSimpleLieGroup hfaith).c_R ≤ β_uv := h1
    rw [hc] at h1'
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hmul : Real.pi * Real.pi ≤ 4 * 4 := mul_le_mul hpi4 hpi4 hpi0.le (by norm_num)
    have hsq : Real.pi ^ 2 ≤ 16 := by
      rw [pow_two]
      linarith
    have hsq0 : 0 < Real.pi ^ 2 := pow_pos hpi0 2
    have h24 : 0 < 24 * Real.pi ^ 2 := by linarith
    have hkey : (1 : ℝ) / 9 < 11 / (24 * Real.pi ^ 2) * 4 := by
      rw [show (11 : ℝ) / (24 * Real.pi ^ 2) * 4 = 44 / (24 * Real.pi ^ 2) by ring]
      rw [lt_div_iff₀ h24]
      linarith
    linarith
  · exact @half_side_not_cold_at_next_lastCold G i1 i2 i3 i4 i5 i6 i7 i8 L N hN hcold

end Aperanton.ThreeFormsOfTheAnchorAreRuledOut4D
