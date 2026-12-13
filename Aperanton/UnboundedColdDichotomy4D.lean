/-
  Aperanton/UnboundedColdDichotomy4D.lean -- THE LAST COLD COUPLING CONVERGES IN (0, +∞]: EITHER (UNB),
  OR A CRITICAL COUPLING ABOVE WHICH EVERY BOX IS HOT AND BELOW WHICH THE SMALLEST COLD SIDE
  DIVERGES; AND ONE UNIFORM SIDE ON EVERY COMPACT SET OF COLD COUPLINGS.

  The page: DOCS/III-LAST-COLD-RATE-CONTROL-TWELVE-LAWS-OF-THE-KERNEL-DO-NOT-GIVE-THE-RATE.md, section
  9.2 (staked before this module, commit f95ae19c46); stakes Q10 to Q13.  Two claims of a reading
  pasted into seat c9f3f58c at 15:0x EST, its author not named, stated as it put them.

  Q10. `isOpen_coldCouplings`: U4 of `UnboundedColdCouplings4D` at every gauge carrier.
  Q11. `critical_dichotomy` (every gauge carrier): (UNB), or a coupling `βc > 0` with (i) every box
       hot at every `β ≥ βc`, (ii) cold boxes at couplings in `(βc − ε, βc)` for every `ε > 0`,
       (iii) for every side bound `K` an `ε > 0` with no cold box of side at most `K` on
       `(βc − ε, βc]`.
  Q12. `uniform_side_of_isCompact`, `uniform_side_Icc` (every gauge carrier): on a compact set of
       couplings at each of which some box is cold, one side from which on every box is cold to
       `1/700` at every coupling of the set (Heine–Borel with the far law and continuity).
  Q13. `lastColdOf_tendsto_dichotomy` (every compact connected simple group): the last cold coupling
       tends to `+∞` (that is (UNB), U2) or to a finite `βc` with (i) and (iii).

  WHAT THIS IS NOT.  A proof of (UNB), or of its failure: each statement is a reformulation of it.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.UnboundedColdCouplings4D

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.UnboundedColdDichotomy

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The couplings at which some box of a gauge carrier is cold. -/
def coldCouplings {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) : Set ℝ :=
  {β : ℝ | ∃ N : ℕ, 0 < N ∧ swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80}

/-- **Q10.** The cold couplings of every gauge carrier form an open set. -/
theorem isOpen_coldCouplings {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    IsOpen (coldCouplings C) := by
  rw [isOpen_iff_mem_nhds]
  rintro β ⟨N, hN, h⟩
  have hfar := (carrier_far C β hN h (le_refl (32 * N))).2
  have hopen : IsOpen {b : ℝ | swapDefect4D G C.wilsonPlaq b (32 * N) < 1 / 80} :=
    isOpen_lt (Aperanton.Ekpyrosis.continuous_swapDefect4D G C.continuous_wilsonPlaq _)
      continuous_const
  have hlt : swapDefect4D G C.wilsonPlaq β (32 * N) < 1 / 80 := by linarith
  exact Filter.mem_of_superset (hopen.mem_nhds hlt) fun b hb ↦ ⟨32 * N, by omega, le_of_lt hb⟩

/-- **Q11. THE CRITICAL-POINT DICHOTOMY.** Either (UNB), or a critical coupling `βc > 0` at and
above which every box of every side is hot, below which cold boxes accumulate, and near which
every cold box is large: for every side bound `K` there is an `ε > 0` such that no box of side at
most `K` is cold at any coupling in `(βc − ε, βc]`. -/
theorem critical_dichotomy {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) ∨
    ∃ βc : ℝ, 0 < βc ∧
      (∀ β : ℝ, βc ≤ β → ∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G C.wilsonPlaq β N) ∧
      (∀ ε : ℝ, 0 < ε → ∃ β : ℝ, βc - ε < β ∧ β < βc ∧
        ∃ N : ℕ, 0 < N ∧ swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) ∧
      (∀ K : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, βc - ε < β → β ≤ βc →
        ∀ N : ℕ, 0 < N → N ≤ K → 1 / 80 < swapDefect4D G C.wilsonPlaq β N) := by
  by_cases hU : UnboundedCold (swapDefect4D G C.wilsonPlaq)
  · exact Or.inl hU
  right
  have hopen := isOpen_coldCouplings C
  have h0 : (0 : ℝ) ∈ coldCouplings C :=
    ⟨1, one_pos, by rw [swapDefect4D_beta_zero]; norm_num⟩
  have hU' : ¬ ∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧
      swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80 := hU
  obtain ⟨B, hB⟩ := not_forall.mp hU'
  have hbdd : BddAbove (coldCouplings C) := by
    refine ⟨B, fun β hβ ↦ ?_⟩
    obtain ⟨N, hN, hc⟩ := hβ
    by_contra hlt
    exact hB ⟨β, le_of_lt (not_le.mp hlt), N, hN, hc⟩
  set βc := sSup (coldCouplings C) with hβc
  have hle : ∀ β ∈ coldCouplings C, β ≤ βc := fun β hβ ↦ le_csSup hbdd hβ
  have hnot : βc ∉ coldCouplings C := by
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen βc hmem
    have hin : βc + ε / 2 ∈ Metric.ball βc ε := by
      rw [Metric.mem_ball, Real.dist_eq, show βc + ε / 2 - βc = ε / 2 by ring,
        abs_of_pos (by positivity)]
      linarith
    have h2 := hle _ (hball hin)
    linarith
  have hhot : ∀ β : ℝ, βc ≤ β → ∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G C.wilsonPlaq β N := by
    intro β hβ N hN
    by_contra hcold
    have hmem : β ∈ coldCouplings C := ⟨N, hN, not_lt.mp hcold⟩
    have hβeq : β = βc := le_antisymm (hle β hmem) hβ
    rw [hβeq] at hmem
    exact hnot hmem
  have hpos : 0 < βc := by
    rcases (hle 0 h0).eq_or_lt with h | h
    · rw [h] at h0
      exact absurd h0 hnot
    · exact h
  refine ⟨βc, hpos, hhot, ?_, ?_⟩
  · intro ε hε
    obtain ⟨β, hβS, hβlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (show βc - ε < βc by linarith)
    have hβne : β ≠ βc := by
      intro h
      rw [h] at hβS
      exact hnot hβS
    obtain ⟨N, hN, hc⟩ := hβS
    exact ⟨β, hβlt, lt_of_le_of_ne (hle β ⟨N, hN, hc⟩) hβne, N, hN, hc⟩
  · intro K
    rcases Nat.eq_zero_or_pos K with hK | hK
    · refine ⟨1, one_pos, fun β _ _ N hN hNK ↦ ?_⟩
      exfalso
      omega
    · have hside : 0 < 32 * K := by omega
      have hhotc := hhot βc le_rfl (32 * K) hside
      have hopen' : IsOpen {b : ℝ | 1 / 80 < swapDefect4D G C.wilsonPlaq b (32 * K)} :=
        isOpen_lt continuous_const
          (Aperanton.Ekpyrosis.continuous_swapDefect4D G C.continuous_wilsonPlaq _)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen' βc hhotc
      refine ⟨ε, hε, fun β h1 h2 N hN hNK ↦ ?_⟩
      by_contra hcold
      have hc : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80 := not_lt.mp hcold
      have hfar := (carrier_far C β hN hc (show 32 * N ≤ 32 * K by omega)).2
      have hin : β ∈ Metric.ball βc ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith
      have h3 : 1 / 80 < swapDefect4D G C.wilsonPlaq β (32 * K) := hball hin
      linarith

/-- **Q12. ONE UNIFORM SIDE ON EVERY COMPACT SET OF COLD COUPLINGS.** If at every coupling of a
compact set some box is cold, one side `Nstar` makes every box of side at least `Nstar` cold to
`1/700` at every coupling of the set. -/
theorem uniform_side_of_isCompact {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {K : Set ℝ}
    (hK : IsCompact K) (hKS : K ⊆ coldCouplings C) :
    ∃ Nstar : ℕ, 0 < Nstar ∧ ∀ β ∈ K, ∀ M : ℕ, Nstar ≤ M →
      swapDefect4D G C.wilsonPlaq β M ≤ 1 / 700 := by
  have hK' : ∀ x ∈ K, ∃ N : ℕ, 0 < N ∧ swapDefect4D G C.wilsonPlaq x N ≤ 1 / 80 :=
    fun x hx ↦ hKS hx
  choose! N hN hc using hK'
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover
    (fun x ↦ {b : ℝ | swapDefect4D G C.wilsonPlaq b (32 * N x) < 1 / 80}) (fun x hx ↦ by
      have hfar := (carrier_far C x (hN x hx) (hc x hx) (le_refl _)).2
      have hlt : swapDefect4D G C.wilsonPlaq x (32 * N x) < 1 / 80 := by linarith
      exact (isOpen_lt (Aperanton.Ekpyrosis.continuous_swapDefect4D G C.continuous_wilsonPlaq _)
        continuous_const).mem_nhds hlt)
  refine ⟨1024 * t.sup N + 1, by omega, fun β hβ M hM ↦ ?_⟩
  obtain ⟨x, hxt, hβx⟩ := Set.mem_iUnion₂.mp (hcover hβ)
  have hβx' : swapDefect4D G C.wilsonPlaq β (32 * N x) < 1 / 80 := hβx
  have hxle : N x ≤ t.sup N := Finset.le_sup hxt
  have hNx : 0 < N x := hN x (htK x hxt)
  have hpos : 0 < 32 * N x := by omega
  exact (carrier_far C β hpos hβx'.le (by omega)).2

/-- **Q12** on an interval `[0, β₀]`. -/
theorem uniform_side_Icc {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β₀ : ℝ}
    (hS : Set.Icc 0 β₀ ⊆ coldCouplings C) :
    ∃ Nstar : ℕ, 0 < Nstar ∧ ∀ β ∈ Set.Icc 0 β₀, ∀ M : ℕ, Nstar ≤ M →
      swapDefect4D G C.wilsonPlaq β M ≤ 1 / 700 :=
  uniform_side_of_isCompact C isCompact_Icc hS

end Carrier

section Simple

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **Q13. THE LAST COLD COUPLING CONVERGES IN `(0, +∞]`.** Either it tends to `+∞` (that is
(UNB), by U2), or it tends to a finite `βc > 0` at and above which every box is hot and near which
every cold box is large. -/
theorem lastColdOf_tendsto_dichotomy :
    Tendsto (lastColdOf G L) atTop atTop ∨
    ∃ βc : ℝ, 0 < βc ∧ Tendsto (lastColdOf G L) atTop (𝓝 βc) ∧
      (∀ β : ℝ, βc ≤ β → ∀ N : ℕ, 0 < N → 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β N) ∧
      (∀ K : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, βc - ε < β → β ≤ βc →
        ∀ N : ℕ, 0 < N → N ≤ K → 1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β N) := by
  rcases critical_dichotomy L.carrier with hU | ⟨βc, hpos, hhot, hacc, hdiv⟩
  · exact Or.inl ((unboundedCold_iff_tendsto_lastColdOf G L).mp hU)
  · refine Or.inr ⟨βc, hpos, ?_, hhot, hdiv⟩
    have hupper : ∀ N : ℕ, 0 < N → lastColdOf G L N < βc := by
      intro N hN
      by_contra hge
      have h := hhot _ (not_lt.mp hge) N hN
      have hmem : swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N) N ≤ 1 / 80 :=
        lastColdOf_mem G L hN
      linarith
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨β, hβa, -, N0, hN0, hc⟩ := hacc (βc - a) (by linarith)
      filter_upwards [eventually_ge_atTop (32 * N0)] with N hN
      have hcoldN : swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80 :=
        (carrier_far L.carrier β hN0 hc hN).2.trans (by norm_num)
      have hNpos : 0 < N := by omega
      have h4 := le_lastColdOf G L hNpos hcoldN
      linarith
    · intro b hb
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact lt_trans (hupper N (by omega)) hb

end Simple

/-- **Q13 on SU(2).** -/
theorem su2_lastColdOf_tendsto_dichotomy :
    Tendsto (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup) atTop atTop ∨
    ∃ βc : ℝ, 0 < βc ∧
      Tendsto (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup) atTop (𝓝 βc) ∧
      (∀ β : ℝ, βc ≤ β → ∀ N : ℕ, 0 < N →
        1 / 80 < swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N) ∧
      (∀ K : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, βc - ε < β → β ≤ βc → ∀ N : ℕ, 0 < N → N ≤ K →
        1 / 80 < swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N) :=
  lastColdOf_tendsto_dichotomy SU2Group su2IsCompactConnectedSimpleLieGroup

end Aperanton.UnboundedColdDichotomy

#print axioms Aperanton.UnboundedColdDichotomy.isOpen_coldCouplings
#print axioms Aperanton.UnboundedColdDichotomy.critical_dichotomy
#print axioms Aperanton.UnboundedColdDichotomy.uniform_side_of_isCompact
#print axioms Aperanton.UnboundedColdDichotomy.uniform_side_Icc
#print axioms Aperanton.UnboundedColdDichotomy.lastColdOf_tendsto_dichotomy
#print axioms Aperanton.UnboundedColdDichotomy.su2_lastColdOf_tendsto_dichotomy
