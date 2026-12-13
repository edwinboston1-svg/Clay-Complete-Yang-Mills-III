/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
import Aperanton.UnboundedColdDichotomy4D

/-!
# The flux hypothesis is `(UNB)` at a gauge carrier, and a forward step in a coupling window
  (`Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D`)

Staked before the first compile in
`DOCS/III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-PREREGISTRATION.md`, section 2
(commit `c8925acc8c`), rows `G1` to `G7`. They are the items `U-c` and `U-d` of the claim map's
second plan of 2026-11-26.

## What this file proves

- `G1` (`NeutralColdFluxPointHyp`, a definition): the hypothesis `hseq` at ONE side: above every
  bound a coupling `β ≥ 0` and a side on which the neutral sector is cold at `1 / 160` and the
  flux sum of the half box is at most `1 / 325`.
- `G2` (`unboundedCold_of_neutralColdFluxPointHyp`): `G1` gives `(UNB)` for `charPlaq G R`.
- `G3` (`neutralColdFluxPointHyp_of_seqHyp`): `NeutralColdFluxSeqHyp` gives `G1`.
- `G4` (`neutralColdFluxSeqHyp_of_unboundedCold`): for a gauge carrier `C` and sign twists on
  its representation, `(UNB)` for `C.wilsonPlaq` gives `NeutralColdFluxSeqHyp G C.rep T`, with
  no other hypothesis. From a box of side `N` cold at `1 / 80` the sides are `2 ^ k * (32 * N)`:
  each is cold at `1 / 700` (`carrier_far`), which makes the neutral sector cold at `1 / 160`
  (`neutral_purity_ge_of_cold`), and the defect along them is at most `(1 / 10) ^ (2 ^ k)`
  (`pow_chain`), which sends the flux sum to `0` (`fluxSum_le_of_cold_at`).
- `G5` (`unboundedCold_iff_neutralColdFluxSeqHyp`, `unboundedCold_iff_neutralColdFluxPointHyp`,
  `su2_unboundedCold_iff_neutralColdFluxSeqHyp`): at a carrier, `(UNB)`, `hseq` and `G1` are
  equivalent; the form at `SU2Group` with `su2SignTwists`.
- `G6` (`unboundedCold_of_window_forward_step`): for a gauge carrier, if for every bound `B`
  there is `δ > 0` such that every cold coupling `β ≤ B` has `β + δ` cold at some side, then
  `(UNB)`. The step carries no rate and no control of the side, and `δ` may depend on `B`.
- `G7` (`unboundedCold_iff_no_barrier`): `(UNB)` holds iff no coupling `βc > 0` below which
  cold couplings accumulate is a barrier.

## What this file does not prove

`G1` and `NeutralColdFluxSeqHyp` are hypotheses. By `G5` each of them is `(UNB)` itself at a
carrier, written in the sectors of the twists: a proof of either is a proof of `(UNB)`, and
neither is a smaller statement. The hypothesis `hstep` of `G6` (a forward step in every window
of couplings) is not proved for Wilson's measure at any coupling above the strong-coupling
window, and `G7` is a restatement of the dichotomy of `UnboundedColdDichotomy4D`, not a
criterion that is checked anywhere.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.UnboundedColdDichotomy
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D

noncomputable section

/-! ## Section 1 (`G1`, `G2`, `G3`). The flux hypothesis at one side -/

/-- **`G1` (`NeutralColdFluxPointHyp`).** The hypothesis `hseq` at one side: above every bound
    `B` there are a coupling `β ≥ B`, `0 ≤ β`, and a side `L` on which the sector of the trivial
    character is cold at `1 / 160` and the flux sum of the half box is at most `1 / 325`. -/
def NeutralColdFluxPointHyp (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) (T : SignTwists G R A) : Prop :=
  ∀ B : ℝ, ∃ (β : ℝ) (L : ℕ) (hL : NeZero L),
    B ≤ β ∧ 0 ≤ β ∧
    (letI := hL
     SectorCold (secH G R β L T.τ) (secF G R β L T.τ) 0 (1 / 160)) ∧
    (letI := hL
     fluxSum G (charPlaq G R) β (boxHalf4D L) T.τ ≤ 1 / 325)

/-- **`G2` (`unboundedCold_of_neutralColdFluxPointHyp`).** The one-side form gives `(UNB)`:
    a neutral sector cold at `1 / 160` and a flux sum at most `1 / 325` give a swap defect at
    most `1 / 160 + 2 * log (1 + 1 / 325) ≤ 1 / 80`. -/
theorem unboundedCold_of_neutralColdFluxPointHyp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) (T : SignTwists G R A)
    (hpt : NeutralColdFluxPointHyp G R T) :
    UnboundedCold (swapDefect4D G (charPlaq G R)) := by
  intro B
  obtain ⟨β, L, hL, hB_le, hβ_nn, hB, hD⟩ := hpt B
  let : NeZero L := hL
  refine ⟨β, hB_le, L, Nat.pos_of_ne_zero (NeZero.ne L), ?_⟩
  have hswap := swapDefect4D_le_of_neutralCold_of_fluxSum_le G R hβ_nn L T
    (ε := 1 / 160) (η := 1 / 325) (by norm_num) hB hD
  have hlog : Real.log (1 + (1 / 325 : ℝ)) ≤ 1 / 325 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 325)
    linarith
  linarith

/-- **`G3` (`neutralColdFluxPointHyp_of_seqHyp`).** The sequence form gives the one-side form:
    a flux sum that tends to `0` is at most `1 / 325` at some side of the sequence. -/
theorem neutralColdFluxPointHyp_of_seqHyp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) (T : SignTwists G R A)
    (hseq : NeutralColdFluxSeqHyp G R T) :
    NeutralColdFluxPointHyp G R T := by
  intro B
  obtain ⟨β, L_seq, hL_nz, hB_le, hβ_nn, hB_seq, hD_zero⟩ := hseq B
  have hev_D : ∀ᶠ k : ℕ in atTop,
      (letI := hL_nz k
       fluxSum G (charPlaq G R) β (boxHalf4D (L_seq k)) T.τ) ≤ 1 / 325 :=
    hD_zero.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 325))
  obtain ⟨k, hkD⟩ := hev_D.exists
  exact ⟨β, L_seq k, hL_nz k, hB_le, hβ_nn, hB_seq k, hkD⟩

/-! ## Section 2 (`G4`, `G5`). `(UNB)` gives the flux hypothesis at a carrier -/

/-- The purity floor of a box cold at `1 / 700` is above `exp (-(1 / 160))`. -/
private lemma exp_neg_inv160_le_purity_floor_at_inv700 :
    Real.exp (-(1 / 160 : ℝ)) ≤
      Real.exp (-(1 / 700 : ℝ)) - (1 - Real.exp (-(1 / 700 : ℝ))) ^ 2 := by
  have hx_lo : 1 - 1 / 700 ≤ Real.exp (-(1 / 700 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 700 : ℝ))
    linarith
  have hx_hi : Real.exp (-(1 / 700 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hy : Real.exp (-(1 / 160 : ℝ)) ≤ 160 / 161 := by
    rw [Real.exp_neg]
    have h := Real.add_one_le_exp (1 / 160 : ℝ)
    calc (Real.exp (1 / 160 : ℝ))⁻¹ ≤ (161 / 160 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith)
      _ = 160 / 161 := by norm_num
  have hsq : (1 - Real.exp (-(1 / 700 : ℝ))) ^ 2 ≤ (1 / 700 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hnum : (1 / 700 : ℝ) ^ 2 = 1 / 490000 := by norm_num
  linarith

/-- **`G4` (`neutralColdFluxSeqHyp_of_unboundedCold`).** For a gauge carrier and sign twists on
    its representation, `(UNB)` gives the flux hypothesis `hseq`, with no other hypothesis. -/
theorem neutralColdFluxSeqHyp_of_unboundedCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (T : SignTwists G C.rep A)
    (hU : UnboundedCold (swapDefect4D G C.wilsonPlaq)) :
    NeutralColdFluxSeqHyp G C.rep T := by
  intro B
  obtain ⟨β, hBβ, N, hN, hcold⟩ := hU (max B 0)
  have hB_le : B ≤ β := (le_max_left B 0).trans hBβ
  have hβ_nn : 0 ≤ β := (le_max_right B 0).trans hBβ
  have hN₀ : 0 < 32 * N := Nat.mul_pos (by norm_num) hN
  have IC := C.interfaceICrit_swapDefect4D
  have hnn : ∀ M : ℕ, 0 ≤ swapDefect4D G C.wilsonPlaq β M := fun M ↦ IC.hA_nonneg β M
  have h700 : ∀ k : ℕ, swapDefect4D G C.wilsonPlaq β (2 ^ k * (32 * N)) ≤ 1 / 700 := fun k ↦
    (carrier_far C β hN hcold (Nat.le_mul_of_pos_left (32 * N) (pow_pos two_pos k))).2
  have h80 : swapDefect4D G C.wilsonPlaq β (32 * N) ≤ 1 / 80 := by
    have h := h700 0
    rw [pow_zero, one_mul] at h
    linarith
  have hchain : ∀ k : ℕ,
      swapDefect4D G C.wilsonPlaq β (2 ^ k * (32 * N)) ≤ (1 / 10 : ℝ) ^ (2 ^ k) := by
    intro k
    have h1 := (pow_chain IC β (32 * N) h80 k).1
    have h0 := h700 0
    rw [pow_zero, one_mul] at h0
    have hbase : 68 * swapDefect4D G C.wilsonPlaq β (32 * N) ≤ 1 / 10 := by linarith
    have hbase_nn : 0 ≤ 68 * swapDefect4D G C.wilsonPlaq β (32 * N) :=
      mul_nonneg (by norm_num) (hnn (32 * N))
    have h2 : (68 * swapDefect4D G C.wilsonPlaq β (32 * N)) ^ (2 ^ k) ≤
        (1 / 10 : ℝ) ^ (2 ^ k) := pow_le_pow_left₀ hbase_nn hbase _
    have h3 := hnn (2 ^ k * (32 * N))
    linarith
  have hL_nz : ∀ k : ℕ, NeZero (2 ^ k * (32 * N)) := fun k ↦
    ⟨(Nat.mul_pos (pow_pos two_pos k) hN₀).ne'⟩
  refine ⟨β, fun k ↦ 2 ^ k * (32 * N), hL_nz, hB_le, hβ_nn, ?_, ?_⟩
  · intro k
    let : NeZero (2 ^ k * (32 * N)) := hL_nz k
    have hcoldk : swapDefect4D G (charPlaq G C.rep) β (2 ^ k * (32 * N)) ≤ 1 / 700 := h700 k
    exact le_trans exp_neg_inv160_le_purity_floor_at_inv700
      (neutral_purity_ge_of_cold G C.rep hβ_nn (2 ^ k * (32 * N)) T hcoldk)
  · have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 10 : ℝ) ^ (2 ^ k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
    have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp ((1 / 10 : ℝ) ^ (2 ^ k)) - 1) atTop (𝓝 0) := by
      have h := ((Real.continuous_exp.tendsto 0).comp hpow0).sub_const 1
      rw [Real.exp_zero, sub_self] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp0
      (fun k ↦ ?_) (fun k ↦ ?_)
    · let : NeZero (2 ^ k * (32 * N)) := hL_nz k
      unfold fluxSum
      exact Finset.sum_nonneg fun ψ _ ↦
        div_nonneg (secH_nonneg G C.rep hβ_nn (2 ^ k * (32 * N)) T ψ)
          (secH_nonneg G C.rep hβ_nn (2 ^ k * (32 * N)) T 0)
    · let : NeZero (2 ^ k * (32 * N)) := hL_nz k
      have hcoldk : swapDefect4D G (charPlaq G C.rep) β (2 ^ k * (32 * N)) ≤
          (1 / 10 : ℝ) ^ (2 ^ k) := hchain k
      exact fluxSum_le_of_cold_at G C.rep hβ_nn (2 ^ k * (32 * N)) T hcoldk

/-- **`G5` (`unboundedCold_iff_neutralColdFluxSeqHyp`).** At a gauge carrier with sign twists,
    `(UNB)` and the flux hypothesis `hseq` are the same statement. -/
theorem unboundedCold_iff_neutralColdFluxSeqHyp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (T : SignTwists G C.rep A) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) ↔ NeutralColdFluxSeqHyp G C.rep T :=
  ⟨neutralColdFluxSeqHyp_of_unboundedCold G C T,
    fun h ↦ unboundedCold_of_neutralColdFluxSeqHyp G C.rep T h⟩

/-- **`G5` (`unboundedCold_iff_neutralColdFluxPointHyp`).** At a gauge carrier with sign twists,
    `(UNB)` and the one-side form `G1` are the same statement. -/
theorem unboundedCold_iff_neutralColdFluxPointHyp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (T : SignTwists G C.rep A) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) ↔ NeutralColdFluxPointHyp G C.rep T :=
  ⟨fun h ↦ neutralColdFluxPointHyp_of_seqHyp G C.rep T
      (neutralColdFluxSeqHyp_of_unboundedCold G C T h),
    fun h ↦ unboundedCold_of_neutralColdFluxPointHyp G C.rep T h⟩

/-- **`G5` at `SU(2)` (`su2_unboundedCold_iff_neutralColdFluxSeqHyp`).** For the defining
    representation of `SU2Group` and its sign twists, `(UNB)` and `hseq` are the same
    statement. -/
theorem su2_unboundedCold_iff_neutralColdFluxSeqHyp :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) ↔
      NeutralColdFluxSeqHyp SU2Group su2FundRep su2SignTwists :=
  unboundedCold_iff_neutralColdFluxSeqHyp SU2Group su2GaugeCarrier su2SignTwists

/-! ## Section 3 (`G6`, `G7`). A forward step in a window of couplings -/

/-- **`G6` (`unboundedCold_of_window_forward_step`).** If for every bound `B` there is `δ > 0`
    such that every cold coupling `β ≤ B` has `β + δ` cold at some side, then `(UNB)`. With
    `βc` the critical coupling of the dichotomy, a cold coupling within `δ` below `βc` would
    step to a cold coupling above `βc`, where every box is hot. -/
theorem unboundedCold_of_window_forward_step
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hstep : ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, β ≤ B →
      (∃ N : ℕ, 0 < N ∧ swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) →
      ∃ N' : ℕ, 0 < N' ∧ swapDefect4D G C.wilsonPlaq (β + δ) N' ≤ 1 / 80) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  rcases critical_dichotomy C with hU | ⟨βc, _, hhot, hacc, _⟩
  · exact hU
  · exfalso
    obtain ⟨δ, hδ, hfwd⟩ := hstep βc
    obtain ⟨β, hβ_lo, hβ_hi, hcoldβ⟩ := hacc δ hδ
    obtain ⟨N', hN', hcold'⟩ := hfwd β hβ_hi.le hcoldβ
    have hhot' := hhot (β + δ) (by linarith) N' hN'
    linarith

/-- **`G7` (`unboundedCold_iff_no_barrier`).** `(UNB)` holds iff no coupling `βc > 0` below
    which cold couplings accumulate is a barrier: some cold coupling lies at or above it. -/
theorem unboundedCold_iff_no_barrier
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) ↔
      ∀ βc : ℝ, 0 < βc →
        (∀ ε : ℝ, 0 < ε → ∃ β : ℝ, βc - ε < β ∧ β < βc ∧
          ∃ N : ℕ, 0 < N ∧ swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) →
        ∃ β' : ℝ, βc ≤ β' ∧ ∃ N : ℕ, 0 < N ∧ swapDefect4D G C.wilsonPlaq β' N ≤ 1 / 80 := by
  constructor
  · intro hU βc _ _
    exact hU βc
  · intro hno
    rcases critical_dichotomy C with hU | ⟨βc, hβc, hhot, hacc, _⟩
    · exact hU
    · exfalso
      obtain ⟨β', hβ', N, hN, hcold⟩ := hno βc hβc hacc
      have hhot' := hhot β' hβ' N hN
      linarith

end

end Aperanton.NeutralColdFluxEquivUnboundedColdAndWindowForwardStep4D
