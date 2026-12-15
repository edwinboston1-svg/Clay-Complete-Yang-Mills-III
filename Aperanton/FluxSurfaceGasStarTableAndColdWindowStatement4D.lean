/-
  FluxSurfaceGasStarTableAndColdWindowStatement4D.lean -- THE TABLE OF THE FLUX-SURFACE GAS (CANON
  ENTRY T-794) AS
  DATA WITH ITS ARITHMETIC, AND THE STATEMENT IT SERVES IN THE FORM OF THE LIBRARY.

  THE RECORD.  `STDLIB/build/aperanton/local_tail_table.2026-10-31g.txt` (git hash-object
  `ed8bdaf4c3f8515942fc6058375244f0baac39a4`): for `k = 9, ..., 24` an upper bound of `r2max(k)`,
  the
  largest squared star integral of a vertex star with `k` chords, and its rate per corner, the
  `2k`-th root, to
  six decimals.  The record marks the rows `k = 9, ..., 14` EXACT and the rows `k = 15, ..., 24`
  REALIGNED (a
  certified bound).  The mathematics is on the page `DOCS/III-S1-THE-FLUX-SURFACE-GAS.md`
  (sections 24, 25 and
  15 (q)) and in the canon entry T-794 of
  `DOCS/III-EVERY-THEOREM-AND-THE-MODEL-THAT-UNIFIES-THEM.md`.

  WHAT THIS MODULE HOLDS.
    FT1 `starBound`, `rateMicro`: the sixteen rationals of the record and its sixteen rates in
        millionths, digit
        for digit (written from the lines of the record by `scour_20261214/gen_t794.cjs`).
    FT2 `starBound_pos`: every entry is positive.
    FT3 `rate_column`: for every `k` the entry lies strictly above the `2k`-th power of the rate
        less `10^-6`
        and at most the `2k`-th power of the rate plus `10^-6`: the rate column of the record is
        the `2k`-th root
        of its bound column to six decimals.
    FT4 `exact_rows_le_wall_rate`: the rows `k = 9, ..., 14` lie at or below the rate `1.113533`
        per corner.
    FT5 `all_rows_le_top_rate`, `top_rate_at_sixteen`: every row lies at or below the rate
        `1.226699` per corner,
        and the row `k = 16` lies above the rate `1.226697`: the largest rate of the table is that
        of `k = 16`.
    FT6 `three_mul_rate_pow_four`: `3 θ^4 ≤ 4.105` at `θ = 1.081515` and `3 θ^4 ≤ 6.794` at `θ =
        1.226699`.
    FS1 `SU2ColdWindowUpTo b`: from some side on, every box of SU(2) with its fundamental
        character is cold at
        every coupling `0 ≤ β ≤ b` (the form of `PerfectCoverDecimation4D.su2_cold_window_le_241`).
    FS2 `su2ColdWindowUpTo_proved`: the window up to `241/2000` (the library's theorem).
    FS3 `SU2ColdWindowUpTo.anti`: a window up to `b` is a window up to every `b' ≤ b`.
    FS4 `recordThreshold = 73/400`, `two_mul_recordThreshold` (`0.3650` where the plaquette term
        is normalised to
        `[-1, 1]`, the units of the record), `proved_lt_recordThreshold`.
    FS5 `FluxSurfaceGasWindowStatement`: the window up to `73/400`.  A DEFINITION.
    FS6 `exists_cold_box_of_window`, `anchor_of_window`: a window up to `b ≥ 0` gives a cold box
        at `b`, and for
        every `β_uv ≤ b` a side `N` with `β_uv ≤ dyadicLastColdSchedule SU2Group _ N 0` (root 1283's
        `anchor_of_one_cold_box`).
    FS7 `recordThreshold_lt_faithfulOneLoopSlope`, `recordThreshold_lt_of_firstSizeCondition`,
        `su2_recordThreshold_lt_of_firstSizeCondition`: for a carrier whose constant `c_R` is at
        least `4` (for SU(2): the Killing ratio, which is `4`), `73/400` is below the one-loop
        slope `11 c_R / (24 π²)`, so every threshold `β_uv` that meets the first size condition
        of root 1283's `coldSequence_of_one_cold_box_and_sandwich` lies above `73/400`: the
        window of FS5 ends below every such threshold, and FS6 gives an anchor at none of them.
    FI  `RecordInput`: the four inputs of the record, BY NAME, with `recordInput_cases`.

  ITS STRENGTH.  The arithmetic of the table (FT2 to FT6) and FS2-4, FS6, FS7 are proved.  FS5
  is a
  definition: no statement of this module derives it, and no statement here takes a `RecordInput`
  as a
  hypothesis, since the four inputs are propositions about the polymers of the gas, which are not
  objects of the
  library.  The record states the convergence of the polymer expansion, the clustering and the
  lattice gap up to
  `0.3650` in its units under the four inputs; the passage from that expansion to the cold boxes
  of FS5 is not on
  the record.

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneColdBoxAboveTheThresholdIsTheAnchorOfTheTarget4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.SimpleLieKillingCasimir4D

namespace Aperanton.FluxSurfaceGasTable

/-! ## FT. The table -/

/-- **FT1.** The bound of the record on `r2max(k)`, `k = 9, ..., 24` (zero elsewhere). -/
def starBound : ℕ → ℚ
  | 9 => 323 / 80
  | 10 => 862 / 243
  | 11 => 61031 / 12960
  | 12 => 3866011 / 607500
  | 13 => 26869 / 4320
  | 14 => 218023697 / 24300000
  | 15 => 307200878907088192183 / 1000000000000000000
  | 16 => 691201977540948432411 / 1000000000000000000
  | 17 => 407294865453817581397 / 1000000000000000000
  | 18 => 240000915528653424661 / 1000000000000000000
  | 19 => 120000457764326712331 / 1000000000000000000
  | 20 => 30000114441081678083 / 500000000000000000
  | 21 => 51961722444834258363 / 1000000000000000000
  | 22 => 4500008583072940391 / 1000000000000000000
  | 23 => 1562504470352621419 / 250000000000000000
  | 24 => 9375035762838024393 / 500000000000000000
  | _ => 0

/-- **FT1.** The rate per corner of the record, in millionths, `k = 9, ..., 24` (zero elsewhere). -/
def rateMicro : ℕ → ℕ
  | 9 => 1080620
  | 10 => 1065357
  | 11 => 1072972
  | 12 => 1080160
  | 13 => 1072827
  | 14 => 1081514
  | 15 => 1210359
  | 16 => 1226698
  | 17 => 1193334
  | 18 => 1164440
  | 19 => 1134267
  | 20 => 1107781
  | 21 => 1098625
  | 22 => 1034775
  | 23 => 1040643
  | 24 => 1062970
  | _ => 0

/-- **FT2.** Every entry of the table is positive. -/
theorem starBound_pos : ∀ k ∈ Finset.Icc 9 24, 0 < starBound k := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨h1, h2⟩ := hk
  interval_cases k <;> norm_num [starBound]

/-- **FT3.** The rate column of the record is the `2k`-th root of its bound column to six
decimals. -/
theorem rate_column : ∀ k ∈ Finset.Icc 9 24,
    (((rateMicro k : ℚ) - 1) / 1000000) ^ (2 * k) < starBound k ∧
      starBound k ≤ (((rateMicro k : ℚ) + 1) / 1000000) ^ (2 * k) := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨h1, h2⟩ := hk
  interval_cases k <;> norm_num [starBound, rateMicro]

/-- **FT4.** The rows the record marks EXACT lie at or below the rate `1.113533` per corner. -/
theorem exact_rows_le_wall_rate : ∀ k ∈ Finset.Icc 9 14,
    starBound k ≤ ((1113533 : ℚ) / 1000000) ^ (2 * k) := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨h1, h2⟩ := hk
  interval_cases k <;> norm_num [starBound]

/-- **FT5.** Every row lies at or below the rate `1.226699` per corner. -/
theorem all_rows_le_top_rate : ∀ k ∈ Finset.Icc 9 24,
    starBound k ≤ ((1226699 : ℚ) / 1000000) ^ (2 * k) := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨h1, h2⟩ := hk
  interval_cases k <;> norm_num [starBound]

/-- **FT5.** The row `k = 16` lies above the rate `1.226697` per corner. -/
theorem top_rate_at_sixteen : ((1226697 : ℚ) / 1000000) ^ (2 * 16) < starBound 16 := by
  norm_num [starBound]

/-- **FT6.** The values of `3 θ^4` at the largest rate of the exact rows and at the largest rate
of the table. -/
theorem three_mul_rate_pow_four :
    3 * ((1081515 : ℚ) / 1000000) ^ 4 ≤ 4105 / 1000 ∧
      3 * ((1226699 : ℚ) / 1000000) ^ 4 ≤ 6794 / 1000 := by
  constructor <;> norm_num

/-! ## FS. The statement in the form of the library -/

/-- **FS1.** From some side on, every box of SU(2) with its fundamental character is cold at every
coupling
`0 ≤ β ≤ b`. -/
def SU2ColdWindowUpTo (b : ℝ) : Prop :=
  ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ b →
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80

/-- **FS2.** The window up to `241/2000`, the theorem of the library. -/
theorem su2ColdWindowUpTo_proved : SU2ColdWindowUpTo (241 / 2000) :=
  Aperanton.PerfectCoverDecimation4D.su2_cold_window_le_241

/-- **FS3.** A window up to `b` is a window up to every `b' ≤ b`. -/
theorem SU2ColdWindowUpTo.anti {b b' : ℝ} (hb : b' ≤ b) (h : SU2ColdWindowUpTo b) :
    SU2ColdWindowUpTo b' := by
  obtain ⟨N₁, hN⟩ := h
  exact ⟨N₁, fun N hNN β h0 hβ ↦ hN N hNN β h0 (hβ.trans hb)⟩

/-- **FS4.** The threshold of the record in the units of the library. -/
noncomputable def recordThreshold : ℝ := 73 / 400

/-- **FS4.** Where the plaquette term is normalised to `[-1, 1]` the threshold reads `0.3650`. -/
theorem two_mul_recordThreshold : 2 * recordThreshold = 365 / 1000 := by
  norm_num [recordThreshold]

/-- **FS4.** The proved window ends below the threshold of the record. -/
theorem proved_lt_recordThreshold : (241 / 2000 : ℝ) < recordThreshold := by
  norm_num [recordThreshold]

/-- **FS5.** The window up to the threshold of the record.  A definition: nothing in this module
derives it. -/
def FluxSurfaceGasWindowStatement : Prop := SU2ColdWindowUpTo recordThreshold

/-- **FS6.** A window up to `b ≥ 0` gives a cold box at the coupling `b`. -/
theorem exists_cold_box_of_window {b : ℝ} (hb : 0 ≤ b) (h : SU2ColdWindowUpTo b) :
    ∃ N : ℕ, 0 < N ∧ swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) b N ≤ 1 / 80 := by
  obtain ⟨N₁, hN⟩ := h
  exact ⟨N₁ + 1, Nat.succ_pos _, hN (N₁ + 1) (Nat.le_succ _) b hb le_rfl⟩

/-- **FS6.** A window up to `b ≥ 0` gives, for every `β_uv ≤ b`, a side whose last cold coupling
is at least
`β_uv`: the anchor of root 1283 for SU(2). -/
theorem anchor_of_window {b β_uv : ℝ} (hb : 0 ≤ b) (hle : β_uv ≤ b) (h : SU2ColdWindowUpTo b) :
    ∃ N : ℕ, 0 < N ∧
      β_uv ≤ dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup N 0 := by
  obtain ⟨N, hN, hcold⟩ := exists_cold_box_of_window hb h
  exact ⟨N, hN, Aperanton.OneColdBoxAnchor.anchor_of_one_cold_box
    su2IsCompactConnectedSimpleLieGroup hN hle hcold⟩

/-- **FS6.** The statement of FS5 gives the anchor at every `β_uv ≤ 73/400`. -/
theorem anchor_of_fluxSurfaceGasWindowStatement (h : FluxSurfaceGasWindowStatement) {β_uv : ℝ}
    (hle : β_uv ≤ recordThreshold) :
    ∃ N : ℕ, 0 < N ∧
      β_uv ≤ dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup N 0 :=
  anchor_of_window (by norm_num [recordThreshold]) hle h

/-! ## FS7. The threshold of the record against the first size condition of the anchor -/

/-- **FS7.** For a faithful carrier whose constant `c_R` is at least `4`, the threshold of the
record, `73/400`, is below the one-loop slope `11 c_R / (24 π²)` of the carrier. -/
theorem recordThreshold_lt_faithfulOneLoopSlope {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (h4 : 4 ≤ F.c_R) :
    recordThreshold < faithfulOneLoopSlope F := by
  have hpi := Real.pi_lt_d2
  have hpi_pos := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < 315 / 100 * (315 / 100) := by nlinarith
  have hden : (0 : ℝ) < 24 * Real.pi ^ 2 := by positivity
  have h1 : (73 / 400 : ℝ) < 11 / (24 * Real.pi ^ 2) * 4 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
    nlinarith
  have h2 : 11 / (24 * Real.pi ^ 2) * 4 ≤ 11 / (24 * Real.pi ^ 2) * F.c_R :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  unfold recordThreshold faithfulOneLoopSlope
  linarith

/-- **FS7.** A threshold `β_uv` that meets the first size condition of root 1283's
`coldSequence_of_one_cold_box_and_sandwich` (the one-loop slope of the carrier is at most
`β_uv`), for a carrier with `c_R ≥ 4`, lies above `73/400`. -/
theorem recordThreshold_lt_of_firstSizeCondition {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (h4 : 4 ≤ F.c_R) {β_uv : ℝ}
    (hc1 : faithfulOneLoopSlope F ≤ β_uv) : recordThreshold < β_uv :=
  (recordThreshold_lt_faithfulOneLoopSlope F h4).trans_le hc1

/-- **FS7.** The same for SU(2) and a carrier whose constant is the Killing ratio of the group,
which is `4`: the window of FS5 ends below every threshold that meets that size condition, so
FS6 gives an anchor at no such threshold. -/
theorem su2_recordThreshold_lt_of_firstSizeCondition {d : ℕ}
    (F : FaithfulGaugeCarrier SU2Group d)
    (hcR : F.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup) {β_uv : ℝ}
    (hc1 : faithfulOneLoopSlope F ≤ β_uv) : recordThreshold < β_uv :=
  recordThreshold_lt_of_firstSizeCondition F
    (le_of_eq (by
      rw [hcR, Aperanton.CompactSimpleGaugeData4D.killingRatio_su2_eq_kappaFund.1])) hc1

/-! ## FI. The four inputs of the record, by name -/

/-- **FI.** The four inputs under which the record reads its threshold (canon entry T-794 as
corrected on
2026-11-05).  A name is not a proposition: the propositions are written on the page of the gas. -/
inductive RecordInput
  /-- The neck lemma: the bound on a decoration whose attachment cycle separates the leaf, whose
  two sides may
  then carry different spins. -/
  | neck
  /-- The cycle gluing of the composite tree: a composite of two constituents glued along a cycle
  is bounded by
  twice the product of the bounds on its constituents. -/
  | cycleGluing
  /-- The joint decoration bound of the dressing on contact rests, on rests at raised or integer
  spin and for
  branched decorations at higher spin, with the rows of the local table for the vertex stars of a
  rest pinched at
  a vertex. -/
  | contactRestDressing
  /-- The term for the polymers that contain no even subset, priced by Finner's inequality, none
  below twenty-two
  plaquettes. -/
  | noEvenSubset
  deriving DecidableEq

/-- **FI.** The record names four inputs. -/
theorem recordInput_cases (i : RecordInput) :
    i = .neck ∨ i = .cycleGluing ∨ i = .contactRestDressing ∨ i = .noEvenSubset := by
  cases i <;> simp

end Aperanton.FluxSurfaceGasTable
