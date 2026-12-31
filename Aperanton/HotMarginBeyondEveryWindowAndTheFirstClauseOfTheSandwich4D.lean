/-
  Aperanton.HotMarginBeyondEveryWindowAndTheFirstClauseOfTheSandwich4D
  Four results with no hypothesis on Wilson's weight: above the last cold coupling of the doubled
  box a box is above 1/75; every box stays above the bar by a positive margin at every coupling
  beyond any window above its last cold coupling; the first clause of the sandwich by cold tilts
  follows from the two size conditions of the finish line; and the sandwich follows from its
  second and third clauses there.
-/
import Aperanton.UVTwistedStapledTwoLoopIncrement4D
import Aperanton.SwapDefectSublevelSlopeAll4D
import Aperanton.SwapDefectSlope4D

set_option linter.style.header false

/-
  THE HOT MARGIN OF EVERY BOX BEYOND EVERY WINDOW ABOVE ITS LAST COLD COUPLING, AND THE FIRST
  CLAUSE OF THE SANDWICH BY COLD TILTS (HMW1 TO HMW4).

  WHAT IT BINDS.  The swap defect `swapDefect4D` of Wilson's weight of a compact connected
  simple Lie group `(G, L)`, the last cold coupling `lastColdOf` of a box, the two-loop
  increment `caswellJonesDyadicIncrement` of a faithful carrier, and the sandwich by cold tilts
  `UVColdTiltTwoLoopSandwichAboveHyp` (the first marked statement as the finish line takes it).

  WHAT IT PROVES, each with no hypothesis on Wilson's weight.
  HMW1 `one_div_seventy_five_lt_of_lastColdOf_double_lt`.  At every coupling above the last
       cold coupling of the side `2 N` the box of the side `N` has swap defect above `1/75`.
  HMW2 `exists_hot_margin_beyond_window`.  For every side `N > 0` and every `w > 0` there is
       `η > 0`, `η ≤ 1/1200`, with swap defect at least `1/80 + η` at EVERY coupling from
       `lastColdOf N + w` on.  This is the margin clause of the entry form of the step law
       (the hypothesis `hmargin0` of roots 1146, 1148, 1153), for every box and every window.
  HMW3 `sandwich_lower_coupling_nonneg`.  FROM the two size conditions of the finish line
       (`c₁ ≤ β_uv`, `C_rem ≤ (1/2) (c₁ log 2) β_uv²`) and `β_uv ≤ b`:
       `0 ≤ b + Δ₂(b) - C_rem / b²`, the first of the three clauses of the sandwich.
  HMW4 `uvColdTiltSandwich_of_tilt_and_reverse_clauses`.  FROM the two size conditions,
       `0 ≤ C_rem` and the second and third clauses at every side whose last cold coupling is
       at or above `β_uv`: the sandwich.

  FROM WHICH HYPOTHESES.  HMW1, HMW2: none.  HMW3: two inequalities between numbers.  HMW4: the
  two clauses of the sandwich that it does not prove.

  DOMAIN.  HMW1, HMW2: every compact connected simple Lie group datum, every side `N > 0`.
  HMW3, HMW4: every faithful carrier.

  WHAT IT IS NOT.  It proves no cold box and no step of the last cold coupling.  HMW2 gives the
  margin with no size: the entry form still asks that the total matching error be below it on
  the couplings between the window and the last cold coupling of the doubled box; beyond that
  coupling the margin is `1/1200` by HMW1.
-/

namespace Aperanton.HotMarginBeyondEveryWindowAndTheFirstClauseOfTheSandwich4D

/-- **HMW1.** Above the last cold coupling of the side `2 N` the box of the side `N` has swap
    defect above `1/75`: the doubling law read from the hot side. -/
theorem one_div_seventy_five_lt_of_lastColdOf_double_lt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) < x) :
    1 / 75 < Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x N := by
  by_contra hcon
  have h75 : Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x N ≤ 1 / 75 :=
    not_lt.mp hcon
  have h80 := Aperanton.Klitys.general_double_of_le_seventy_five G L x N h75
  have hle := Aperanton.SimpleLieMatrixReduction4D.le_lastColdOf G L
    (Nat.mul_pos two_pos hN) h80
  exact absurd hx (not_lt.mpr hle)

/-- **HMW2.** THE HOT MARGIN BEYOND EVERY WINDOW: for every side `N > 0` and every `w > 0`
    there is a positive margin `η ≤ 1/1200` by which the box of the side `N` stays above the
    bar at every coupling from `lastColdOf N + w` on. -/
theorem exists_hot_margin_beyond_window
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    {N : ℕ} (hN : 0 < N) {w : ℝ} (hw : 0 < w) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 1200 ∧ ∀ x : ℝ,
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N + w ≤ x →
      1 / 80 + η ≤ Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x N := by
  have hb₀pos : 0 < Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N :=
    Aperanton.SimpleLieMatrixReduction4D.lastColdOf_pos G L hN
  have hhot : ∀ x : ℝ, Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N + w ≤ x →
      1 / 80 < Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x N :=
    fun x hx => Aperanton.SimpleLieMatrixReduction4D.hot_above_lastColdOf G L hN
      (by linarith [hx, hw])
  have hfar : ∀ x : ℝ, Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) < x →
      1 / 80 + 1 / 1200 ≤
        Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x N := by
    intro x hx
    have h := one_div_seventy_five_lt_of_lastColdOf_double_lt L hN hx
    linarith [h]
  by_cases hcase : Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N + w ≤
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N)
  · have hcont : ContinuousOn
        (fun x : ℝ => Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x N)
        (Set.Icc (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N + w)
          (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N))) := by
      intro x hx
      have hxpos : 0 < x := by linarith [hx.1, hb₀pos, hw]
      exact (Aperanton.Klitys.hasDerivAt_swapDefect4D L.carrier.continuous_wilsonPlaq hxpos
        hN).continuousAt.continuousWithinAt
    obtain ⟨x₀, hx₀mem, hx₀min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr hcase) hcont
    have hpos : 0 <
        Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x₀ N - 1 / 80 := by
      have h := hhot x₀ hx₀mem.1
      linarith [h]
    refine ⟨min (Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x₀ N -
        1 / 80) (1 / 1200), lt_min hpos (by norm_num), min_le_right _ _, fun x hx => ?_⟩
    by_cases hxle : x ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N)
    · have hmin : Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x₀ N ≤
          Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x N :=
        isMinOn_iff.mp hx₀min x ⟨hx, hxle⟩
      have hml := min_le_left
        (Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x₀ N - 1 / 80)
        (1 / 1200 : ℝ)
      linarith [hmin, hml]
    · have hf := hfar x (not_le.mp hxle)
      have hmr := min_le_right
        (Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq x₀ N - 1 / 80)
        (1 / 1200 : ℝ)
      linarith [hf, hmr]
  · refine ⟨1 / 1200, by norm_num, le_rfl, fun x hx => ?_⟩
    exact hfar x (by linarith [not_le.mp hcase, hx])

/-- **HMW3.** THE FIRST CLAUSE OF THE SANDWICH IS AUTOMATIC: under the two size conditions of
    the finish line the lower coupling `b + Δ₂(b) - C_rem / b²` is not negative at every
    `b ≥ β_uv`. -/
theorem sandwich_lower_coupling_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d)
    {β_uv C_rem b : ℝ}
    (hc1 : Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hb : β_uv ≤ b) :
    0 ≤ b + Aperanton.UVTwistedStapledTwoLoopIncrement4D.caswellJonesDyadicIncrement F b -
      C_rem / b ^ (2 : ℕ) := by
  have hc : 0 < Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F := by
    unfold Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 < β_uv := lt_of_lt_of_le hc hc1
  have hbpos : 0 < b := lt_of_lt_of_le hβ hb
  have hb2 : 0 < b ^ (2 : ℕ) := pow_pos hbpos 2
  have hsq : β_uv ^ (2 : ℕ) ≤ b ^ (2 : ℕ) := pow_le_pow_left₀ hβ.le hb 2
  have hγ : 0 < Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F *
      Real.log 2 := mul_pos hc hlog2
  have hdiv : C_rem / b ^ (2 : ℕ) ≤ (1 / 2 : ℝ) *
      (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2) := by
    rw [div_le_iff₀ hb2]
    exact hrem.trans (mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) hγ.le))
  have h2 : 0 ≤ ((51 / 121 : ℝ) *
      Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ^ (2 : ℕ) *
      Real.log 2) / b :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlog2.le) hbpos.le
  have hΔ : Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2 ≤
      Aperanton.UVTwistedStapledTwoLoopIncrement4D.caswellJonesDyadicIncrement F b := by
    change _ ≤ Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F *
        Real.log 2 +
      ((51 / 121 : ℝ) *
        Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ^ (2 : ℕ) *
        Real.log 2) / b
    linarith [h2]
  linarith [hdiv, hΔ, hbpos, hγ]

/-- **HMW4.** THE SANDWICH FROM ITS SECOND AND THIRD CLAUSES at the arguments of the finish
    line: with the two size conditions and `0 ≤ C_rem`, the clause on the tilted slope and
    the clause on the reverse bound, at every side whose last cold coupling is at or above
    `β_uv`, give the sandwich by cold tilts. -/
theorem uvColdTiltSandwich_of_tilt_and_reverse_clauses
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d) {β_uv C_rem : ℝ}
    (hc1 : Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) *
      (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2) *
        β_uv ^ (2 : ℕ))
    (hC : 0 ≤ C_rem)
    (h : ∀ (N : ℕ) [NeZero N],
      β_uv ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N →
      (∃ a_lo : ℝ,
        Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D.StapledStepBoundAtCold G
          L.carrier.wilsonPlaq a_lo (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N)
          (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N +
            Aperanton.UVTwistedStapledTwoLoopIncrement4D.caswellJonesDyadicIncrement F
              (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) -
            C_rem / (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) ^ (2 : ℕ))
          0 (1 / 75) N) ∧
      (∀ b_plus : ℝ, Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N < b_plus →
        Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) =
          b_plus +
            Aperanton.UVTwistedStapledTwoLoopIncrement4D.caswellJonesDyadicIncrement F
              (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) +
            C_rem / (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) ^ (2 : ℕ) →
        ∃ a_hi : ℝ,
          Aperanton.UVTwistedStapledTwoLoopIncrement4D.StapledReverseBoundAtCold G
            L.carrier.wilsonPlaq a_hi b_plus
            (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N)) 0 (1 / 75) N)) :
    Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp L F β_uv
      C_rem := by
  refine ⟨hC, fun N _ hN => ?_⟩
  exact ⟨sandwich_lower_coupling_nonneg F hc1 hrem hN, (h N hN).1, (h N hN).2⟩

end Aperanton.HotMarginBeyondEveryWindowAndTheFirstClauseOfTheSandwich4D
