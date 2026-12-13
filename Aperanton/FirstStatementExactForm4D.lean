/-
  Aperanton.FirstStatementExactForm4D
  The first statement as the Main Theorem takes it is exactly a whole-tilt sign for some sharpness
  together with the upper endpoint inequality on the last cold coupling of the doubled box; the
  reverse bound that its third clause names is false at its own arguments.
-/
import Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D

set_option linter.style.header false

/-
  THE FIRST STATEMENT AT ITS EXACT STRENGTH: THE SIGN OF THE TILT SLOPE ALONG THE WHOLE TILT,
  AND THE UPPER ENDPOINT OF THE DOUBLED BOX.

  WHAT IT PROVES.
  (1) not_stapledReverseBoundAtCold_of_lastColdOf_lt.  For every sharpness a and every coupling
      b_plus above the last cold coupling of the side N, the reverse bound at the cold tilts
      from (b_plus, N) to the last cold coupling of the side 2 N, at slack 0 and bar 1/75, is
      false.
  (2) reverseClause_iff_upperEndpoint.  The third clause of the two-loop sandwich at cold tilts
      (root 942) is the inequality  lastColdOf (2 N) <= lastColdOf N + D1 + D2.
  (3) stapledStepBoundAtCold_zero_iff_wholeTilt.  At slack 0, for a box below the bar, the bound
      at the cold tilts is the sign of the tilt slope on the whole of [0, 1].
  (4) uvColdTiltSandwich_iff_wholeTilt_and_upperEndpoint.  The sandwich holds if and only if
      0 <= C_rem and, at every side N whose last cold coupling b is at or above the threshold:
      the lower coupling b + D(b) - C_rem / b^2 is nonnegative; some sharpness has tilt slope
      at most 0 on the whole of [0, 1] along the tilt from (b, N) to that coupling on 2 N; and
      lastColdOf (2 N) <= b + D(b) + C_rem / b^2.

  FROM WHICH HYPOTHESES.  None beyond the ones each statement names.  (1) and (2) rest on the
  backward transfer of root 942 and on the bar identity of the last cold coupling; (3) on the
  arch squeeze of root 955.

  DOMAIN.  (1), (2): every compact connected simple Lie group datum, every side N >= 1, every
  real sharpness.  (3): every compact second countable Hausdorff group with a continuous
  plaquette function.  (4): every such datum with a faithful carrier, every threshold and
  constant.

  WHAT IT IS NOT.  It proves the sandwich at no threshold.  It says which statement the
  sandwich is: the reverse bound that its third clause names holds of nothing, and the cold
  tilts of its second clause are all the tilts.
-/

namespace Aperanton.FirstStatementIsTheWholeTiltSignAndTheUpperEndpoint4D

/-- (1) Above the last cold coupling of the side `N`, the reverse bound at the cold tilts to
    the last cold coupling of the side `2 N` holds for no sharpness. -/
theorem not_stapledReverseBoundAtCold_of_lastColdOf_lt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N : ℕ) [NeZero N] (a b_plus : ℝ)
    (hlt : Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N < b_plus) :
    ¬ Aperanton.UVTwistedStapledTwoLoopIncrement4D.StapledReverseBoundAtCold G
        L.carrier.wilsonPlaq a b_plus
        (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N)) 0 (1 / 75) N := by
  intro hrev
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2N_pos : 0 < 2 * N := Nat.mul_pos two_pos hN_pos
  have hb_pos : 0 < Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N :=
    Aperanton.SimpleLieMatrixReduction4D.lastColdOf_pos G L hN_pos
  have hβ2_pos : 0 < Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) :=
    Aperanton.SimpleLieMatrixReduction4D.lastColdOf_pos G L h2N_pos
  have hbar_2N : Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
      (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N)) (2 * N) = 1 / 80 :=
    Aperanton.SimpleLieMatrixReduction4D.lastColdOf_bar G L h2N_pos
  have hgap2 : Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
      (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N)) (2 * N) + 0 < 1 / 75 := by
    rw [hbar_2N]
    norm_num
  have hle :=
    Aperanton.UVTwistedStapledTwoLoopIncrement4D.swapDefect4D_coarse_le_of_stapledReverseBoundAtCold
      G L.carrier.continuous_wilsonPlaq a hβ2_pos.le (lt_trans hb_pos hlt).le le_rfl N hgap2 hrev
  rw [hbar_2N, add_zero] at hle
  have hcontra := Aperanton.SimpleLieMatrixReduction4D.le_lastColdOf G L hN_pos hle
  linarith

/-- (2) The third clause of the sandwich is the upper endpoint of the doubled box. -/
theorem reverseClause_iff_upperEndpoint
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N : ℕ) [NeZero N] (D₁ D₂ : ℝ) :
    (∀ b_plus : ℝ, Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N < b_plus →
        Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) = b_plus + D₁ + D₂ →
        ∃ a_hi : ℝ,
          Aperanton.UVTwistedStapledTwoLoopIncrement4D.StapledReverseBoundAtCold G
            L.carrier.wilsonPlaq a_hi b_plus
            (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N)) 0 (1 / 75) N) ↔
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) ≤
        Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N + D₁ + D₂ := by
  constructor
  · intro h
    by_contra hgt
    have hlt : Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N + D₁ + D₂ <
        Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) := not_le.mp hgt
    have hb : Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N <
        Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) - D₁ - D₂ := by linarith
    have heq : Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) =
        Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) - D₁ - D₂ + D₁ + D₂ := by
      ring
    obtain ⟨a_hi, ha_hi⟩ :=
      h (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) - D₁ - D₂) hb heq
    exact not_stapledReverseBoundAtCold_of_lastColdOf_lt L N a_hi
      (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) - D₁ - D₂) hb ha_hi
  · intro h b_plus hlt heq
    exfalso
    linarith

open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D in
/-- (3) At slack `0`, below the bar, the bound at the cold tilts is the sign of the tilt slope
    on the whole of `[0, 1]`. -/
theorem stapledStepBoundAtCold_zero_iff_wholeTilt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ) {β b bar : ℝ}
    (hβ : 0 ≤ β) (hb : 0 ≤ b) (N : ℕ) [NeZero N]
    (hgap : Aperanton.LatticeGaugeModel4D.swapDefect4D G s b N < bar) :
    Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D.StapledStepBoundAtCold G s a b β 0
        bar N ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D.tiltSlope G s a β b N t ≤ 0 := by
  constructor
  · intro h
    exact (stapledStepBoundAtCold_zero_forces_global_nonpos_tiltSlope_and_arch_squeeze
      hs a hβ hb N hgap h).1
  · intro h
    exact fun t ht _ => h t ⟨ht.1, ht.2.le⟩

/-- (4) THE FIRST STATEMENT AT ITS EXACT STRENGTH. -/
theorem uvColdTiltSandwich_iff_wholeTilt_and_upperEndpoint
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) {d : ℕ}
    (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d) (β_uv C_rem : ℝ) :
    Aperanton.UVTwistedStapledTwoLoopIncrement4D.UVColdTiltTwoLoopSandwichAboveHyp L F β_uv
        C_rem ↔
      (0 ≤ C_rem ∧ ∀ (N : ℕ) [NeZero N],
        β_uv ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N →
        (0 ≤ Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N +
            Aperanton.UVTwistedStapledTwoLoopIncrement4D.caswellJonesDyadicIncrement F
              (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) -
            C_rem / (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) ^ (2 : ℕ)) ∧
        (∃ a_lo : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D.tiltSlope G
            L.carrier.wilsonPlaq a_lo
            (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N +
              Aperanton.UVTwistedStapledTwoLoopIncrement4D.caswellJonesDyadicIncrement F
                (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) -
              C_rem / (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) ^ (2 : ℕ))
            (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) N t ≤ 0) ∧
        Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (2 * N) ≤
          Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N +
            Aperanton.UVTwistedStapledTwoLoopIncrement4D.caswellJonesDyadicIncrement F
              (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) +
            C_rem / (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) ^ (2 : ℕ)) := by
  constructor
  · intro h
    refine ⟨h.1, fun N _ hN => ?_⟩
    have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hb_pos : 0 < Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N :=
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf_pos G L hN_pos
    have hgap : Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
        (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) N < 1 / 75 := by
      rw [Aperanton.SimpleLieMatrixReduction4D.lastColdOf_bar G L hN_pos]
      norm_num
    obtain ⟨hnn, ⟨a_lo, ha_lo⟩, hhi⟩ := h.2 N hN
    exact ⟨hnn,
      ⟨a_lo, (stapledStepBoundAtCold_zero_iff_wholeTilt L.carrier.continuous_wilsonPlaq a_lo
        hnn hb_pos.le N hgap).mp ha_lo⟩,
      (reverseClause_iff_upperEndpoint L N _ _).mp hhi⟩
  · rintro ⟨hC, h⟩
    refine ⟨hC, fun N _ hN => ?_⟩
    have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hb_pos : 0 < Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N :=
      Aperanton.SimpleLieMatrixReduction4D.lastColdOf_pos G L hN_pos
    have hgap : Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq
        (Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L N) N < 1 / 75 := by
      rw [Aperanton.SimpleLieMatrixReduction4D.lastColdOf_bar G L hN_pos]
      norm_num
    obtain ⟨hnn, ⟨a_lo, ha_lo⟩, hup⟩ := h N hN
    exact ⟨hnn,
      ⟨a_lo, (stapledStepBoundAtCold_zero_iff_wholeTilt L.carrier.continuous_wilsonPlaq a_lo
        hnn hb_pos.le N hgap).mpr ha_lo⟩,
      (reverseClause_iff_upperEndpoint L N _ _).mpr hup⟩

end Aperanton.FirstStatementIsTheWholeTiltSignAndTheUpperEndpoint4D
