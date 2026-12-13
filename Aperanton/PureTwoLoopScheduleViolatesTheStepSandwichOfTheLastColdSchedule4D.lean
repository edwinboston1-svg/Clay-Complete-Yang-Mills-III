/-
  Aperanton.PureTwoLoopScheduleViolatesTheStepSandwichOfTheLastColdSchedule4D
  The pure two-loop schedule violates the two-loop step sandwich that the first statement gives to
  the last cold schedule.
-/
import Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
import Aperanton.GroundedYangMillsSimplyConnected4D
import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.CorrelatorAsymptoticFreedomTarget4D

set_option linter.style.header false

/-!
# The pure two-loop schedule is no orbit of the step law of the last cold schedule

WHAT IT PROVES. For every group datum, every carrier, every starting coupling, every constant and
every tail: the pure two-loop schedule (the read schedule with its correction term set to zero)
violates the two-loop step sandwich with remainder C/b^2 that the first statement gives to the
last cold schedule. FROM WHICH HYPOTHESES: none. ITS STRENGTH: a tool of the sixth statement; it
proves nothing toward it. It says that the explicit schedules of the read class are not orbits of
the step law, so a filling of the sixth statement that reads the reference coupling of a regular
change off such a schedule with a second-order remainder is ruled out.

The kernel accepted this text on 2026-12-11 (the check `dd210d971e0e`). `Target` is the
statement as it was fixed before the proof was read; `claim` is the proof.
-/

namespace Aperanton.PureTwoLoopScheduleViolatesTheStepSandwichOfTheLastColdSchedule4D

/-- The statement that was put to the kernel, which `claim` proves. -/
def Target : Prop :=
  ((∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space
    G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (L :
    Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) (β_cross C_rem : ℝ) (m₀ : ℕ),
    ¬ (∀ m : ℕ, m₀ ≤ m → |Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross (fun
    _ => 0) (m + 1) - Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross (fun _
    => 0) m - Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L * Real.log 2 -
    Aperanton.CorrelatorAsymptoticFreedomTarget4D.twoLoopRatio4D G L *
    (Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) ^ 2 * Real.log 2 /
    Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross (fun _ => 0) m| ≤ C_rem /
    (Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross (fun _ => 0) m) ^ 2)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space
    G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (d : ℕ) (F :
    Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d) (β₁ C_rem : ℝ) (m₀ : ℕ), ¬ (∀ m :
    ℕ, m₀ ≤ m → |Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁
    (fun _ => 0) (m + 1) -
    Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ (fun _ => 0) m -
    Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2 - (51 / 121 :
    ℝ) * (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F) ^ 2 * Real.log 2 /
    Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ (fun _ => 0) m|
    ≤ C_rem / (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ (fun
    _ => 0) m) ^ 2)))

theorem benchS6_div_mul_sq (Y b : ℝ) (hb0 : b ≠ 0) : Y / b * b ^ 2 = Y * b := by
  rw [div_mul_eq_mul_div, div_eq_iff hb0]
  ring

theorem benchS6_pointwise (c h κ C u : ℝ) (hc : 0 < c) (hh : 0 < h) (hh1 : h ≤ 1)
    (hκ0 : 0 < κ) (hu : 1 ≤ u)
    (hlog : (2 * max C 0 / (c ^ 3 * κ * h) + h) / κ < Real.log u)
    (Hs : |c * (u + h + κ * Real.log (u + h)) - c * (u + κ * Real.log u) - c * h
            - κ * c ^ 2 * h / (c * (u + κ * Real.log u))|
          ≤ C / (c * (u + κ * Real.log u)) ^ 2) : False := by
  have hu0 : 0 < u := by linarith
  have huh : 0 < u + h := by linarith
  have hℓ0 : 0 ≤ Real.log u := Real.log_nonneg hu
  have hg_lb : h ≤ (u + h) * (Real.log (u + h) - Real.log u) := by
    have ht := Real.log_le_sub_one_of_pos (div_pos hu0 huh)
    rw [Real.log_div hu0.ne' huh.ne'] at ht
    have hm := mul_le_mul_of_nonneg_right ht huh.le
    have e : (u / (u + h) - 1) * (u + h) = -h := by
      rw [sub_mul, div_mul_cancel₀ _ huh.ne', one_mul]
      ring
    have e2 : (Real.log u - Real.log (u + h)) * (u + h)
        = -((u + h) * (Real.log (u + h) - Real.log u)) := by ring
    linarith
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = Real.log u := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = Real.log (u + h) - Real.log u := ⟨_, rfl⟩
  rw [← hgdef] at hg_lb
  rw [← hℓdef] at Hs hlog hℓ0
  have hκℓ : 0 ≤ κ * ℓ := mul_nonneg hκ0.le hℓ0
  have hw : 0 < u + κ * ℓ := by linarith
  have hb : 0 < c * (u + κ * ℓ) := mul_pos hc hw
  have hX : c * (u + h + κ * Real.log (u + h)) - c * (u + κ * ℓ) - c * h = c * κ * g := by
    rw [hgdef, hℓdef]
    ring
  rw [hX] at Hs
  have hle := (abs_le.mp Hs).2
  have hb2 : 0 < (c * (u + κ * ℓ)) ^ 2 := pow_pos hb 2
  have hmul := (le_div_iff₀ hb2).mp hle
  have hexp : (c * κ * g - κ * c ^ 2 * h / (c * (u + κ * ℓ))) * (c * (u + κ * ℓ)) ^ 2
      = c ^ 3 * κ * (u + κ * ℓ) * ((u + κ * ℓ) * g - h) := by
    rw [sub_mul, benchS6_div_mul_sq _ _ hb.ne']
    ring
  rw [hexp] at hmul
  have hK3 : 0 < c ^ 3 * κ := mul_pos (pow_pos hc 3) hκ0
  have hK : 0 < c ^ 3 * κ * h := mul_pos hK3 hh
  have h4 := (div_lt_iff₀ hκ0).mp hlog
  have h5 : 2 * max C 0 / (c ^ 3 * κ * h) < ℓ * κ - h := by linarith
  have h6 := (div_lt_iff₀ hK).mp h5
  have hC1 : C ≤ max C 0 := le_max_left _ _
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have p1 := mul_le_mul_of_nonneg_right hmul huh.le
  have hKww : 0 ≤ c ^ 3 * κ * (u + κ * ℓ) * (u + κ * ℓ) :=
    mul_nonneg (mul_nonneg hK3.le hw.le) hw.le
  have p2 := mul_le_mul_of_nonneg_left hg_lb hKww
  have p3 := mul_lt_mul_of_pos_right h6 hw
  have p4 := mul_le_mul_of_nonneg_right hC1 huh.le
  have p5 : max C 0 * (u + h) ≤ max C 0 * (2 * (u + κ * ℓ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC0
  have e1 : c ^ 3 * κ * (u + κ * ℓ) * ((u + κ * ℓ) * g - h) * (u + h)
      = c ^ 3 * κ * (u + κ * ℓ) * (u + κ * ℓ) * ((u + h) * g)
        - c ^ 3 * κ * (u + κ * ℓ) * h * (u + h) := by ring
  have e2 : (ℓ * κ - h) * (c ^ 3 * κ * h) * (u + κ * ℓ)
      = c ^ 3 * κ * (u + κ * ℓ) * (u + κ * ℓ) * h
        - c ^ 3 * κ * (u + κ * ℓ) * h * (u + h) := by ring
  have e3 : max C 0 * (2 * (u + κ * ℓ)) = 2 * max C 0 * (u + κ * ℓ) := by ring
  linarith

theorem benchS6_key (c : ℝ) (hc : 0 < c) (bc C : ℝ) (s₀ : ℕ) :
    ¬ (∀ s : ℕ, s₀ ≤ s →
      |(bc + ((s + 1 : ℕ) : ℝ) * (c * Real.log 2) +
            c * (51 / 121 : ℝ) * Real.log (bc / c + ((s + 1 : ℕ) : ℝ) * Real.log 2) + 0)
          - (bc + (s : ℝ) * (c * Real.log 2) +
            c * (51 / 121 : ℝ) * Real.log (bc / c + (s : ℝ) * Real.log 2) + 0)
          - c * Real.log 2
          - (51 / 121 : ℝ) * c ^ 2 * Real.log 2 /
            (bc + (s : ℝ) * (c * Real.log 2) +
              c * (51 / 121 : ℝ) * Real.log (bc / c + (s : ℝ) * Real.log 2) + 0)|
        ≤ C / (bc + (s : ℝ) * (c * Real.log 2) +
              c * (51 / 121 : ℝ) * Real.log (bc / c + (s : ℝ) * Real.log 2) + 0) ^ 2) := by
  intro H
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hc' : c ≠ 0 := hc.ne'
  have hcbc : c * (bc / c) = bc := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hc'
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ,
      B = (2 * max C 0 / (c ^ 3 * (51 / 121 : ℝ) * Real.log 2) + Real.log 2) / (51 / 121 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = Real.exp (max B 0 + 1) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by
    rw [hTdef]
    exact Real.one_le_exp (by have := le_max_right B 0; linarith)
  have hTlog : B < Real.log T := by
    rw [hTdef, Real.log_exp]
    have := le_max_left B 0
    linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = s₀ + Nat.ceil ((T - bc / c) / Real.log 2) := ⟨_, rfl⟩
  have hs₀ : s₀ ≤ s := by
    rw [hsdef]
    exact Nat.le_add_right _ _
  have hceil : (T - bc / c) / Real.log 2 ≤ (s : ℝ) := by
    have h1 : (T - bc / c) / Real.log 2 ≤ (Nat.ceil ((T - bc / c) / Real.log 2) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((T - bc / c) / Real.log 2) : ℝ) ≤ (s : ℝ) := by
      rw [hsdef]
      push_cast
      have h3 : (0 : ℝ) ≤ (s₀ : ℝ) := Nat.cast_nonneg s₀
      linarith
    linarith
  have hTu : T ≤ bc / c + (s : ℝ) * Real.log 2 := by
    have h7 := (div_le_iff₀ hh).mp hceil
    linarith
  have hu : 1 ≤ bc / c + (s : ℝ) * Real.log 2 := le_trans hT1 hTu
  have hT0 : 0 < T := by linarith
  have hlogu : B < Real.log (bc / c + (s : ℝ) * Real.log 2) :=
    lt_of_lt_of_le hTlog (Real.log_le_log hT0 hTu)
  have Hs := H s hs₀
  have E0 : bc + (s : ℝ) * (c * Real.log 2) +
        c * (51 / 121 : ℝ) * Real.log (bc / c + (s : ℝ) * Real.log 2) + 0
      = c * (bc / c + (s : ℝ) * Real.log 2
          + (51 / 121 : ℝ) * Real.log (bc / c + (s : ℝ) * Real.log 2)) := by
    linear_combination (-1 : ℝ) * hcbc
  have hu1 : bc / c + ((s + 1 : ℕ) : ℝ) * Real.log 2
      = bc / c + (s : ℝ) * Real.log 2 + Real.log 2 := by
    push_cast
    ring
  have E1 : bc + ((s + 1 : ℕ) : ℝ) * (c * Real.log 2) +
        c * (51 / 121 : ℝ) * Real.log (bc / c + ((s + 1 : ℕ) : ℝ) * Real.log 2) + 0
      = c * (bc / c + (s : ℝ) * Real.log 2 + Real.log 2
          + (51 / 121 : ℝ) * Real.log (bc / c + (s : ℝ) * Real.log 2 + Real.log 2)) := by
    rw [hu1]
    push_cast
    linear_combination (-1 : ℝ) * hcbc
  rw [E1, E0] at Hs
  rw [hBdef] at hlogu
  exact benchS6_pointwise c (Real.log 2) (51 / 121) C (bc / c + (s : ℝ) * Real.log 2)
    hc hh hh1 (by norm_num) hu hlogu Hs

theorem benchS6_groupSchedule (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (β_cross C_rem : ℝ) (m₀ : ℕ) :
    ¬ (∀ m : ℕ, m₀ ≤ m →
      |Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross (fun _ => 0) (m + 1)
        - Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross (fun _ => 0) m
        - Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L * Real.log 2
        - Aperanton.CorrelatorAsymptoticFreedomTarget4D.twoLoopRatio4D G L
            * (Aperanton.ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) ^ 2 * Real.log 2
          / Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross (fun _ => 0) m|
      ≤ C_rem /
        (Aperanton.TwoLoopRescaledSchedule4D.twoLoopBetaSchedule G L β_cross (fun _ => 0) m) ^ 2) :=
            by
  intro H
  rw [Aperanton.CorrelatorAsymptoticFreedomTarget4D.twoLoopRatio4D_eq G L] at H
  exact benchS6_key _
    (Aperanton.CorrelatorAsymptoticFreedomTarget4D.oneLoopBetaSlope4D_pos G L)
    β_cross C_rem m₀ H

theorem benchS6_faithfulSchedule (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) (F : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G d)
    (β₁ C_rem : ℝ) (m₀ : ℕ) :
    ¬ (∀ m : ℕ, m₀ ≤ m →
      |Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ (fun _ => 0) (m
          + 1)
        - Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ (fun _ => 0)
            m
        - Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F * Real.log 2
        - (51 / 121 : ℝ) * (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F) ^ 2
            * Real.log 2
          / Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ (fun _ =>
              0) m|
      ≤ C_rem /
        (Aperanton.GroundedYangMillsSimplyConnected4D.faithfulTwoLoopBetaSchedule F β₁ (fun _ => 0)
            m) ^ 2) := by
  intro H
  have hc₁ : 0 < Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope F := by
    unfold Aperanton.GroundedYangMillsSimplyConnected4D.faithfulOneLoopSlope
    have := F.hc_R_pos
    positivity
  exact benchS6_key _ hc₁ β₁ C_rem m₀ H

theorem claim : Target := by
  unfold Target
  refine ⟨?_, ?_⟩
  · intro G _ _ _ _ _ _ _ _ L β_cross C_rem m₀
    exact benchS6_groupSchedule G L β_cross C_rem m₀
  · intro G _ _ _ _ _ _ _ _ d F β₁ C_rem m₀
    exact benchS6_faithfulSchedule G d F β₁ C_rem m₀

end Aperanton.PureTwoLoopScheduleViolatesTheStepSandwichOfTheLastColdSchedule4D
