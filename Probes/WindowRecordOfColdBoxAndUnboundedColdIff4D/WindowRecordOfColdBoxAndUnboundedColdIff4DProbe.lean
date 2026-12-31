import Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D

/-! Probe of `WindowRecordOfColdBoxAndUnboundedColdIff4D`: known answers.

Each example has a definite content; a changed definition or theorem of the module makes it fail. -/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D
open Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D

/-- K1: at concrete constants (a carrier of dimension two, the window `[0, 1 / 200]`, no
    dressing) `(UNB)` is the existence of records of the window at sides from some side
    `M_min ≥ 16` on and at bare couplings as large as asked. -/
example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (F : FaithfulGaugeCarrier G 2) :
    ∃ M_min : ℕ, 16 ≤ M_min ∧
      (UnboundedCold (swapDefect4D G F.wilsonPlaq) ↔
        ∀ B : ℝ, ∃ M₀ : ℕ, ∃ _ : NeZero M₀, M_min ≤ M₀ ∧
          ∃ T : GeneralRangeCoupledExitTheory G 2 F 2 0 M₀,
            B ≤ T.β_bare ∧
            InGeneralRangeCoupledExitTube G F 2 0 0 (1 / 200) 0 T) := by
  have hsmall : gradedKPDobrushinAlpha ((2 : ℕ) : ℝ) (1 / 200) 0 (0 / (1 / 2 : ℝ) ^ 2) (1 / 2) ≤
      1 - 1 / 2 := by
    unfold gradedKPDobrushinAlpha
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 200), abs_zero]
    norm_num
  obtain ⟨M_min, h8, _, hiff⟩ :=
    unboundedCold_iff_windowRecords G F 2 le_rfl (B_Φ := 0) (C_rect := 0)
      (β_target := 1 / 200) (ρ := 1 / 2) (γ₀ := 1 / 2) le_rfl le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsmall
  exact ⟨M_min, by omega, hiff⟩

/-- K2: a cold box of the side `N` gives a defect of at most `1 / 10240` at the side `8 N`. -/
example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (h : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) :
    swapDefect4D G (charPlaq G R) β (8 * N) ≤ 1 / 10240 := by
  have h3 := (swapDefect4D_two_pow_mul_le_of_cold G R β N h 3 le_rfl).2
  have he : 2 ^ 3 * N = 8 * N := by norm_num
  rw [he] at h3
  exact h3

/-- K3: at the sharpness `0` the stapled link kernel is the constant `1`. -/
example
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkKer G s 0 U ℓ v = 1 := by
  obtain ⟨hlo, hhi⟩ := stapledLinkKer_two_sided G hs hb 0 U ℓ v
  have h0 : (2 : ℝ) * (|(0 : ℝ)| * b) = 0 := by rw [abs_zero, zero_mul, mul_zero]
  rw [h0, neg_zero, Real.exp_zero] at hlo
  rw [h0, Real.exp_zero] at hhi
  exact le_antisymm hhi hlo
