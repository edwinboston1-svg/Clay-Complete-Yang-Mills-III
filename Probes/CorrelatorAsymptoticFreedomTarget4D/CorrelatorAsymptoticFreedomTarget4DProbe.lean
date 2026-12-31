import Aperanton.CorrelatorAsymptoticFreedomTarget4D

/-!
# Probe of `CorrelatorAsymptoticFreedomTarget4D`: known answers

Each example is a statement with a definite value; a changed definition or theorem of the module
makes it fail.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D

/-- K1: the two-loop ratio at SU(2) is `51 / 121`. -/
example : twoLoopRatio4D SU2Group su2IsCompactConnectedSimpleLieGroup = 51 / 121 :=
  twoLoopRatio4D_eq SU2Group su2IsCompactConnectedSimpleLieGroup

/-- K2: at SU(2) the correlator coupling is `11 / (6 π²)` times the square root. -/
example (c : ℝ) (tp : ℝ → ℝ) (r : ℝ) :
    corrBeta4D SU2Group su2IsCompactConnectedSimpleLieGroup c tp r =
      11 / (6 * Real.pi ^ 2) * Real.sqrt (c / (r ^ 8 * tp r)) := by
  unfold corrBeta4D
  rw [oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2.2]

/-- K3: the two-loop model with the ratio `51 / 121` meets the law at SU(2), at the scale `1`
    and the constant `1`. -/
example : CorrTwoLoopAsymptotic4D SU2Group su2IsCompactConnectedSimpleLieGroup 1 1
    (twoLoopModelRadial 1 (51 / 121) 1) := by
  have h := corrTwoLoopAsymptotic_twoLoopModel SU2Group su2IsCompactConnectedSimpleLieGroup
    (c_AF := 1) (Λ := 1) one_pos one_pos
  rwa [twoLoopRatio4D_eq] at h

/-- K4: the one-loop model of the scale `1` is refused at SU(2) at the scale `7`. -/
example : ¬ CorrTwoLoopAsymptotic4D SU2Group su2IsCompactConnectedSimpleLieGroup 1 7
    (oneLoopModelRadial 1 1) :=
  not_corrTwoLoopAsymptotic_oneLoopModel SU2Group su2IsCompactConnectedSimpleLieGroup
    one_pos one_pos (by norm_num)

/-- K5: three times the scale is refused. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {c Λ : ℝ} {tp : ℝ → ℝ} (hΛ : 0 < Λ)
    (h : CorrTwoLoopAsymptotic4D G L c Λ tp) :
    ¬ CorrTwoLoopAsymptotic4D G L c (3 * Λ) tp := fun h3 ↦ by
  have heq := corrTwoLoop_scale_unique G L hΛ (mul_pos (by norm_num) hΛ) h h3
  linarith

/-- K6: the bridge keeps the constant, the two-point function and the gap, and sets the scale. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    (Q : ClayCompleteYangMills4D G L) {Λ : ℝ} (hΛ : 0 < Λ)
    (hcorr : CorrTwoLoopAsymptotic4D G L Q.jw2_asymptotic_freedom.c_AF Λ
      Q.jw2_asymptotic_freedom.twoPointRadial) :
    (clayCompleteCorrelator_of_latticeTyped Q hΛ hcorr).jw2_asymptotic_freedom.c_AF =
        Q.jw2_asymptotic_freedom.c_AF ∧
      (clayCompleteCorrelator_of_latticeTyped Q hΛ hcorr).jw2_asymptotic_freedom.twoPointRadial =
        Q.jw2_asymptotic_freedom.twoPointRadial ∧
      (clayCompleteCorrelator_of_latticeTyped Q hΛ hcorr).jw2_asymptotic_freedom.Λ_YM = Λ ∧
      (clayCompleteCorrelator_of_latticeTyped Q hΛ hcorr).Δ = Q.Δ :=
  ⟨rfl, rfl, rfl, rfl⟩

end
