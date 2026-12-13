/-
  Aperanton.FourPointFloorFailsAtTheHaarSchedule4D
  The floor of the four-point cumulant is false at the schedule 0: a control of the new hypothesis
  at its degenerate case.
-/
import Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D

set_option linter.style.header false

/-!
# The floor of the four-point cumulant fails where the measure is the product of Haar measures

WHAT IT PROVES. The floor of Wilson's own rescaled four-point cumulant, which the finish line of
FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D takes in the place of the fourth
statement, is false at the schedule 0 for every group, carrier, scale and base side once the torus
exponent tends to infinity. FROM WHICH HYPOTHESES: none beyond that divergence. ITS STRENGTH: a
control. It shows that the floor is a statement about the Wilson weight: it cannot be met where
the measure is the product of Haar measures, so it is not satisfied for free.

The kernel accepted this text on 2026-12-11 (the check `35273953ad8c`). `Target` is the
statement as it was fixed before the proof was read; `claim` is the proof.
-/

namespace Aperanton.FourPointFloorFailsAtTheHaarSchedule4D

/-- The statement that was put to the kernel, which `claim` proves. -/
def Target : Prop :=
  (∀ {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc] [CompactSpace
    G_sc] [T2Space G_sc] [SecondCountableTopology G_sc] [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : Aperanton.CompactSimpleGaugeData4D.FaithfulGaugeCarrier G_sc d_sc) {ℓ_conf
    : ℝ} (_ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] {K : ℕ → ℕ}, Filter.Tendsto K Filter.atTop
    Filter.atTop → ¬
    Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D.CubeFieldFourPointFloorHyp
    F_sc ℓ_conf M₁ K (fun _ => (0 : ℝ)))

open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D in
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D in
theorem claim : Target := by
  unfold Target
  intro G_sc i1 i2 i3 i4 i5 i6 i7 i8 d_sc F_sc ℓ_conf hℓ M₁ i9 K hK h
  obtain ⟨T₀, δ4, hδ4, hev⟩ :=
    hUrs_of_cubeFieldFourPointFloor
      F_sc ℓ_conf M₁ K _ h
  have hz :=
    zero_beta_ursellCumulant4_eventually_zero_all_quadruples
      F_sc hℓ M₁ hK T₀
  obtain ⟨m, hm1, hm2⟩ := (hev.and hz).exists
  have h0 : δ4 ≤ 0 :=
    hm1.trans (le_of_eq ((congrArg (fun z : ℂ => ‖z‖) hm2).trans norm_zero))
  exact absurd hδ4 (not_lt.mpr h0)

end Aperanton.FourPointFloorFailsAtTheHaarSchedule4D
