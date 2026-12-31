import Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

set_option autoImplicit false

namespace Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DProbe2

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4D

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder: the same binder list and the same call, with the bent place as the module's row has
-- it. If one of these did not compile, the refusal of its control would decide nothing.

-- The unbent copy of `Forged1` (the control asks `2 * r ≤ M` for `4 * r + 5 ≤ M`).
theorem unbent_forged1 {M r : ℕ} [NeZero M] (hM : 4 * r + 5 ≤ M) :
    (evenThinCollarPlaqSet4D M r).card = r ^ 3 :=
  card_evenThinCollarPlaqSet4D hM

-- The unbent copy of `Forged2` (the control asks `4 < δ_col` for `δ_col ≤ 4`).
theorem unbent_forged2
    {M r : ℕ} [NeZero M] (hr1 : 1 ≤ r) (hM : 4 * r + 5 ≤ M)
    {δ_col : ℝ} (hδ : δ_col ≤ 4) :
    su2EvenCollarCutoffFoil4D M r ∉
      evenThinCollarGoodEvent4D su2FaithfulCarrierETCM δ_col M r :=
  (su2EvenCollarCutoffFoil_refused_by_evenThinCollar hr1 hM).2.2 hδ

-- The unbent copy of `Forged3` (which weakens the cap on `R` inside the conclusion), of
-- `Forged4` (which asks a coupling that tends to 1) and of `Forged5` (which asks a side
-- schedule that tends to 3): `ETCM3` kept whole at the kernel's SU(2) carrier.
theorem unbent_forged3_4_5
    {C_sh δ_col : ℝ} (hC_sh : 0 < C_sh) (hδ : 0 < δ_col)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      (R : ℝ) ≤ (C_sh * δ_col / 4) * β_sc m →
      ymExpect4D SU2Group su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (((⋂ j ∈ Finset.range (dyadicStepsTo R hR (twoLoopTorusSide M₁ K m / 8)),
          evenThinCollarGoodEvent4D su2FaithfulCarrierETCM δ_col (twoLoopTorusSide M₁ K m)
            (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp ((C_sh⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect SU2Group su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m) R 0
                  (plaqCubeCellField su2FaithfulCarrierETCM.wilsonPlaq 0) U -
                fieldMean su2FaithfulCarrierETCM.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField su2FaithfulCarrierETCM.wilsonPlaq)|))) ≤ 1 :=
  evenThinCollar_subBallistic_badTail_eventually_le_one su2FaithfulCarrierETCM hC_sh hδ
    hK_top hβ_top

-- The unbent copy of `Forged6` (which asks `0 ≤ β` for `1 ≤ β`): `ETCM2b` kept whole at the
-- kernel's SU(2) carrier.
theorem unbent_forged6 :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {M n r : ℕ} [NeZero M], M = 2 * n → 4 * r + 5 ≤ M →
      ∀ {β δ_col : ℝ}, 1 ≤ β →
        ymExpect4D SU2Group su2FaithfulCarrierETCM.wilsonPlaq β (cube4 M)
            ((evenThinCollarGoodEvent4D su2FaithfulCarrierETCM δ_col M r)ᶜ.indicator
              fun _ ↦ (1 : ℝ)) ≤
          (C_rate * β ^ (8 * Module.finrank ℝ su2FaithfulCarrierETCM.lieAlg) *
            Real.exp (-(β * δ_col))) ^ (r ^ 3) := by
  obtain ⟨C_rate, hC_pos, hbound⟩ :=
    evenThinCollarGoodEvent4D_compl_prob_le_evenBox su2FaithfulCarrierETCM
  refine ⟨C_rate, hC_pos, fun {M n r} _ hMn hM {β δ_col} hβ ↦ ?_⟩
  exact hbound hMn hM hβ

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3_4_5
#print axioms unbent_forged6

end Aperanton.EvenThinCollarMultiPlaqTailAndSubBallisticHoffB4DProbe2
