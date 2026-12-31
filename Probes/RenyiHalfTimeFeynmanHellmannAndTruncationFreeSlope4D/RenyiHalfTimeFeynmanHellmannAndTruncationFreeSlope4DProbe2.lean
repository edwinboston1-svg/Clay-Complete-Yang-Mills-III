import Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

/-!
  RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DProbe2.lean (written 2026-12-02).

  A second positive text for `RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D`. The landing's
  probe instantiates `RHFD1a` on `Fin 2`, `RHFD2c` and `RHFD4`; it holds no instance of `RHFD2a`,
  `RHFD2e`, `RHFD3b`, `RHFD3c`. This text holds the UNBENT copies of the four controls of the
  landing (the same statements and the same explicit calls, with the hypothesis as the module's
  row asks it), and `RHFD2e` kept whole at `SU(2)`: the unbent copy of `Forged5` (written with
  this text; it bends the lower envelope of the hypothesis `hev`). The unbent copy of `Forged6`
  (which bends the sublevel of `hslope_doubled` in `RHFD3c`) is `unbent_forged4`.

  Nothing here proves (UNB): `RHFD2e` takes the two envelopes of the Gram modes as given, and
  `RHFD3c` takes the slope bound of the doubled side as given.
-/

set_option autoImplicit false

namespace Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DProbe2

open Set Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.Klitys
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

/-- The unbent copy of `Forged1`: `RHFD1a` on `Fin 1` with `0 < t i`. -/
theorem unbent_forged1 {t : Fin 1 → ℝ} (ht : ∀ i : Fin 1, 0 < t i) :
    (∑ i : Fin 1, (t i) ^ 2 * Real.log (1 / (t i) ^ 2) ≤
      2 * (1 + ∑ i : Fin 1, (t i) ^ 2) *
        Real.log ((1 + ∑ i : Fin 1, t i) / (1 + ∑ i : Fin 1, (t i) ^ 2))) ∧
    (2 * (1 + ∑ i : Fin 1, (t i) ^ 2) *
        Real.log ((1 + ∑ i : Fin 1, t i) / (1 + ∑ i : Fin 1, (t i) ^ 2)) ≤
      (1 + ∑ i : Fin 1, (t i) ^ 2) * renyiHalfDefectFn t) :=
  @weighted_log_inv_le_two_log_ratio_and_renyiHalf (Fin 1) inferInstance t ht

/-- The unbent copy of `Forged2`: `RHFD2a` with `-m' i ≤ γ_dn * m_gap i β`. -/
theorem unbent_forged2
    {m_gap : Fin 1 → ℝ → ℝ} {m' : Fin 1 → ℝ} {L β γ_dn γ_up : ℝ}
    (hL : 0 < L) (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up)
    (hm_pos : ∀ i : Fin 1, 0 < m_gap i β)
    (hder : ∀ i : Fin 1, HasDerivAt (m_gap i) (m' i) β)
    (hdn : ∀ i : Fin 1, -m' i ≤ γ_dn * m_gap i β)
    (hup : ∀ i : Fin 1, m' i ≤ γ_up * m_gap i β) :
    ∃ dD : ℝ, HasDerivAt (renyiGapDefect m_gap (2 * L)) dD β ∧
      dD ≤ 2 * γ_dn * renyiGapDefect m_gap L β + γ_up * renyiGapDefect m_gap (2 * L) β :=
  @hasDerivAt_renyiGapDefect_and_slope_le (Fin 1) inferInstance m_gap m' L β γ_dn γ_up
    hL hγ_dn hγ_up hm_pos hder hdn hup

/-- The unbent copy of `Forged3`: `RHFD3b` at a cold box. -/
theorem unbent_forged3
    (R : ContUnitaryRep SU2Group 2) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    (hcold : swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 1 / 80) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β (2 * N) ≤ 1 / 160 ∧
    exactAxis0Defect SU2Group R β N (slice4 N) ≤ 17 / 160 :=
  @doubledFirst_leftEndpoint_full_and_halfTime_le SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β hβ N inferInstance hcold

/-- The unbent copy of `Forged4` (and of `Forged6`): `RHFD3c` with the budget `160` and the slope
bound on the sublevel `1 / 80`. -/
theorem unbent_forged4
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hcold₀ : swapDefect4D SU2Group F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ 1 / 80)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (K : ℕ → ℝ) (hK : ∀ m : ℕ, 0 < K m)
    (hbudget_wide : ∀ m : ℕ, 160 * K m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤ 1)
    (hslope_doubled : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      swapDefect4D SU2Group F_sc.wilsonPlaq b (dyadicConfBase M₀ (m + 1)) ≤ 1 / 80 →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ (m + 1)) ≤ K m) :
    ∀ m : ℕ,
      swapDefect4D SU2Group F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
  @hcold_sc_of_doubledFirst_wide_slope SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance 2
    F_sc M₀ hM₀ β_sc₀ hβ_sc₀ δβ_sc hδ_sc_lo hcold₀ hstep_nn K hK hbudget_wide hslope_doubled

/-- The unbent copy of `Forged5`: `RHFD2e` kept whole at `SU(2)`, with the two envelopes of the
Gram modes as the row asks them. -/
theorem unbent_forged5
    (R : ContUnitaryRep SU2Group 2) {β₀ β₁ c_dn c_up : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    (hcdn0 : 0 ≤ c_dn) (hcdn1 : c_dn < 1) (hcup0 : 0 ≤ c_up)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (hev : ∀ᶠ K : ℕ in atTop,
      ∃ (i₀ : SliceMode M 2 K) (σ : Equiv.Perm (SliceMode M 2 K)),
        gramModeRatio SU2Group M R β₀ K i₀ = 1 ∧
        gramModeRatio SU2Group M R β₁ K (σ i₀) = 1 ∧
        (∀ i : SliceMode M 2 K, 0 < gramModeRatio SU2Group M R β₁ K (σ i) →
          0 < gramModeRatio SU2Group M R β₀ K i ∧
            Real.log (gramModeRatio SU2Group M R β₁ K (σ i)) ≤
              (1 - c_dn) * Real.log (gramModeRatio SU2Group M R β₀ K i)) ∧
        (∀ i : SliceMode M 2 K, 0 < gramModeRatio SU2Group M R β₀ K i →
          0 < gramModeRatio SU2Group M R β₁ K (σ i) ∧
            (1 + c_up) * Real.log (gramModeRatio SU2Group M R β₀ K i) ≤
              Real.log (gramModeRatio SU2Group M R β₁ K (σ i)))) :
    exactAxis0Defect SU2Group R β₁ (2 * L) M - exactAxis0Defect SU2Group R β₀ (2 * L) M ≤
      2 * (c_dn / (1 - c_dn)) * exactAxis0Defect SU2Group R β₁ L M +
        c_up * exactAxis0Defect SU2Group R β₀ (2 * L) M :=
  @exactAxis0Defect_twoCoupling_step_le_of_gramModeRatio SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β₀ β₁ c_dn c_up hβ₀ hβ₁ hcdn0 hcdn1 hcup0 L inferInstance M inferInstance hev

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms unbent_forged5

end Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DProbe2
