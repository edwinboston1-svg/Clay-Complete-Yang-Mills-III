import Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
  SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DProbe2.lean (written 2026-12-02).

  A second positive text for `SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D`.

  1. The UNBENT copies of the four controls of the landing (`Forged1` to `Forged4`): the same
     statements and the same explicit calls, with the hypothesis as the module's row asks it.
     A control is credited only if its unbent copy is accepted.
  2. A kernel fact on `Forged1`: its statement (with `δ ≤ 0`) HOLDS, with no use of the module's
     row and of no hypothesis on the defect, because `2 * (1 - δ) ^ (N / n) ≤ 1 / 80` cannot
     hold at `δ ≤ 0`. So the hypothesis `0 < δ` of `SLTA1b` carries nothing, and the refusal of
     `Forged1` says nothing about the row.
  3. The unbent copy of the control written with this text (`Forged5`, which bends the bar of
     the hypothesis on `exactAxis0Defect`) is `unbent_forged1` below.

  Nothing here proves (UNB): every row used takes its short-time hypothesis as given.
-/

set_option autoImplicit false

namespace Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DProbe2

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.ContinuumRungBridge4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UnboundedCold
open Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

/-- The unbent copy of `Forged1` (and of `Forged5`): `SLTA1b` with `0 < δ`. -/
theorem unbent_forged1
    (R : ContUnitaryRep SU2Group 2) {β δ : ℝ} (hβ : 0 ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (N n : ℕ) [NeZero N] [NeZero n] (hnN : n ≤ N)
    (hratio : 2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) ≤ 1 / 80)
    (hsub : exactAxis0Defect SU2Group R β n (cubeSlice4D N) ≤ Real.log (2 - δ)) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 1 / 80 :=
  @swapDefect4D_cold_of_subLogTwo_shortTime SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β δ hβ hδ0 hδ1 N n inferInstance inferInstance hnN hratio hsub

/-- The unbent copy of `Forged2`: `SLTA1a` with `n ≤ N`. -/
theorem unbent_forged2
    (R : ContUnitaryRep SU2Group 2) {β δ : ℝ} (hβ : 0 ≤ β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (N n : ℕ) [NeZero N] [NeZero n] (hnN : n ≤ N)
    (hsub : exactAxis0Defect SU2Group R β n (cubeSlice4D N) ≤ Real.log (2 - δ)) :
    swapDefect4D SU2Group (charPlaq SU2Group R) β N ≤ 2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) :=
  @swapDefect4D_le_of_subLogTwo_shortTime SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β δ hβ hδ0 hδ1 N n inferInstance inferInstance hnN hsub

/-- The unbent copy of `Forged3`: `SLTA2b` with the ratio tending to `0`. -/
theorem unbent_forged3
    (R : ContUnitaryRep SU2Group 2)
    {β_seq : ℕ → ℝ} (hβ_nn : ∀ m : ℕ, 0 ≤ β_seq m) (hβ_top : Tendsto β_seq atTop atTop)
    (N_seq n_seq : ℕ → ℕ) [∀ m : ℕ, NeZero (N_seq m)] [∀ m : ℕ, NeZero (n_seq m)]
    (hrat : Tendsto (fun m : ℕ ↦ (n_seq m : ℝ) / (N_seq m : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsub_ev : ∀ᶠ m : ℕ in atTop,
      exactAxis0Defect SU2Group R (β_seq m) (n_seq m) (cubeSlice4D (N_seq m)) ≤
        Real.log (2 - δ)) :
    (∀ᶠ m : ℕ in atTop,
      swapDefect4D SU2Group (charPlaq SU2Group R) (β_seq m) (N_seq m) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group R)) :=
  @eventuallyCold_and_unboundedCold_of_sublinear_subLogTwo SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β_seq hβ_nn hβ_top N_seq n_seq inferInstance inferInstance
    hrat δ hδ0 hδ1 hsub_ev

/-- The unbent copy of `Forged4`: `SLTA3` at `SU(2)` with the ratio tending to `0`. -/
theorem unbent_forged4
    (L : IsCompactConnectedSimpleLieGroup (SUNGroup 2))
    (F_sc : FaithfulGaugeCarrier (SUNGroup 2) L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (n_seq : ℕ → ℕ) [∀ m : ℕ, NeZero (n_seq m)]
    (hrat : Tendsto (fun m : ℕ ↦ (n_seq m : ℝ) / (dyadicConfBase M₀ m : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsub_ev : ∀ᶠ m : ℕ in atTop,
      exactAxis0Defect (SUNGroup 2) F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (n_seq m)
        (cubeSlice4D (dyadicConfBase M₀ m)) ≤ Real.log (2 - δ))
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D (SUNGroup 2) F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D (SUNGroup 2) L) ∧
    Nonempty (ClayCompleteYangMills4D (SUNGroup 2) L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier (SUNGroup 2) d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D (SUNGroup 2) F_faith) :=
  @clayComplete4D_of_sublinear_subLogTwo_twoLoop (SUNGroup 2)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance
    L F_sc hplaq hcR ℓ_conf hℓ M₀ inferInstance β_sc₀ hβ_sc₀ δβ_sc hδ_sc_lo
    hδ_sc_zero n_seq inferInstance hrat δ hδ0 hδ1 hsub_ev
    hlayer2A_span hlayer3B_cf

/-- **The statement of `Forged1` holds.** At `δ ≤ 0` the hypothesis
`2 * (1 - δ) ^ (N / n) ≤ 1 / 80` is false (`1 ≤ 1 - δ`, so the power is at least 1), so the
conclusion follows for every compact group, with no row of the module and no hypothesis on the
defect. -/
theorem forged1_statement_holds
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β δ : ℝ} (hδ_bent : δ ≤ 0) (N n : ℕ)
    (hratio : 2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) ≤ 1 / 80) :
    swapDefect4D G (charPlaq G R) β N ≤ 1 / 80 := by
  exfalso
  have h1 : (1 : ℝ) ≤ 1 - δ := by linarith
  have hp : (0 : ℝ) ≤ (N : ℝ) / (n : ℝ) := by positivity
  have h2 : (1 : ℝ) ≤ (1 - δ) ^ ((N : ℝ) / (n : ℝ)) := Real.one_le_rpow h1 hp
  linarith

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms forged1_statement_holds

end Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DProbe2
