/-
  ColdStepContractReading4D.lean -- THE STEP CONTRACT OF THE DRIFT CONE, ASKED AT THE COLD BOXES ALONE.

  A text of 2026-11-25 (reading log 62.82 and 62.83); it imports `Aperanton.CrossoverContractReading4D`.

  WHAT THE KERNEL HELD.  `PerturbativeUVDriftCone4D.UVDriftConeOnBetaStar` has one field on the measure,
  `hone_step_defect`: for every `b` above `betaStarUV` and EVERY side `M > 0`,
    `swapDefect4D b (13 * M) ≤ swapDefect4D (bNext b) M + C_uv * exp (-kappaBanachUV * b)`.
  With a cold box at every coupling of the band it gives (UNB) (`CrossoverContractReading4D`, CR4).

  WHAT THE READING OF THE CONSUMER FOUND.  `CrossoverClusterBridge4D.unboundedCold_of_uvCone_and_betaStar_crossover`
  applies the chain at one side only, and at every use of the field along that chain the box on the RIGHT side has a
  defect of at most `1/700 + 16/2800 + 15/2800 = 1/80`.

  WHAT THIS MODULE PROVES.
    CS1 `UVDriftConeOnBetaStarCold`: the same contract with the field asked only where the right-hand box is cold
        (`swapDefect4D (bNext b) M ≤ 1/80`).
    CS2 `coldOfUVDriftCone`: the old contract gives the new one (the new one is the weaker hypothesis).
    CS3 `coldIter_prefix_defect_le`: the chain, with the invariant that the right end plus the losses still to
        come is at most `1/80`.
    CS4 `coldIter_hits_band`: the trajectory of the couplings lands in the band.
    CS5 `unboundedCold_of_coldUVCone_and_betaStar_crossover`, `unboundedCold_of_coldUVCone_and_band_cold`:
        from the cold contract and a cold box at every coupling of the band, (UNB).

  ITS STRENGTH.  Every statement takes the cold contract or the cold boxes of the band as a hypothesis.
-/
import Aperanton.CrossoverContractReading4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false


/-!
## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/readlog_2026-11-22/coldstep`,
file `ColdStepContractReading4D.lean`.
-/

namespace Aperanton.ColdStepContractReading4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.UnboundedColdDichotomy
open Aperanton.VerticalCurvatureConstruct Aperanton.BalabanDefectDescent4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CrossoverClusterBridge4D
open Aperanton.CrossoverContractReading4D

noncomputable section

/-- **CS1.** The contract of the drift cone with its one field on the measure asked at the cold boxes alone:
the step is required only when the box of side `M` at the coupling `bNext b` has a defect of at most `1/80`. -/
structure UVDriftConeOnBetaStarCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) where
  C_uv : ℝ
  hC_uv_nn : 0 ≤ C_uv
  hbudget_15_2800 :
    C_uv * Real.exp (-kappaBanachUV * betaStarUV G L) /
      (1 - Real.exp (-kappaBanachUV * ((1 / 2 : ℝ) * afOneLoopStep13 G L))) ≤ 15 / 2800
  bNext : ℝ → ℝ
  hbNext_floor : ∀ b : ℝ, betaStarUV G L < b → b - afOneLoopStep13 G L ≤ bNext b
  hbNext_erode : ∀ b : ℝ, betaStarUV G L < b → bNext b ≤ b - (1 / 2 : ℝ) * afOneLoopStep13 G L
  hone_step_defect_cold : ∀ b : ℝ, betaStarUV G L < b → ∀ M : ℕ, 0 < M →
    swapDefect4D G L.carrier.wilsonPlaq (bNext b) M ≤ 1 / 80 →
    swapDefect4D G L.carrier.wilsonPlaq b (13 * M) ≤
      swapDefect4D G L.carrier.wilsonPlaq (bNext b) M + C_uv * Real.exp (-kappaBanachUV * b)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

/-- **CS2.** The contract of the library gives the cold one: the cold contract is the weaker hypothesis. -/
def coldOfUVDriftCone (U : UVDriftConeOnBetaStar G L) : UVDriftConeOnBetaStarCold G L where
  C_uv := U.C_uv
  hC_uv_nn := U.hC_uv_nn
  hbudget_15_2800 := U.hbudget_15_2800
  bNext := U.bNext
  hbNext_floor := U.hbNext_floor
  hbNext_erode := U.hbNext_erode
  hone_step_defect_cold := fun b hb M hM _ ↦ U.hone_step_defect b hb M hM

/-- The trajectory of the couplings: one step of `bNext` while the coupling is above `betaStarUV`. -/
def coldIter (U : UVDriftConeOnBetaStarCold G L) (β : ℝ) : ℕ → ℝ
  | 0 => β
  | r + 1 => if betaStarUV G L < coldIter U β r then U.bNext (coldIter U β r) else coldIter U β r

theorem coldIter_zero (U : UVDriftConeOnBetaStarCold G L) (β : ℝ) : coldIter U β 0 = β := rfl

theorem coldIter_succ_of_gt (U : UVDriftConeOnBetaStarCold G L) (β : ℝ) (r : ℕ)
    (h : betaStarUV G L < coldIter U β r) :
    coldIter U β (r + 1) = U.bNext (coldIter U β r) := by
  show (if betaStarUV G L < coldIter U β r then U.bNext (coldIter U β r) else coldIter U β r) =
    U.bNext (coldIter U β r)
  exact ite_eq_left h

/-- **CS3.** The chain, asked at the cold boxes alone.  If the trajectory is above `betaStarUV` for `r₀` steps and
the defect at its end plus all the losses of the chain is at most `1/80`, then the box of side `13 ^ r₀ * M₀` at
`β` has at most that defect.  Every box on the right side of a step is then cold, because the losses still to come
are not negative. -/
theorem coldIter_prefix_defect_le (U : UVDriftConeOnBetaStarCold G L) (β : ℝ) (r₀ : ℕ)
    (hact : ∀ k < r₀, betaStarUV G L < coldIter U β k)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    (hcold : swapDefect4D G L.carrier.wilsonPlaq (coldIter U β r₀) M₀ +
        ∑ k ∈ Finset.range r₀, U.C_uv * Real.exp (-kappaBanachUV * coldIter U β k) ≤ 1 / 80) :
    swapDefect4D G L.carrier.wilsonPlaq β (13 ^ r₀ * M₀) ≤
      swapDefect4D G L.carrier.wilsonPlaq (coldIter U β r₀) M₀ +
        ∑ k ∈ Finset.range r₀, U.C_uv * Real.exp (-kappaBanachUV * coldIter U β k) := by
  induction r₀ generalizing M₀ with
  | zero => simp [coldIter_zero]
  | succ m ih =>
    have hm_act : ∀ k < m, betaStarUV G L < coldIter U β k :=
      fun k hk ↦ hact k (Nat.lt_succ_of_lt hk)
    have hlast_gt : betaStarUV G L < coldIter U β m := hact m (Nat.lt_succ_self m)
    have hpow : 13 ^ (m + 1) * M₀ = 13 ^ m * (13 * M₀) := by rw [pow_succ]; ring
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (m + 1),
        U.C_uv * Real.exp (-kappaBanachUV * coldIter U β k) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg U.hC_uv_nn (Real.exp_pos _).le
    have hnext : coldIter U β (m + 1) = U.bNext (coldIter U β m) :=
      coldIter_succ_of_gt U β m hlast_gt
    have hcold1 : swapDefect4D G L.carrier.wilsonPlaq (U.bNext (coldIter U β m)) M₀ ≤ 1 / 80 := by
      rw [← hnext]; linarith
    have h1 := U.hone_step_defect_cold (coldIter U β m) hlast_gt M₀ hM₀ hcold1
    rw [← hnext] at h1
    rw [Finset.sum_range_succ] at hcold ⊢
    have hih := @ih hm_act (13 * M₀) (Nat.mul_pos (by decide) hM₀) (by linarith)
    rw [hpow]
    linarith

/-- **CS4.** From any coupling above `betaStarUV` the trajectory reaches the band, staying above `betaStarUV`
until then. -/
theorem coldIter_hits_band (U : UVDriftConeOnBetaStarCold G L) {β : ℝ}
    (hβ : betaStarUV G L < β) :
    ∃ r₀ : ℕ, (∀ k < r₀, betaStarUV G L < coldIter U β k) ∧
      coldIter U β r₀ ∈ Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L) := by
  classical
  have haf : 0 < afOneLoopStep13 G L := (afOneLoopStep13_pos G L).1
  have hδ_pos : 0 < (1 / 2 : ℝ) * afOneLoopStep13 G L := by linarith
  have hex : ∃ r : ℕ, coldIter U β r ≤ betaStarUV G L := by
    by_contra hnone
    have hall_gt : ∀ r : ℕ, betaStarUV G L < coldIter U β r := by
      intro r; by_contra hle; exact hnone ⟨r, not_lt.mp hle⟩
    have hdec : ∀ r : ℕ, coldIter U β r ≤ β - (r : ℝ) * ((1 / 2 : ℝ) * afOneLoopStep13 G L) := by
      intro r
      induction r with
      | zero => simp [coldIter_zero]
      | succ j ih =>
        have hstep : coldIter U β (j + 1) ≤
            coldIter U β j - (1 / 2 : ℝ) * afOneLoopStep13 G L := by
          rw [coldIter_succ_of_gt U β j (hall_gt j)]
          exact U.hbNext_erode _ (hall_gt j)
        push_cast
        linarith
    obtain ⟨K, hK⟩ := exists_nat_gt ((β - betaStarUV G L) / ((1 / 2 : ℝ) * afOneLoopStep13 G L))
    have hmul := (div_lt_iff₀ hδ_pos).mp hK
    have hK_le := hdec K
    have hK_gt := hall_gt K
    linarith
  obtain ⟨r₀, hr₀_le, hmin⟩ : ∃ r₀ : ℕ, coldIter U β r₀ ≤ betaStarUV G L ∧
      ∀ k < r₀, ¬ coldIter U β k ≤ betaStarUV G L :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
  have hact : ∀ k < r₀, betaStarUV G L < coldIter U β k := fun k hk ↦ not_le.mp (hmin k hk)
  have hr₀_ne : r₀ ≠ 0 := by
    intro hz
    rw [hz, coldIter_zero] at hr₀_le
    linarith
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r₀ = m + 1 := ⟨r₀ - 1, by omega⟩
  have hm_gt : betaStarUV G L < coldIter U β m := hact m (by omega)
  have hband_lo : betaStarUV G L - afOneLoopStep13 G L ≤ coldIter U β (m + 1) := by
    rw [coldIter_succ_of_gt U β m hm_gt]
    have hfl := U.hbNext_floor (coldIter U β m) hm_gt
    linarith
  exact ⟨m + 1, hact, hband_lo, hr₀_le⟩

/-- **CS5a.** The cold contract of the drift cone and the contract of the crossover give (UNB): the weld of
`CrossoverClusterBridge4D.unboundedCold_of_uvCone_and_betaStar_crossover`, with the step asked at the cold boxes
alone. -/
theorem unboundedCold_of_coldUVCone_and_betaStar_crossover
    (U : UVDriftConeOnBetaStarCold G L) (X : NeutralAndFluxCrossoverAtBetaStar G L) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  obtain ⟨S2⟩ := stage2_unconditional_at_strong_threshold L.carrier
  have hall700 := (stage2_implies_compact_window_cold S2).2.1
  intro B
  have hβ_ge_B : B ≤ max B (betaStarUV G L + 1) := le_max_left _ _
  have hβ_gt : betaStarUV G L < max B (betaStarUV G L + 1) := by
    linarith [le_max_right B (betaStarUV G L + 1)]
  obtain ⟨r₀, hact, hband⟩ := coldIter_hits_band U hβ_gt
  have hNc_pos : 0 < 64 * S2.N_0 := Nat.mul_pos (by decide) S2.hN_0
  have hNm_pos : 0 < 13 ^ X.K₀ * (64 * S2.N_0) :=
    Nat.mul_pos (pow_pos (by decide) X.K₀) hNc_pos
  have hNf_pos : 0 < 13 ^ r₀ * (13 ^ X.K₀ * (64 * S2.N_0)) :=
    Nat.mul_pos (pow_pos (by decide) r₀) hNm_pos
  have h2 := X.hcrossover_defect _ hband (64 * S2.N_0) hNc_pos
  have hbc_in : X.bcross (coldIter U (max B (betaStarUV G L + 1)) r₀) ∈
      Set.Icc 0 (1 / (430 * (L.repDim : ℝ))) := X.hbcross_in _ hband
  have h3 : swapDefect4D G L.carrier.wilsonPlaq
      (X.bcross (coldIter U (max B (betaStarUV G L + 1)) r₀)) (64 * S2.N_0) ≤ 1 / 700 :=
    hall700 _ hbc_in
  have haf : 0 < afOneLoopStep13 G L := (afOneLoopStep13_pos G L).1
  have herode : ∀ k < r₀, coldIter U (max B (betaStarUV G L + 1)) (k + 1) ≤
      coldIter U (max B (betaStarUV G L + 1)) k - (1 / 2 : ℝ) * afOneLoopStep13 G L := by
    intro k hk
    rw [coldIter_succ_of_gt U _ k (hact k hk)]
    exact U.hbNext_erode _ (hact k hk)
  have habove : ∀ k < r₀, betaStarUV G L ≤ coldIter U (max B (betaStarUV G L + 1)) k :=
    fun k hk ↦ (hact k hk).le
  have hsum := exp_decay_sum_along_erosion_le (B := coldIter U (max B (betaStarUV G L + 1)))
    (β_UV := betaStarUV G L) r₀ (by linarith : (0 : ℝ) < (1 / 2 : ℝ) * afOneLoopStep13 G L)
    kappaBanachUV_gt_13_20.2 U.hC_uv_nn herode habove
  have h15 := U.hbudget_15_2800
  have hchain := coldIter_prefix_defect_le U (max B (betaStarUV G L + 1)) r₀ hact hNm_pos
    (by linarith [X.hε_flux_le, X.hε_neutral_le])
  exact ⟨max B (betaStarUV G L + 1), hβ_ge_B, 13 ^ r₀ * (13 ^ X.K₀ * (64 * S2.N_0)), hNf_pos,
    by linarith [X.hε_flux_le, X.hε_neutral_le]⟩

/-- **CS5b.** Wall I with its first contract asked at the cold boxes alone: the cold contract of the drift cone
and a cold box at every coupling of the band give (UNB). -/
theorem unboundedCold_of_coldUVCone_and_band_cold (U : UVDriftConeOnBetaStarCold G L)
    (h : Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L) ⊆
      coldCouplings L.carrier) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  obtain ⟨X⟩ := crossover_of_band_cold h
  exact unboundedCold_of_coldUVCone_and_betaStar_crossover U X

/-- CR4 of the library is the special case of CS5b at the contract `coldOfUVDriftCone U`. -/
theorem unboundedCold_of_uvCone_and_band_cold_via_cold (U : UVDriftConeOnBetaStar G L)
    (h : Set.Icc (betaStarUV G L - afOneLoopStep13 G L) (betaStarUV G L) ⊆
      coldCouplings L.carrier) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_coldUVCone_and_band_cold (coldOfUVDriftCone U) h

end

end Aperanton.ColdStepContractReading4D

#print axioms Aperanton.ColdStepContractReading4D.coldIter_prefix_defect_le
#print axioms Aperanton.ColdStepContractReading4D.coldIter_hits_band
#print axioms Aperanton.ColdStepContractReading4D.unboundedCold_of_coldUVCone_and_betaStar_crossover
#print axioms Aperanton.ColdStepContractReading4D.unboundedCold_of_coldUVCone_and_band_cold
#print axioms Aperanton.ColdStepContractReading4D.unboundedCold_of_uvCone_and_band_cold_via_cold
