/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClassWithTheTwoRowsTheCarriesRead4D
import Aperanton.TowerStatementAtTheReducedSurfaceOfTheSpectralLineAndItsEndTheorem4D

/-!
# The end theorem of SU(2) at the reduced surface, on every base tower of the class

Namespace `Aperanton.EndTheoremOfSU2AtTheReducedSurface4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The tower statement at the reduced surface and its end theorem
(`FreeBaseTowerClassReducedAtScheduleLimitHyp`,
`complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement`, root 2634); the floors
of the pseudoscalar pair and of the stress pair on every base tower with the two rows
(`su2_fourKindRows_floors_of_carries_on_base`, root 2576); the floor of the pair of the
difference field from its carry (`su2_curvDiff_floor_at_carrier_of_carry`, root 2557) and the
third floor of the tower with four-kind rows (`fourKindTower_curvDiff_floor_on_ymExpect4D`,
root 2556); the laws of the class of the four-kind rows (`classLaws_withFourKindRows_atBase`,
root 2564); the bound of the annulus conditionals from the joint excess variance and the
statements of the rotation, of Ward and of the expansion (root 2571); the three carries from
steps at infinitely many levels (root 2574); the second premise of SU(2) with moment bounds
from the steps and the carries of the smeared numbers (root 2559).

## What it proves

1. `centredShiftScale_idcRawField_exponent_congr`: from the switch level of a channel on, the
   raw field of the channel, centred under any weight and scaled by its own inverse power of
   the spacing, is the same field at all exponents.
2. `fourKindTower_curvDiff_floor_at_exponents`: the third floor of root 2556 for the raw
   fields at any exponents: the floor of the reflected two-point function of the difference
   of the centred curvature channels `(0, 1, 2, 3)` and `(0, 2, 3, 1)` at the lattice;
   `kroneckerThetaSign_nonTag_curvQuad_0123`: the sign of the time reflection at the tag
   `(0, 1, 2, 3)` is `-1`; `canonicalReflWiredPUV_loopPoly_le`: the exponents
   `canonicalReflWiredPUV` of root 758 at the loop channels are at most the dimension plus one.
3. `ReducedEveryLimitConjunctsOfTheTowerAtScheduleLimitHyp`, a definition: the members on the
   channel states of every limit of the tower statement at the reduced surface, for one tower:
   for every proper word and for every non-trivial loop monomial a test function at which the
   state of its channel is not zero; the linearly independent families of every dimension;
   the charge relation of the stress channel at `1 ≤ r` and `1 ≤ s`.
4. `su2_reducedTowerStatement_of_three_carries_on_base`: for SU(2), on every base tower of the
   class with the two rows and loop exponents at most `c_p_uv * (dimension + 1)`: the three
   carries, the bound of the annulus conditionals, the rotation conjunct, the Ward conjunct,
   3 and the conjuncts of the expansion give the tower statement at the reduced surface. The
   three carries give its three floors at the lattice.
5. `su2_complete_of_cold_schedule_frequent_steps_and_reduced_statements_on_base`: THE END
   THEOREM. From a cold schedule of the defining carrier of SU(2), the second premise in its
   form with moment bounds and steps, a tower of the class with the two rows, the steps of the
   three pairs at infinitely many levels, the joint excess variance, the rotation conjunct,
   the Ward conjunct, 3 and the conjuncts of the expansion: `GroundedYangMills4D`,
   `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` of SU(2) are inhabited.

## The row

Root 2576 holds the end theorem of SU(2) on every base tower of the class with the two rows,
with the conjuncts of every limit in the forms of root 669: one order of seminorms at which
every non-trivial loop channel has a norm between `1 / 2` and `1`, and the carry of the
difference pair read as a state of a curvature channel outside the span of the scalar,
pseudoscalar and stress states. In 5 the same hypotheses on the lattice stand, the carry of
the difference pair is read as the third floor at the lattice, and of the loop channels and
the word channels of the limit the theorem asks a state that is not zero.

## The constant at the values its hypotheses force

No new constant. The bound of the loop exponents holds with `c_p_uv = 1` for the exponents
`canonicalReflWiredPUV` of root 758 (`canonicalReflWiredPUV_loopPoly_le`): their values on the
loop channels are `4`, `5` or the dimension of the channel, at least `4`.

## The controls

1 at `p' = p` is the identity. The statements of 4 and 5 are those of root 2576 with the
hypothesis on the conjuncts of every limit changed and the bound of the loop exponents added,
each change checked by the number of places it is made at (generator
`proofplan_1219/hb/red1/mk_nh.cjs`); the premises of 3 are those of the statement of every
limit of root 2571, word for word, and its members are those of the tower statement of root
2634, word for word.

## The field it works towards

The third premise of the end theorems (`hfb`) for SU(2): after this root its members on the
lattice are the three carries, the joint excess variance, the rotation conjunct and the Ward
conjunct, and its members on the limit are 3 and the conjuncts of the expansion.

## Domain of the theorems

1 and 2: a compact simple group datum with any two carriers. 3: a simply connected compact
connected simple Lie group. 4 and 5: SU(2) with its defining carrier.
-/

namespace Aperanton.EndTheoremOfSU2AtTheReducedSurface4D

noncomputable section

section Floors

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
open Aperanton.IdentityCoverContinuumSO4AndSpectralGapMasterWeld4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
open Aperanton.FourKindTowerAtABaseExponent4D
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerPseudoscalarAndStressFloors4D

open Aperanton.ThirdFloorOfTheFourKindTower4D

/-! ## Section 1. The third floor of the tower with four-kind rows at any exponents -/

/-- **THE CENTRED, SCALED RAW FIELD OF A CHANNEL DOES NOT READ THE EXPONENT.** From the switch
level of a channel on, the raw field of the channel at exponents `p`, centred under any
weight and scaled by the inverse power `p α` of the spacing, is the same field at any other
exponents `p'`: both are the channel observable of the centred tower less its mean. -/
theorem centredShiftScale_idcRawField_exponent_congr
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    (K : ℕ → ℕ) (base : CurvatureRenormTower4D) (p p' : FullChannelIdx4D → ℕ)
    (s : G → ℝ) (β : ℝ) {α : FullChannelIdx4D} {m : ℕ} (hsw : idcSwitchLevel base α ≤ m) :
    centredShiftScale s (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p α)) β
        (cube4 (twoLoopTorusSide M₁ K m))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p α m) =
      centredShiftScale s (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p' α)) β
        (cube4 (twoLoopTorusSide M₁ K m))
        (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p' α m) := by
  have ha : twoLoopSpacing ℓ_conf M₁ m ≠ 0 :=
    ((twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m).ne'
  have key : ∀ r : FullChannelIdx4D → ℕ,
      centredShiftScale s (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (r α)) β
          (cube4 (twoLoopTorusSide M₁ K m))
          (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base r α m) =
        fun x U ↦
          latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                (twoLoopBetaSchedule G L β_cross δβ j)
                (cube4 (twoLoopTorusSide M₁ K j)))
              (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
                (twoLoopBetaSchedule G L β_cross δβ) base) α m x U -
            ymExpect4D G s β (cube4 (twoLoopTorusSide M₁ K m))
              (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                  (twoLoopBetaSchedule G L β_cross δβ j)
                  (cube4 (twoLoopTorusSide M₁ K j)))
                (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
                  (twoLoopBetaSchedule G L β_cross δβ) base) α m 0) := by
    intro r
    have hraw : idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base r α m =
        fun x U ↦ twoLoopSpacing ℓ_conf M₁ m ^ (r α) *
          latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
              (twoLoopBetaSchedule G L β_cross δβ j)
              (cube4 (twoLoopTorusSide M₁ K j)))
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ) base) α m x U := by
      funext x U
      unfold idcRawField
      exact ite_eq_left hsw
    funext x U
    unfold centredShiftScale aff fieldMean
    simp only [hraw]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, one_mul, ← mul_sub,
      ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]
  exact (key p).trans (key p').symm

/-- The sign of the time reflection at the curvature tag `(0, 1, 2, 3)` is `-1`, in the sign
function of the sectors of rank zero. -/
theorem kroneckerThetaSign_nonTag_curvQuad_0123 :
    kroneckerThetaSign nonTagBijectiveEmbed (embedTag4D (.curvQuad 0 1 2 3)) = -1 := by
  change tagThetaSign4D (.curvQuad 0 1 2 3) = -1
  unfold tagThetaSign4D
  have h1 : ¬((1 : Fin 4) = 0) := by decide
  have h2 : ¬((2 : Fin 4) = 0) := by decide
  have h3 : ¬((3 : Fin 4) = 0) := by decide
  simp only [h1, h2, h3, ↓reduceIte]
  norm_num

/-- **THE CANONICAL EXPONENTS OF THE LOOP CHANNELS ARE AT MOST THE DIMENSION PLUS ONE.** The
exponent `canonicalReflWiredPUV` of root 758 at a loop channel is `4`, `5` or the dimension of
the channel, and the dimension is at least `4`: the bound of the loop exponents of the reduced
surface holds for it with the constant `1`. -/
theorem canonicalReflWiredPUV_loopPoly_le (p : ClosedLoopPoly4D) :
    canonicalReflWiredPUV (embedLoopPoly4D p) ≤
      1 * (fullChanDim4D (embedLoopPoly4D p) + 1) := by
  have h4 : 4 ≤ fullChanDim4D (embedLoopPoly4D p) := (fullChanDim4D_loop_ge_length p).2
  have key : ∀ n : ℕ, n = canonicalReflWiredPUV (Sum.inr (Sum.inr (Sum.inl p))) →
      n ≤ fullChanDim4D (embedLoopPoly4D p) + 1 := by
    intro n hn
    simp only [canonicalReflWiredPUV] at hn
    split at hn <;> omega
  rw [one_mul]
  exact key _ rfl

/-- **THE THIRD FLOOR FOR THE TOWER WITH FOUR-KIND ROWS, AT ANY EXPONENTS.** The floor of root
2556 for the raw fields at any exponents `p'`: for the tower with the four-kind rows on any
tower `T`, on a two-loop schedule: if at all large rungs, at every pair of the support of the
reflected pair of a time-positive test function, `c_w ≤ ζW_m² a_m⁻⁸` times minus the mean of
the product of the difference field at the cells of the two points, then the reflected
two-point function of the difference of the centred curvature channels `(0, 1, 2, 3)` and
`(0, 2, 3, 1)`, each scaled by its own inverse power of the spacing, has the floor
`c_w (∫ f)²` at all large rungs, for every sign function that is `-1` at the tag
`(0, 1, 2, 3)`. -/
theorem fourKindTower_curvDiff_floor_at_exponents
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf c_w : ℝ} (hℓ : 0 < ℓ_conf) (hc_w : 0 < c_w)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D) (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ : θ_sign (embedTag4D (.curvQuad 0 1 2 3)) = -1)
    (B_w : TimePositiveSchwartz4D)
    (hw_pt : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B_w.R B_w.hR B_w.t₀ B_w.ht₀ B_w.f B_w.hf_bdd B_w.hf_pos).1 x ≠ 0 →
      c_w ≤
        (ζW m) ^ 2 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 8 *
          (-ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦
              ivfsWeylCurvDiff L.carrier.rep
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 0)) U *
              ivfsWeylCurvDiff L.carrier.rep
                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 2 x 1)) U)))
    (p' : FullChannelIdx4D → ℕ) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let b_fk := withFourKindRows T a_lat ζs ζp ζT ζW
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW
    let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b_fk
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p'
    0 < c_w * ((∫ v : Spacetime4, B_w.f v).re) ^ 2 ∧
    (∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := a_lat m
      let φ₁ := centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (p' (embedTag4D (.curvQuad 0 1 2 3))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
      let φ₂ := centredShiftScale F_sc.wilsonPlaq
        (1 * a_m⁻¹ ^ (p' (embedTag4D (.curvQuad 0 2 3 1))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m)
      let φ_diff : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
        fun x U ↦ φ₁ x U - φ₂ x U
      c_w * ((∫ v : Spacetime4, B_w.f v).re) ^ 2 ≤
        θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
          (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
            ![φ_diff, φ_diff]
            (reflPairOffDiag B_w.R B_w.hR B_w.t₀ B_w.ht₀ B_w.f
              B_w.hf_bdd B_w.hf_pos).1).re) := by
  intro a_lat b_fk base_rl ψ_sc
  obtain ⟨hpos, hfl⟩ := fourKindTower_curvDiff_floor_on_ymExpect4D F_sc L F_faith hplaq hℓ
    hc_w M₁ β_cross δβ β_sc K T ζs ζp ζT ζW hW θ_sign hθ B_w hw_pt
  refine ⟨hpos, ?_⟩
  filter_upwards [hfl,
    Filter.eventually_ge_atTop (idcSwitchLevel base_rl (embedTag4D (.curvQuad 0 1 2 3))),
    Filter.eventually_ge_atTop (idcSwitchLevel base_rl (embedTag4D (.curvQuad 0 2 3 1)))]
    with m hm hs1 hs2
  intro M_m a_m φ₁ φ₂ φ_diff
  have h1 : φ₁ = centredShiftScale F_sc.wilsonPlaq
      (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3))))
      (β_sc m) (cube4 M_m)
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl canonicalReflWiredPUV
        (embedTag4D (.curvQuad 0 1 2 3)) m) :=
    centredShiftScale_idcRawField_exponent_congr L F_faith hℓ M₁ β_cross δβ K base_rl p'
      canonicalReflWiredPUV F_sc.wilsonPlaq (β_sc m) hs1
  have h2 : φ₂ = centredShiftScale F_sc.wilsonPlaq
      (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1))))
      (β_sc m) (cube4 M_m)
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl canonicalReflWiredPUV
        (embedTag4D (.curvQuad 0 2 3 1)) m) :=
    centredShiftScale_idcRawField_exponent_congr L F_faith hℓ M₁ β_cross δβ K base_rl p'
      canonicalReflWiredPUV F_sc.wilsonPlaq (β_sc m) hs2
  have hφ : φ_diff = fun x U ↦
      centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.curvQuad 0 1 2 3))))
          (β_sc m) (cube4 M_m)
          (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl canonicalReflWiredPUV
            (embedTag4D (.curvQuad 0 1 2 3)) m) x U -
        centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (canonicalReflWiredPUV (embedTag4D (.curvQuad 0 2 3 1))))
          (β_sc m) (cube4 M_m)
          (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl canonicalReflWiredPUV
            (embedTag4D (.curvQuad 0 2 3 1)) m) x U := by
    funext x U
    change φ₁ x U - φ₂ x U = _
    rw [h1, h2]
  rw [hφ]
  exact hm

end Floors

section TowerStatement

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D
open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentreFluxEater4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.OnePhysicalTorusSequence4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.TowerStatementWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
open Aperanton.TowerStatementWithGrowthAtABaseExponent4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D (withFourKindRows fourKindGrowth)
open Aperanton.FourKindTowerAtABaseExponent4D
  (withCurvExponent tunedTower_withFourKindRows_classLaws_atBase)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2
  (DiffPairCarry su2_fourKindTower_weyl_excited_of_carry)
open Aperanton.FourKindTowerPseudoscalarAndStressFloors4D
  (su2_fourKindTower_floors_of_carries)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.FourKindTowerAtABaseExponent4D
  (classLaws_withFourKindRows_atBase withCurvExponent_pseudoscalar withCurvExponent_stress)

open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.TowerStatementAtTheReducedSurface4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (su2_curvDiff_floor_at_carrier_of_carry)

/-! ## Section 2. The conjuncts of every limit at the reduced surface -/

/-- **THE CONJUNCTS OF EVERY LIMIT OF A TOWER, AT THE REDUCED SURFACE.** For a tower `b` along a
two-loop schedule, under the premises of the tower statement: for every subsequence, every
limit of the mixed correlators along it, every tensor system and the law of the time
reflection: for every proper word and for every non-trivial loop monomial a test function at
which the state of its channel is not zero; the linearly independent families of every
dimension; the charge relation of the stress channel at `1 ≤ r` and `1 ≤ s`. These are the
members on the channel states of the tower statement at the reduced surface, word for word;
the two premises it does not read, the invariance under O(4) and the reality of the limit,
carry an underscore in their names. -/
def ReducedEveryLimitConjunctsOfTheTowerAtScheduleLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (_ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (_hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ)
              (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
            (fun k : ℕ ↦ ν (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix (kroneckerThetaSign nonTagBijectiveEmbed))
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
            S_mix n αs (offDiagO4N n thetaMat4D F_s) =
              ((∏ i : Fin n,
                kroneckerThetaSign nonTagBijectiveEmbed (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
          let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
            (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
            (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
          let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
          let ch := mcGNSChannelState W_sys hpos_sys
          let Ω_f := mcGNSVacuum W_sys hpos_sys
          let ms := mcGNSState W_sys hpos_sys
          (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              ch (embedPoly4D w) f ≠ 0) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧
              ch (embedLoopPoly4D p) f₀ ≠ 0) ∧
          (∀ D : ℕ,
            ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
              (f : Fin D → SchwartzMap Spacetime4 ℂ),
              (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
              (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
              (∀ i : Fin D,
                D ≤ fullChanDim4D (embedPoly4D (w i)) ∧
                  D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
              (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
          (∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
            ∀ (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
            let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
            Tendsto (fun R_idx : ℕ ↦
              ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
              atTop
              (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ)))

/-! ## Section 3. The tower statement at the reduced surface for SU(2) -/

/-- **THE TOWER STATEMENT AT THE REDUCED SURFACE FOR SU(2), ON EVERY BASE TOWER OF THE CLASS WITH
THE TWO ROWS.** For a group datum of SU(2) with the fundamental plaquette function, along a
two-loop schedule with positive couplings, for EVERY tower `T` with the laws of the class of
root 846 at exponents `p_uv` (the polynomial bound of its multipliers, the reflection-wired
package, a nonzero limit of its trace mixing), with the exponent `4` at the curvature tags, at
the pseudoscalar tag and at the stress tag `(0, 1)`, with the pseudoscalar multiplier `a_m⁻⁴`
and the off-diagonal stress multiplier `β_m a_m⁻⁴`, and with the exponents of its loop
channels at most `c_p_uv * (dimension + 1)`: if the pair of the pseudoscalar field, the pair
of the component `(0, 1)` of the stress field and the pair of the difference field with the
factor of the fourth kind have their carries with positive factors,
`fourKindGrowth ^ k * a → 0` for every `k`, and the bound of the annulus conditionals, the
rotation conjunct, the Ward conjunct, the conjuncts of every limit at the reduced surface and
the conjuncts of the expansion hold for the tower with the four-kind rows on `T` at the
exponents `p_uv` with the curvature tags set to `q`, then the tower statement at the reduced
surface holds along the schedule. The three carries give the three floors at the lattice; the
word rows and the loop rows of `T` are free within the laws of the class. -/
theorem su2_reducedTowerStatement_of_three_carries_on_base
    (L : IsCompactConnectedSimpleLieGroup SU2Group)
    (F_sc : FaithfulGaugeCarrier SU2Group L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier SU2Group d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = charPlaq SU2Group su2FundRep)
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ ζs ζp ζT ζW : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule SU2Group L β_cross δβ m)
    (hW : ∀ m : ℕ, 0 < ζW m)
    (hpolyT : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) T)
    (hwT : IsReflWiredRenormPackage4D L.carrier F_faith.rep M₁ K (twoLoopSpacing ℓ_conf M₁) T
      p_uv nonTagBijectiveEmbed)
    (htrT : Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀))
    (hp4 : p_uv (embedTag4D (.curvQuad 0 1 2 3)) = 4)
    (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4)
    (hT0 : ∀ m : ℕ, T.Z_0mp m = (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4)
    (hT1 : ∀ m : ℕ, T.Z_2pp_off m =
      twoLoopBetaSchedule SU2Group L β_cross δβ m * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ 4)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0))
    (q : ℕ) {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h0 : PairCarry θ₀ (pseudoPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ) (fun _ ↦ True))
    (h1 : PairCarry θ₁ (stressPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : DiffPairCarry θ₂ ζW ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
    {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (hb : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K
      (fourKindRowsOn T hℓ M₁ ζs ζp ζT ζW hW) (withCurvExponent p_uv q))
    (hrot : RotationConjunctOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K
      (fourKindRowsOn T hℓ M₁ ζs ζp ζT ζW hW) (withCurvExponent p_uv q))
    (hward : WardConjunctOfTheTowerAtScheduleHyp L F_faith ℓ_conf M₁ β_cross δβ K
      (fourKindRowsOn T hℓ M₁ ζs ζp ζT ζW hW))
    (hlim : ReducedEveryLimitConjunctsOfTheTowerAtScheduleLimitHyp L F_faith ℓ_conf M₁ β_cross
      δβ K (fourKindRowsOn T hℓ M₁ ζs ζp ζT ζW hW))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K (fourKindRowsOn T hℓ M₁ ζs ζp ζT ζW hW) (withCurvExponent p_uv q)) :
    FreeBaseTowerClassReducedAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K := by
  intro C₀ hC₀ c_AF hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨γ_lf, M_mgf, r_UV, L_weib, c_weib, h6, h7, h8, h9, h13⟩ := hb
  have h43 := hlim hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h44, h45, h46⟩ := hexp hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨B0, B1, c0, c1, hfl⟩ := su2_fourKindRows_floors_of_carries_on_base L F_sc F_faith
    hplaq hchi hℓ M₁ β_cross δβ ζs ζp ζT ζW K T hβ_pos hW hT0 hT1 (withCurvExponent p_uv q)
    ((withCurvExponent_pseudoscalar p_uv q).trans hp0)
    ((withCurvExponent_stress p_uv q 0 1).trans hp1) hθ₀ hθ₁ h0 h1
  obtain ⟨hq0, hq1, hf0, hf1⟩ := hfl
  obtain ⟨Bw, cw, hcw, hfw⟩ := su2_curvDiff_floor_at_carrier_of_carry L F_sc hplaq hchi hℓ M₁
    K (twoLoopBetaSchedule SU2Group L β_cross δβ) ζW hW hθ₂ h2
  obtain ⟨hqw, hflw⟩ := fourKindTower_curvDiff_floor_at_exponents F_sc L F_faith hplaq hℓ hcw
    M₁ β_cross δβ (twoLoopBetaSchedule SU2Group L β_cross δβ) K T ζs ζp ζT ζW hW
    (kroneckerThetaSign nonTagBijectiveEmbed) kroneckerThetaSign_nonTag_curvQuad_0123 Bw hfw
    (withCurvExponent p_uv q)
  obtain ⟨hpoly, hwired, hZtr, hone⟩ := classLaws_withFourKindRows_atBase hpolyT hwT htrT hp4
    ζs ζp ζT ζW (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW hrate q
  refine ⟨fourKindRowsOn T hℓ M₁ ζs ζp ζT ζW hW,
    z_tr₀, withCurvExponent p_uv q, fourKindGrowth ζs ζp ζT ζW, 4,
    γ_lf, M_mgf, r_UV, L_weib, c_weib,
    B0.R, B0.t₀, c0 * ((∫ v : Spacetime4, B0.f v).re) ^ 2, B0.f,
    B1.R, B1.t₀, c1 * ((∫ v : Spacetime4, B1.f v).re) ^ 2, B1.f,
    Bw.R, Bw.t₀, cw * ((∫ v : Spacetime4, Bw.f v).re) ^ 2, Bw.f,
    c_p_uv, r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_ne, hZtr, hpoly, hone, hrate, hwired, h6, h7, h8, h9, h13, hrot, hward,
    ?_, ?_, ?_, hpl, h43, h44, h45, ?_⟩
  · exact ⟨B0.hR, B0.ht₀, hq0, B0.hf_bdd, B0.hf_pos, hf0⟩
  · exact ⟨B1.hR, B1.ht₀, hq1, B1.hf_bdd, B1.hf_pos, hf1⟩
  · exact ⟨Bw.hR, Bw.ht₀, hqw, Bw.hf_bdd, Bw.hf_pos, hflw⟩
  · intro a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
    obtain ⟨ε_ope, hε0, hev⟩ :=
      h46 a' b' K_ord n γs x₀ z δ_spec ρ R_pkt h1 h2 h3 h4 h5 h6' h7'
    refine ⟨ε_ope, hε0, hev.mono fun m_idx hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7 ↦ ?_⟩
    have hcid : ((if a' = .scalar0pp ∧ b' = .scalar0pp then
          fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
        else offScalarIdentityC a' b') z) =
        (if a' = .scalar0pp ∧ b' = .scalar0pp then
          (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
        else offScalarIdentityC a' b' z) := by
      by_cases hsc : a' = .scalar0pp ∧ b' = .scalar0pp <;> simp [hsc]
    rw [hcid]
    exact hm x hx1 hx2 hx3 hx4 hx5 hx6 hx7

end TowerStatement

section EndTheorem

set_option autoImplicit false
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
open Filter Topology Function MeasureTheory ProbabilityTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementWithGrowingCurvature4D
  (FreeBaseTowerClassWithGrowthAtScheduleLimitHyp)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowth4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess_grow)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_base)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FourKindTowerAtABaseExponent4D (withCurvExponent)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulOneLoopSlope)
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.UVOctaveScales4D (killingCouplingRatio)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (JointExcessVarianceHyp)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (IsReflWiredRenormPackage4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

open Aperanton.TowerStatementAtTheReducedSurface4D
  (complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)

/-! ## Section 4. The end theorem of SU(2) at the reduced surface -/

/-- **THE END THEOREM OF SU(2) AT THE REDUCED SURFACE, ON EVERY BASE TOWER OF THE CLASS WITH THE
TWO ROWS.** IF a cold schedule of the defining carrier of SU(2); the bundle with the moment
bounds of the annulus mean, the midpoint clause, the steps of the two-point function and the
steps of the smeared numbers of the four-point member, along its schedule of two loops on the
tori of a `K` with `m ≤ K m`; a tower `T` with the laws of the class of root 846 at exponents
`p_uv` (the polynomial bound of its multipliers, the reflection-wired package, a nonzero limit
of its trace mixing), with the exponent `4` at the curvature tags, at the pseudoscalar tag and
at the stress tag `(0, 1)`, with the pseudoscalar multiplier `a_m⁻⁴`, the off-diagonal stress
multiplier `β_m a_m⁻⁴` and the exponents of its loop channels at most
`c_p_uv * (dimension + 1)`; the steps `PairRungStepsFrequently` of the pseudoscalar pair, of
the stress pair and of the pair of the difference field with the factor of the fourth kind;
`fourKindGrowth ^ k * a → 0` for every `k`; the joint excess variance of root 2314 for the raw
fields of the tower with the four-kind rows on `T` at the exponents `p_uv` with the curvature
tags set to `q`; and the rotation conjunct, the Ward conjunct, the conjuncts of every limit at
the reduced surface and the conjuncts of the expansion of that tower, THEN
`GroundedYangMills4D`, `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` of
SU(2) are inhabited. Of the word channels and the loop channels of the limit the theorem asks
a state that is not zero and the linearly independent families; their norms are free. -/
theorem su2_complete_of_cold_schedule_frequent_steps_and_reduced_statements_on_base
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (T : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) (ζs ζp ζT ζW : ℕ → ℝ)
    (hW : ∀ m : ℕ, 0 < ζW m)
    (hpolyT : HasPolyBoundedRenormMultipliers4D
      (su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1)
      su2IsCompactConnectedSimpleLieGroup.repDim su2IsCompactConnectedSimpleLieGroup.repDim
      (twoLoopSpacing ℓ_conf M) T)
    (hwT : IsReflWiredRenormPackage4D su2IsCompactConnectedSimpleLieGroup.carrier
      (FaithfulGaugeCarrier.rep F₂) M K (twoLoopSpacing ℓ_conf M) T p_uv nonTagBijectiveEmbed)
    (htrT : Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀))
    (hp4 : p_uv (embedTag4D (.curvQuad 0 1 2 3)) = 4)
    (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4)
    (hT0 : ∀ m : ℕ, T.Z_0mp m = (twoLoopSpacing ℓ_conf M m)⁻¹ ^ 4)
    (hT1 : ∀ m : ℕ, T.Z_2pp_off m =
      twoLoopBetaSchedule SU2Group L₂ b e m * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ 4)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M m)
      atTop (𝓝 0))
    (q : ℕ)
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    {c_weib : FullChannelIdx4D → ℝ} (hcw : ∀ α, 0 < c_weib α)
    {r_UV γ_lf C_v D : ℝ} (hr : 0 < r_UV) (hγ : 0 < γ_lf) (hCv : 0 ≤ C_v) (hD : 0 ≤ D)
    (hjoint : JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) (withCurvExponent p_uv q) c_weib
      (idcRawField L₂ F₂ ℓ_conf M b e K
        (freeBaseRenorm4D L₂ F₂ M b e K (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
        (withCurvExponent p_uv q)) r_UV γ_lf C_v D)
    (hrot : RotationConjunctOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent p_uv q))
    (hward : WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
    (hlim : ReducedEveryLimitConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent p_uv q)) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨c0, c1, c2⟩ := su2_threeTowerCarries_of_frequentRungSteps L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K
    (twoLoopBetaSchedule SU2Group L₂ b e) ζW h0 h1 h2
  have hcs' := hcs
  obtain ⟨hb', hlo, hzero, _⟩ := hcs'
  exact complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement L₂
    su2_carrier_faithful hℓ hcs K hK
    (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop L₂ F₂
      (su2_carrier_wilsonPlaq su2_carrier_faithful) (su2_carrier_cR su2_carrier_faithful)
      simpleLieDim_su2 hℓ K hb' hlo hzero
      (smearedAxisCarryBundle_of_smearedAxisStepsBundle F₂ hℓ M K
        (faithfulTwoLoopBetaSchedule F₂ b e) h2A))
    F₂
    (su2_reducedTowerStatement_of_three_carries_on_base L₂ F₂ F₂ rfl
      (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ hz_ne M b e ζs ζp ζT ζW K T p_uv
      (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hW hpolyT hwT htrT hp4 hp0 hp1 hT0 hT1
      hrate q (by norm_num) (by norm_num) (by norm_num) c0 c1 c2 hpl
      (annulusBound_of_jointExcessVariance L₂ F₂ F₂ hℓ M b e hKtop _ _ hcw hr hγ hCv hD
        hjoint)
      hrot hward hlim hexp)

end EndTheorem

end

end Aperanton.EndTheoremOfSU2AtTheReducedSurface4D
