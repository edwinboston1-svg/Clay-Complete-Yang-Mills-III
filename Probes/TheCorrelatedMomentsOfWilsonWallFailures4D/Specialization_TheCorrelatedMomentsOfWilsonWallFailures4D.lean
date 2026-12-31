import Aperanton.TheCorrelatedMomentsOfWilsonWallFailures4D

open Aperanton.WilsonSurvivalMoments4D
open Aperanton.WilsonSurvivorHazard4D
open Aperanton.WilsonFirstFailure4D
open Aperanton.WilsonFresh4D

open Aperanton.WilsonBandCharge4D
open Aperanton.WilsonReturnBand4D (Reads FreeShell haar_formula joined_free held_free)
open Aperanton.WilsonRingLoss4D (signal_zero)
open Aperanton.WilsonTiltRun4D
open Aperanton.WilsonFifthRun4D
open Aperanton.WilsonFifthTime4D (wave wave_sq wave_ct)
open Aperanton.WilsonCommonPredictions4D
open Aperanton.WilsonFourShell4D hiding residual loss
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonNextWall4D (nextAt)
open Aperanton.WilsonReturnBand4D (sub_right)
open Aperanton.WilsonPriceTransport4D (creditScale inward outward)
open Aperanton.WilsonWallCutoff4D (late_geometry)
open Aperanton.WilsonWallNeighborhood4D hiding residual
open Aperanton.WilsonFourShell4D (residual)
open Aperanton.WilsonWallDrift4D
open Aperanton.WilsonRingLoss4D (fixed_parameter signal_fixed rim rim_mem inclusion
  expectation_add expectation_scale)
open Aperanton.SignedOrderWilson4D
open Aperanton.HeldOriginWilson4D (origin shiftOn selected)
open Aperanton.WilsonInnerRecord4D (localHead edge edge_cont square_pos)
open Aperanton.WilsonLateTilt4D (start start_mem)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle torusInfDist_symm)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integrable_cont)
open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "I₁" => Set.Icc (0 : ℝ) 1
local notation "slopeC" => oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
local notation "sched" => twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup

local notation "π₀" => linkHaar4D G (cube4 M)


example (β t q : ℝ) (R D J a : ℕ) (c : Bool → ℝ) {n : ℕ}
    (b σ : Fin n → Bool) (x : Fin n → Λ) (hq : q ∈ I₁)
    (hw : 0 < cutoff β q R) (hw' : cutoff β q R ≤ 1) (ht : t ∈ Set.Icc 0 (cutoff β q R))
    (V : Ω) (I : Finset ℕ) :
    let Y := source β R c b σ x
    let T := joined x R
    let k := span R J
    let v := fasten (T a) blank V
    let X := mass (trial β t Y blank T a k Nat.succ) I
    0 < retained β t (cutoff β q R) (q^4) 0 Y blank T R (4*D+J) a k V →
      0 < average β t Y v X →
        3 * average β t Y v X ^ 2 < average β t Y v (fun W ↦ X W ^ 2) := by
  intro Y T k v X h
  exact ((ratio_charge β t (source_cont _ _ _ _ _ _) blank T R (4*D+J) a k hw hw'
    ⟨pow_nonneg hq.1 4,pow_le_one₀ hq.1 hq.2⟩ le_rfl ⟨ht.1,ht.2.trans hw'⟩
    V Nat.succ I).2.2.2.2.2 h).2

example (β t : ℝ) (R a k : ℕ) (c : Bool → ℝ) {n : ℕ}
    (b σ : Fin n → Bool) (x : Fin n → Λ) (j : Fin n) (u v : L → Option G)
    (V : Ω) (I : Finset ℕ) :
    let Y := mixed β (source β R c b σ x) u v
    let T := rim (x j) R
    let w := fasten (T a) u V
    let f := trial β t Y u T a k (fun _ ↦ k)
    average β t Y w (fun W ↦ mass f I W ^ 2) =
      ∑ i ∈ I, ∑ d ∈ I, pairing β t Y w (failAt f i) (failAt f d) := by
  intro Y T w f
  have hc : Continuous Y := mixed_cont _ (source_cont _ _ _ _ _ _) u v
  exact (moments β t hc w (trial_ct β t hc u T a k (fun _ ↦ k)) (fun _ _ ↦ accept_bounds _ _) I).2.1

example (V : Ω) : mass (fun _ _ ↦ 0) {0,1} V ^ 2 = 4 := by
  norm_num [WilsonSurvivalMoments4D.mass,WilsonSurvivalMoments4D.failAt]

example (V : Ω) : mass (fun _ _ ↦ 1) {0,1} V = 0 := by
  simp [WilsonSurvivalMoments4D.mass,WilsonSurvivalMoments4D.failAt]

end
