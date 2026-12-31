import Aperanton.SignedCovarianceOfTheFirstWilsonFailure4D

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


example (β t q : ℝ) {R : ℕ} (hr : 128 ≤ R) (a k : ℕ) (hk : a + k ≤ R / 32) (hk' : 0 < k)
    (ht : t ∈ Set.Icc 0 (cutoff β q R)) (hw : 0 < cutoff β q R)
    (hw' : cutoff β q R ≤ 1) (hq : q ∈ I₁) (c : Bool → ℝ)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (B : Finset L) (U : Ω) :
    let Y := source β R c b σ x
    let T := joined x R
    let D := WilsonFresh4D.sampled T a k Nat.succ
    let P := marginal β t Y (fasten (T a) blank (fill blank U)) (allD D k)
    let Q := productLaw β t Y blank D k
    0 < surplus β t (cutoff β q R) (q^4) 0 Y blank T R (R / 32) a k B Nat.succ (fill blank U) →
      (k:ℝ)/4128 - 1 ≤ ∫ s in (0:ℝ)..1, s * pathVar (contrast P Q) Q s := by
  intro Y T D P Q h
  exact interface_floor β t (source_cont _ _ _ _ _ _) blank T R _ a k hk' B _
    (both_separate β hr a k hk c b σ x sep).1 hw hw'
    ⟨pow_nonneg hq.1 4,pow_le_one₀ hq.1 hq.2⟩ le_rfl ⟨ht.1,ht.2.trans hw'⟩ U h

example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (a k : ℕ) (hk : a + k = R / 32)
    (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (j : Fin n) (u v : L → Option G) (hu : throughRadius (x j) (4 * R / 5) u)
    (hv : throughRadius (x j) (4 * R / 5) v) (V : Ω) :
    let X := mixed β (source β R c b σ x) u v
    let T := rim (x j) R
    let w := fasten (T a) u V
    let f := trial β t X u T a k Nat.succ
    let q := fun i ↦ frozenMean β t X u T a k Nat.succ i V
    let m := fun i ↦ average β t X w (fun Z ↦ outcome (fun r ↦ f r Z) k i)
    outputCost m (outcome q k) k ≤
      ∑ i ∈ Finset.range k, price β (WilsonFresh4D.sampled T a k Nat.succ i) := by
  intro X T w f q m
  exact mismatch_price β t (mixed_cont _ (source_cont _ _ _ _ _ _) u v) u T a k _
    ((both_separate β hr a k hk.le c b σ x sep).2 j u v hu hv) V

example : outcome (fun _ ↦ 1) 2 2 = 1 ∧ outcome (fun _ ↦ 0) 2 0 = 1 ∧
    bern 0 0 = 0 ∧ bern 1 1 = 0 := by
  norm_num [outcome,through,bern]

example : (through (fun _ ↦ (1:ℝ)) 2 + through (fun _ ↦ 0) 2) / 2 ≠
    through (fun _ ↦ 1/2) 2 := by
  norm_num [through,Finset.prod_range_succ]

end
