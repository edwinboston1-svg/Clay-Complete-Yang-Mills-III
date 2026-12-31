import Aperanton.ThePredictableSuppressionOfWilsonWallFailures4D

open Aperanton.WilsonSuppression4D
open Aperanton.WilsonFailureClusters4D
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


example (β t q : ℝ) {R : ℕ} (hr : 128 ≤ R) (a k D J : ℕ) (hk : 258 ≤ k)
    (he : a + k ≤ R / 32) (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (hq : q ∈ I₁) (hw : 0 < cutoff β q R) (hw' : cutoff β q R ≤ 1)
    (ht : t ∈ Set.Icc 0 (cutoff β q R)) (B : Finset L) (V : Ω) :
    let Y := source β R c b σ x
    let T := joined x R
    let z := blank
    let w := fasten (T a) z V
    0 < excessCharge β t (cutoff β q R) (q^4) 0 Y z T R (4*D+J) a k V →
      1 ≤ 266256 * average β t Y w (blockSquare β t Y z T a k B Nat.succ) := by
  intro Y T z w h
  have hc : Continuous Y := source_cont _ _ _ _ _ _
  exact (block_floor β t hc z T R (4*D+J) a k hk B
    ((both_separate β hr a k he c b σ x sep).1) hw hw'
    ⟨pow_nonneg hq.1 4,pow_le_one₀ hq.1 hq.2⟩ le_rfl ⟨ht.1,ht.2.trans hw'⟩ V h).2.2

example (β t q : ℝ) {R : ℕ} (hr : 128 ≤ R) (a k D J : ℕ) (hk : 258 ≤ k)
    (he : a + k ≤ R / 32) (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (hq : q ∈ I₁) (hw : 0 < cutoff β q R) (hw' : cutoff β q R ≤ 1)
    (ht : t ∈ Set.Icc 0 (cutoff β q R)) (j : Fin n) (u v : L → Option G)
    (hu : throughRadius (x j) (4 * R / 5) u) (hv : throughRadius (x j) (4 * R / 5) v)
    (B : Finset L) (V : Ω) :
    let Y := mixed β (source β R c b σ x) u v
    let T := rim (x j) R
    let z := u
    let w := fasten (T a) z V
    0 < excessCharge β t (cutoff β q R) (q^4) 0 Y z T R (4*D+J) a k V →
      1 ≤ 266256 * average β t Y w (blockSquare β t Y z T a k B Nat.succ) := by
  intro Y T z w h
  have hc : Continuous Y := mixed_cont β (source_cont _ _ _ _ _ _) _ _
  exact (block_floor β t hc z T R (4*D+J) a k hk B
    ((both_separate β hr a k he c b σ x sep).2 j u v hu hv) hw hw'
    ⟨pow_nonneg hq.1 4,pow_le_one₀ hq.1 hq.2⟩ le_rfl ⟨ht.1,ht.2.trans hw'⟩ V h).2.2

example (β t : ℝ) (Y : Ω → ℝ) (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (V : Ω) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k (fun _ ↦ k)
    let g := failAt f
    let d := discrepancy β t Y u T a k B (fun _ ↦ k)
    centeredPair β t Y v (g 0) (g 1) = -centeredPair β t Y v (g 0) (d 1) := by
  intro v f g d
  have cg : Continuous (g 0) := continuous_const.sub (trial_ct β t hc u T a k (fun _ ↦ k) 0)
  have hr := (anchor_records β t Y u T a k B (fun _ ↦ k) V).2
  exact (earlier_test β t hc u T a k B (fun _ ↦ k) 1 V cg (fun W U ↦
    congrArg ((1:ℝ) - ·) (hr.2 0 1 (by decide) W U))).2.2

example : excessSquare (1 / 258) = 1 / 266256 := by
  norm_num [excessSquare]

example : excessSquare (-1 / 258) = 0 := by
  norm_num [excessSquare]


example (β t : ℝ) (Y : Ω → ℝ) (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (V : Ω) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k (fun _ ↦ k)
    let H := record T a k B (fun _ ↦ k)
    ∀ W, innovation β t Y v H f 1 W = 0 := by
  intro v f H W
  apply revealed_zero β t hc u T a k B (fun _ ↦ k) 1 _ v W
  exact fun _ hl ↦ Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr (by decide),hl⟩)


example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (a k : ℕ) (hk : 258 ≤ k)
    (he : a + k ≤ R / 32) (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j)) (ht : t ∈ I₁) :
    let Y := source β R c b σ x
    let T := joined x R
    100 * wallEnergy β t Y blank (T a) ≤
      500 * meanGap β t Y blank T a k + tariffAt β t Y blank T a k + 1000*n := by
  intro Y T
  refine adjacent_block β t (source_cont _ _ _ _ _ _) blank T a k hk ht
    (fun i j hij hj ↦ (both_forecasts β t hr c b σ x sep hij (hj.trans he)).1 _
      (Finset.subset_univ _)) n ?_
  intro hn
  have : IsEmpty (Fin n) := ⟨fun i ↦ by have := i.isLt; omega⟩
  funext V
  simp [source]

example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (a k : ℕ) (hk : 258 ≤ k)
    (he : a + k ≤ R / 32) (c : Bool → ℝ) {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (sep : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (ht : t ∈ I₁) (j : Fin n) (u v : L → Option G)
    (hu : throughRadius (x j) (4 * R / 5) u) (hv : throughRadius (x j) (4 * R / 5) v) :
    let Y := mixed β (source β R c b σ x) u v
    let T := rim (x j) R
    100 * wallEnergy β t Y u (T a) ≤
      500 * meanGap β t Y u T a k + tariffAt β t Y u T a k + 1000*↑(1:ℕ) := by
  intro Y T
  exact adjacent_block β t (mixed_cont β (source_cont _ _ _ _ _ _) _ _) u T a k hk ht
    (fun i d hid hd ↦ (both_forecasts β t hr c b σ x sep hid (hd.trans he)).2 j u v hu hv _
      (Finset.subset_univ _)) 1 (by simp)

end
