import Aperanton.SignedWilsonIntervalsAndTheEnergyOfCommonPredictionsOnSeparatedWalls4D

open Aperanton.WilsonCommonPredictions4D
open Aperanton.WilsonFourShell4D hiding residual
open Aperanton.WilsonDirectCurrent4D
open Aperanton.WilsonLocalDebit4D (debitAt)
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


-- Both heads, both signs. The same field and the same t at all depths.
example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ) (x : Λ)
    (a k : ℕ) (hk : a + k ≤ R / 32) :
    let z := fun _ : Fin 1 ↦ x
    let Y := source β R c (fun _ : Fin 1 ↦ false) (fun _ ↦ false) z
    let T := joined z R
    let F := pathAt β t Y blank T a
    average β t Y blank ((failed F k).indicator (fun V ↦ largest (F V) k)) ≤
      80 * (wallEnergy β t Y blank (T (a+k)) - wallEnergy β t Y blank (T a)) := by
  intro z Y T F
  have hs : ∀ i j : Fin 1, i ≠ j → 4 * R < torusInfDist M (z i) (z j) :=
    fun i j h ↦ (h (Subsingleton.elim i j)).elim
  have h := joint_history β hr c (fun _ : Fin 1 ↦ false) (fun _ ↦ false) z hs
  have he := exceptional_maximum β t (source_cont _ _ _ _ _ _) h hk
  exact he.1.trans he.2

example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ) (x : Λ)
    (a k : ℕ) (hk : a + k ≤ R / 32) :
    let z := fun _ : Fin 1 ↦ x
    let Y := source β R c (fun _ : Fin 1 ↦ false) (fun _ ↦ true) z
    let T := joined z R
    let F := pathAt β t Y blank T a
    average β t Y blank ((failed F k).indicator (fun V ↦ largest (F V) k)) ≤
      80 * (wallEnergy β t Y blank (T (a+k)) - wallEnergy β t Y blank (T a)) := by
  intro z Y T F
  have hs : ∀ i j : Fin 1, i ≠ j → 4 * R < torusInfDist M (z i) (z j) :=
    fun i j h ↦ (h (Subsingleton.elim i j)).elim
  have h := joint_history β hr c (fun _ : Fin 1 ↦ false) (fun _ ↦ true) z hs
  have he := exceptional_maximum β t (source_cont _ _ _ _ _ _) h hk
  exact he.1.trans he.2

example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ) (x : Λ)
    (a k : ℕ) (hk : a + k ≤ R / 32) :
    let z := fun _ : Fin 1 ↦ x
    let Y := source β R c (fun _ : Fin 1 ↦ true) (fun _ ↦ false) z
    let T := joined z R
    let F := pathAt β t Y blank T a
    average β t Y blank ((failed F k).indicator (fun V ↦ largest (F V) k)) ≤
      80 * (wallEnergy β t Y blank (T (a+k)) - wallEnergy β t Y blank (T a)) := by
  intro z Y T F
  have hs : ∀ i j : Fin 1, i ≠ j → 4 * R < torusInfDist M (z i) (z j) :=
    fun i j h ↦ (h (Subsingleton.elim i j)).elim
  have h := joint_history β hr c (fun _ : Fin 1 ↦ true) (fun _ ↦ false) z hs
  have he := exceptional_maximum β t (source_cont _ _ _ _ _ _) h hk
  exact he.1.trans he.2

example (β t : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ) (x : Λ)
    (a k : ℕ) (hk : a + k ≤ R / 32) :
    let z := fun _ : Fin 1 ↦ x
    let Y := source β R c (fun _ : Fin 1 ↦ true) (fun _ ↦ true) z
    let T := joined z R
    let F := pathAt β t Y blank T a
    average β t Y blank ((failed F k).indicator (fun V ↦ largest (F V) k)) ≤
      80 * (wallEnergy β t Y blank (T (a+k)) - wallEnergy β t Y blank (T a)) := by
  intro z Y T F
  have hs : ∀ i j : Fin 1, i ≠ j → 4 * R < torusInfDist M (z i) (z j) :=
    fun i j h ↦ (h (Subsingleton.elim i j)).elim
  have h := joint_history β hr c (fun _ : Fin 1 ↦ true) (fun _ ↦ true) z hs
  have he := exceptional_maximum β t (source_cont _ _ _ _ _ _) h hk
  exact he.1.trans he.2

-- Nonempty and empty tuples use the same quantification.
example (β q : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (hm : R / 2 < M) (hq : q ∈ I₁) (ha : cutoff β q R ∈ I₁) :
    let Y := source β R c b σ x
    let T := joined x R
    let J := R/32 - 4
    WilsonFourShell4D.residual β q R Y blank T 1 J + paid β q R Y blank T 1 J ≤
      kept β q R Y blank T 1 J + 5 * countPrice R c b σ / (R:ℝ)^6 := by
  intro Y T J
  have h : History β Y blank T (4*1+J) := by
    rw [show 4*1+J = R/32 by unfold J; omega]
    exact joint_history β hr c b σ x hs
  exact (pay_five β (source_cont _ _ _ _ _ _) (by omega : 0 < R) hq ha h
    (oscillation β hm c b σ x) (budget := 5 * countPrice R c b σ / (R:ℝ)^6)
    (by have : 0 < R := by omega
        rw [mul_div_cancel₀ _ (by positivity)])).2

-- Apply the full charge after shifting the actual mixed pinned law.
example (β q : ℝ) {R : ℕ} (hr : 128 ≤ R) (c : Bool → ℝ)
    {n : ℕ} (b σ : Fin n → Bool) (x : Fin n → Λ)
    (hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M (x i) (x j))
    (j : Fin n) {u v : L → Option G}
    (hu : throughRadius (x j) (4 * R / 5) u) (hv : throughRadius (x j) (4 * R / 5) v)
    (hm : R / 2 < M) (hq : q ∈ I₁) (ha : cutoff β q R ∈ I₁) :
    let Y := mixed β (source β R c b σ x) u v
    let T := rim (x j) R
    let J := R/32 - 4
    WilsonFourShell4D.residual β q R Y u T 1 J + paid β q R Y u T 1 J ≤
      kept β q R Y u T 1 J + 5 * scalePrice β R c / (R:ℝ)^6 := by
  intro Y T J
  obtain ⟨_, he, hf, hg, _⟩ := selected_budget β q hr c b σ x hs j hu v 1 J
  unfold Y T
  rw [he, hf, hg]
  have h := held_history β hr c (b j) (σ j) (x j) hu hv
  rw [← show 4*1+J = R/32 by unfold J; omega] at h
  exact (pay_five β (mixed_cont _ (source_cont _ _ _ _ _ _) _ _) (by omega : 0 < R)
    hq ha h (one_range β hr hm c (b j) (σ j) (x j) hu hv)
    (budget := 5 * scalePrice β R c / (R:ℝ)^6)
    (by have : 0 < R := by omega
        rw [mul_div_cancel₀ _ (by positivity)])).2

-- Generic three-atom control with an arbitrarily small mean square jump.
-- The third atom crosses zero. This example makes no Wilson claim.
example {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      (1-p)*1 + (p/2)*3 + (p/2)*(-1) = 1 ∧
      (1-p)*(1-1)^2 + (p/2)*(3-1)^2 + (p/2)*(-1-1)^2 = 4*p ∧
      4*p < δ ∧ 0 < p/2 ∧
      let F := fun i : ℕ ↦ if i = 0 then (1:ℝ) else -1
      F 1 * F 0 < 0 ∧ common F 1 = 0 ∧ largest F 1 ≤ tariff F 1 := by
  let p := min 1 (δ/8)
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p, hp, min_le_left _ _, by ring, by ring, ?_, by positivity, ?_⟩
  · unfold p
    linarith only [hδ, min_le_right (1:ℝ) (δ/8)]
  norm_num [largest, tariff, common, excursion, running]

-- A simultaneous denominator and the denominator of a held origin.
example (β t : ℝ) (R : ℕ) (c : Bool → ℝ) {n : ℕ}
    (b σ : Fin n → Bool) (x : Fin n → Λ) (j : Fin n) (u v : L → Option G)
    (T : Finset L) (V : Ω) :
    let Y := source β R c b σ x
    let Z := origin β R c (b j) (σ j) (x j) u v
    0 < parent β blank (PinnedHeadTest4D.tilt Y t) ∧
    0 < parent β (fasten T blank V) (PinnedHeadTest4D.tilt Y t) ∧
    0 < parent β u (PinnedHeadTest4D.tilt Z t) ∧
    0 < parent β (fasten T u V) (PinnedHeadTest4D.tilt Z t) := by
  intro Y Z
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hz : Continuous Z := mixed_cont _ (source_cont _ _ _ _ _ _) _ _
  exact ⟨denominator_pos β t hy _, denominator_pos β t hy _,
    denominator_pos β t hz _, denominator_pos β t hz _⟩

end
