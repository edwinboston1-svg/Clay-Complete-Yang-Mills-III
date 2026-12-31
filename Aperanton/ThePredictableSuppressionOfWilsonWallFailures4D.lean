import Aperanton.TheSignedCorrelationsOfClippedWilsonFailures4D

/-!
# The predictable part of Wilson failure suppression

Disintegrate at the actual pinned anchor. The frozen numerical anchor
has its own global-loss mean. The signed discrepancy survives projection,
whereas the innovation paired with any anchor weight vanishes. The
covariances at two occurrences use the later predictable discrepancy.
An alternative comparison uses every adjacent pair with a fresh anchor.
Its integrated signed gap still needs a uniform upper estimate.
-/

namespace Aperanton.WilsonSuppression4D
open Aperanton.WilsonFailureClusters4D

open Aperanton.WilsonSurvivalMoments4D
open Aperanton.WilsonSurvivorHazard4D
open Aperanton.WilsonFirstFailure4D
open Aperanton.WilsonFresh4D
open Aperanton.WilsonRingLoss4D (move_through)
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

def discrepancy (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (i : ℕ) (W : Ω) :=
  let H := record T a k B ρ i
  let g := failAt (trial β t Y u T a k ρ) i
  (1 - frozenMean β t Y u T a k ρ i W) - redraw β t Y H u g W

theorem frozen_ct (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ) (i : ℕ) :
    regular (fun t ↦ frozenMean β t Y u T a k ρ i) := by
  let D := WilsonFresh4D.sampled T a k ρ i
  exact fixed_parameter β hc (t := fun s : I₁ × Ω ↦ (s.1:ℝ))
    (continuous_subtype_val.comp continuous_fst) u
    (f := fun z U ↦ accept (wallSignal β z.1 Y u (T a) z.2)
      (wallSignal β z.1 Y u D U))
    (accept_ct (signal_ct β hc u _ (continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst)) (continuous_snd.comp continuous_fst))
      (signal_ct β hc u _ (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)) continuous_snd))

theorem gap_ct (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (i : ℕ) :
    regular (fun t ↦ discrepancy β t Y u T a k B ρ i) := by
  have cg : regular (fun t ↦ failAt (trial β t Y u T a k ρ) i) :=
    continuous_const.sub (accept_ct
      (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd)
      (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd))
  have ch := regular_read β hc u (record T a k B ρ i) cg
  have cr := frozen_ct β hc u T a k ρ i
  unfold regular at *
  exact (continuous_const.sub cr).sub ch

theorem excess_regular (β w p l : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) :
    regular (fun t ↦ excessCharge β t w p l Y u T R e a k) := by
  have h := regular_read β hc u (T a) (low_regular β w p l hc u T R e a k)
  have h' := regular_read β hc u (T a) (debit_ct β hc u T a k)
  unfold regular at *
  exact continuous_const.max ((continuous_const.max (h.sub (continuous_const.mul h'))).sub
    ((continuous_const.mul ((envelope_ct β hc u T a k).comp continuous_fst)).div_const _))

theorem excess_fixed (β t w p l : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) :
    known u (T a) (excessCharge β t w p l Y u T R e a k) := by
  intro V W
  let Z := low β t w p l Y u T R e a k
  let D := debit β t Y u T a k
  let F := fun z d ↦ max (0:ℝ) (max 0 (z - (4/5)*p*d) - p * envelope β t Y u T a k / 32)
  exact congrArg₂ F (fixed_read β t Y u (T a) Z V W) (fixed_read β t Y u (T a) D V W)

theorem anchor_records (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (V : Ω) :
    let v := fasten (T a) u V
    let H := record T a k B ρ
    (∀ i W, fasten (H i) v W = fasten (H i) u W) ∧
      reveals v H (trial β t Y u T a k ρ) := by
  intro v H
  have he (i W) : fasten (H i) v W = fasten (H i) u W := by
    have ha : T a ⊆ H i := fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)
    funext l
    by_cases hl : l ∈ H i
    · simp [fasten,hl]
    have hn : l ∉ T a := fun h ↦ hl (ha h)
    simp [fasten,v,hl,hn]
  have ht := actual_records β t Y u T a k B ρ
  refine ⟨he,ht.1,?_⟩
  intro i j hij W U
  rw [he]
  exact ht.2 i j hij W U

/-- Freeze the numerical anchor, then use the two different normalized
laws on that same function. The ordinary mean retains the original pins. -/
theorem two_means (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ) (i : ℕ) (V : Ω) :
    let x := wallSignal β t Y u (T a) V
    let v := fasten (T a) u V
    let y := wallSignal β t Y u (WilsonFresh4D.sampled T a k ρ i)
    let g := fun W ↦ 1 - accept x (y W)
    let f := trial β t Y u T a k ρ
    let F := PinnedHeadTest4D.tilt Y t
    0 < parent β u F ∧ 0 < parent β v F ∧
    1 - frozenMean β t Y u T a k ρ i V =
      parent β u (fun W ↦ F W * g W) / parent β u F ∧
    average β t Y v (failAt f i) =
      parent β v (fun W ↦ F W * g W) / parent β v F := by
  intro x v y g f F
  have cg : Continuous (fun W ↦ accept x (y W)) :=
    accept_ct continuous_const (wallSignal_cont β t hc u _)
  refine ⟨denominator_pos β t hc u,denominator_pos β t hc v,?_,?_⟩
  · change _ = average β t Y u (fun W ↦ 1 - accept x (y W))
    rw [avg_sub β t hc u (f := fun _ ↦ 1) continuous_const cg,
      mean_on_fiber β t hc u (fun _ ↦ 1) 1 (fun _ ↦ rfl)]
    rfl
  change _ = average β t Y v g
  have he : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
  apply he.test β t
  intro W
  change 1 - accept (wallSignal β t Y u (T a) (fill v W)) (y (fill v W)) =
    1 - accept x (y (fill v W))
  rw [show wallSignal β t Y u (T a) (fill v W) = x from
    signal_fixed β t Y u (Finset.Subset.refl (T a)) u V W]

/-- A general weight can read future links. Only its projection onto
the anchor record contributes. The random-anchor marginal correction
has no reason to vanish. -/
theorem weighted_suppression (β t : ℝ) {Y W : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ) (i : ℕ) (cw : Continuous W) :
    let r := fun V ↦ 1 - frozenMean β t Y u T a k ρ i V
    let g := failAt (trial β t Y u T a k ρ) i
    let m := redraw β t Y (T a) u g
    let P := redraw β t Y (T a) u W
    average β t Y u m = average β t Y u g ∧
    average β t Y u (fun V ↦ W V * (r V - m V)) =
      centeredPair β t Y u W r - centeredPair β t Y u P g +
        average β t Y u W * (average β t Y u r - average β t Y u g) := by
  intro r g m P
  have cr : Continuous r := continuous_const.sub
    (fixed_parameter β hc (t := fun _ : Ω ↦ t) continuous_const u
      (f := fun V U ↦ accept (wallSignal β t Y u (T a) V)
        (wallSignal β t Y u (WilsonFresh4D.sampled T a k ρ i) U))
      (accept_ct ((wallSignal_cont β t hc u _).comp continuous_fst)
        ((wallSignal_cont β t hc u _).comp continuous_snd)))
  have cg : Continuous g := continuous_const.sub (trial_ct β t hc u T a k ρ i)
  have cm : Continuous m := redraw_cont β t hc cg _ _
  have he : pairing β t Y u W m = pairing β t Y u P g :=
    (paired_redraw β t hc u (T a) cw cg).trans
      (pull β t hc u (T a) (redraw_cont β t hc cw _ _) cg (fixed_read β t Y u (T a) W))
  refine ⟨move_through β t hc cg u (T a),?_⟩
  change pairing β t Y u W (fun V ↦ r V - m V) = _
  rw [sub_right β t hc u cr cm cw,he]
  unfold centeredPair
  rw [show average β t Y u P = average β t Y u W from move_through β t hc cw u (T a)]
  ring

/-- Test the later predictable discrepancy with any earlier observable.
This includes the actual prefix product and each preceding failure. -/
theorem earlier_test (β t : ℝ) {Y W : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (i : ℕ) (V : Ω)
    (cw : Continuous W) (hw : known (fasten (T a) u V) (record T a k B ρ i) W) :
    let v := fasten (T a) u V
    let g := failAt (trial β t Y u T a k ρ) i
    let d := discrepancy β t Y u T a k B ρ i
    let r := 1 - frozenMean β t Y u T a k ρ i V
    let m := average β t Y v g
    average β t Y v d = r - m ∧
    pairing β t Y v W d = average β t Y v W * (r-m) - centeredPair β t Y v W g ∧
    centeredPair β t Y v W g = -centeredPair β t Y v W d := by
  intro v g d r m
  let H := record T a k B ρ i
  let P := redraw β t Y H v g
  have cg : Continuous g := continuous_const.sub (trial_ct β t hc u T a k ρ i)
  have cp : Continuous P := redraw_cont β t hc cg _ _
  have he : shiftOn v Y Y 0 := fun _ ↦ (add_zero _).symm
  have eq (U) : d (fill v U) = r - P (fill v U) := by
    have hs := (anchor_records β t Y u T a k B ρ V).1 i (fill v U)
    have hx : frozenMean β t Y u T a k ρ i (fill v U) = frozenMean β t Y u T a k ρ i V := by
      simp only [frozenMean,v,signal_fixed β t Y u (Finset.Subset.refl (T a)) u V U]
    have hp : P (fill v U) = redraw β t Y H u g (fill v U) :=
      congrArg (fun w ↦ average β t Y w g) hs
    unfold d discrepancy
    dsimp only
    rw [hx,hp]
  have hm : average β t Y v d = r - m := by
    have hh : average β t Y v d = average β t Y v (fun U ↦ r - P U) := he.test β t eq
    rw [hh,avg_sub β t hc v (f := fun _ ↦ r) continuous_const cp,
      mean_on_fiber β t hc v (fun _ ↦ r) r (fun _ ↦ rfl)]
    exact congrArg (r - ·) (move_through β t hc cg v H)
  have hh : pairing β t Y v W d = average β t Y v W * r - pairing β t Y v W g := by
    have ht : pairing β t Y v W d = pairing β t Y v W (fun U ↦ r - P U) :=
      he.test β t fun U ↦ congrArg (W (fill v U) * ·) (eq U)
    have hp : pairing β t Y v W P = pairing β t Y v W g := pull β t hc v H cw cg hw
    rw [ht,sub_right β t hc v (f := fun _ ↦ r) continuous_const cp cw,hp]
    rw [WilsonWallNeighborhood4D.flip β t Y v W (fun _ ↦ r),mul_comm _ r]
    exact congrArg (· - pairing β t Y v W g) (expectation_scale β t hc v cw r)
  refine ⟨hm,?_,?_⟩
  · unfold centeredPair m
    rw [hh]
    ring
  unfold centeredPair
  rw [hm,hh]
  unfold m
  ring

theorem prior_covariances (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (V : Ω) (J : Finset ℕ) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let g := failAt f
    let d := discrepancy β t Y u T a k B ρ
    let m := fun i ↦ average β t Y v (g i)
    let C := fun i j ↦ pairing β t Y v (g i) (g j)
    offDiag J m C =
      ∑ i ∈ J, ∑ j ∈ J.erase i,
        -centeredPair β t Y v (g (min i j)) (d (max i j)) := by
  intro v f g d m C
  have hr := (anchor_records β t Y u T a k B ρ V).2
  have h (i j) (hij : i < j) :
      C i j - m i * m j = -centeredPair β t Y v (g i) (d j) := by
    have cg : Continuous (g i) := continuous_const.sub (trial_ct β t hc u T a k ρ i)
    have hg : known v (record T a k B ρ j) (g i) := fun W Z ↦
      congrArg ((1:ℝ) - ·) (hr.2 i j hij W Z)
    exact (earlier_test β t hc u T a k B ρ j V cg hg).2.2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with he|he
  · rw [min_eq_right he.le,max_eq_left he.le,show C i j = C j i from
      WilsonWallNeighborhood4D.flip β t Y v _ _,mul_comm (m i)]
    exact h j i he
  rw [min_eq_left he.le,max_eq_right he.le]
  exact h i j he

theorem prefix_drift (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (i : ℕ) (V : Ω) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let A := prefixWeight f i
    let g := failAt f i
    let d := discrepancy β t Y u T a k B ρ i
    let r := 1 - frozenMean β t Y u T a k ρ i V
    let m := average β t Y v g
    let S := alive β t Y v f
    pairing β t Y v A d = S i * (r-m) - centeredPair β t Y v A g ∧
    pairing β t Y v A d = S i * r - (S i - S (i+1)) ∧
    pairing β t Y v A d = S i * (r - hazard β t Y v f i) := by
  intro v f A g d r m S
  have cf := trial_ct β t hc u T a k ρ
  have ca : Continuous A := prefix_ct cf i
  have hr := (anchor_records β t Y u T a k B ρ V).2
  have h := (earlier_test β t hc u T a k B ρ i V ca (prefix_known hr le_rfl)).2.1
  have he : pairing β t Y v A g = S i - S (i+1) := by
    have hb : prefixWeight f (i+1) = fun W ↦ A W * f i W :=
      funext fun _ ↦ Finset.prod_range_succ _ _
    unfold S alive
    rw [hb,← avg_sub β t hc v ca (g := fun W ↦ A W * f i W) (ca.mul (cf i))]
    refine congrArg (average β t Y v) (funext fun W ↦ ?_)
    change A W * (1 - f i W) = A W - A W * f i W
    ring
  have h₁ : pairing β t Y v A d = S i * r - (S i - S (i+1)) := by
    change pairing β t Y v A d = S i * (r-m) -
      (pairing β t Y v A g - S i * m) at h
    rw [h,he]
    ring
  have hh : S (i+1) = S i * (1 - hazard β t Y v f i) :=
    (exact_hazard β t hc v cf (fun _ _ ↦ accept_bounds _ _) i).2.2.1
  exact ⟨h,h₁,by rw [h₁,hh]; ring⟩

theorem anchor_orthogonal (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ)
    (w p l : ℝ) (ht : t ∈ I₁) :
    let f := trial β t Y u T a k ρ
    let H := record T a k B ρ
    let W := excessCharge β t w p l Y u T R e a k
    ∀ i, pairing β t Y u W (innovation β t Y u H f i) = 0 := by
  intro f H W i
  have hw : Continuous W := regular_section (excess_regular β w p l hc u T R e a k) ht
  have ha : T a ⊆ H i := fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)
  apply orthogonal β t hc (actual_records β t Y u T a k B ρ) (trial_ct β t hc u T a k ρ) i hw
  intro V U
  have he : fasten (T a) u (fill (fasten (H i) u V) U) = fasten (T a) u V := by
    funext l
    by_cases h : l ∈ T a
    · simp [fill,fasten,h,ha h]
    simp [fasten,h]
  unfold H at he
  simp only [W,excessCharge,retained,he]

/-- One energy for a whole block. There is no low or excess charge
in this definition. The square only sees positive discrepancies above
the stated threshold. -/
def excessSquare (z : ℝ) := (max 0 (z - 1 / 516)) ^ 2

def squareAt (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (i : ℕ) (W : Ω) :=
  excessSquare (prefixWeight (trial β t Y u T a k ρ) i W *
    discrepancy β t Y u T a k B ρ i W)

def blockSquare (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (W : Ω) :=
  (∑ i ∈ Finset.range k, squareAt β t Y u T a k B ρ i W) / (k : ℝ)

theorem square_bounds (z : ℝ) : 1032 * z - 3 ≤ 266256 * excessSquare z := by
  unfold excessSquare
  linarith only [le_max_right (0:ℝ) (z - 1/516),sq_nonneg (516 * max 0 (z-1/516) - 1)]

theorem square_regular (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (i : ℕ) :
    regular (fun t ↦ squareAt β t Y u T a k B ρ i) := by
  have cf (j) : regular (fun t ↦ trial β t Y u T a k ρ j) :=
    accept_ct (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd)
      (signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd)
  have cd := gap_ct β hc u T a k B ρ i
  unfold regular at *
  exact (continuous_const.max (((continuous_finsetProd (Finset.range i)
    fun j _ ↦ cf j).mul cd).sub continuous_const)).pow 2

theorem block_regular (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) :
    regular (fun t ↦ blockSquare β t Y u T a k B ρ) :=
  (continuous_finsetSum (Finset.range k)
    fun i _ ↦ square_regular β hc u T a k B ρ i).div_const _

theorem block_unit (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (V : Ω) :
    blockSquare β t Y u T a k B ρ V ∈ I₁ := by
  let f := trial β t Y u T a k ρ
  have hf (i W) : f i W ∈ I₁ := accept_bounds _ _
  have h (i) : squareAt β t Y u T a k B ρ i V ≤ 1 := by
    let H := record T a k B ρ i
    let g := failAt f i
    have hg : Continuous g := continuous_const.sub (trial_ct β t hc u T a k ρ i)
    have hh : 0 ≤ redraw β t Y H u g V := (bounded_mean β t hc (fasten H u V) hg
      (fun W ↦ ⟨sub_nonneg.mpr (hf i W).2,sub_le_self _ (hf i W).1⟩)).1
    have hr : 0 ≤ frozenMean β t Y u T a k ρ i V := by
      let x := wallSignal β t Y u (T a) V
      let D := WilsonFresh4D.sampled T a k ρ i
      have cg : Continuous (fun W ↦ accept x (wallSignal β t Y u D W)) :=
        accept_ct continuous_const (wallSignal_cont β t hc u _)
      exact (bounded_mean β t hc u cg (fun _ ↦ accept_bounds _ _)).1
    have hd : discrepancy β t Y u T a k B ρ i V ≤ 1 :=
      (sub_le_self _ hh).trans (sub_le_self _ hr)
    have ha := prefix_bounds hf i V
    exact pow_le_one₀ (le_max_left _ _) (max_le zero_le_one
      ((sub_le_self _ (by norm_num : (0:ℝ) ≤ 1/516)).trans
        ((mul_le_of_le_one_right ha.1 hd).trans ha.2)))
  unfold blockSquare
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  exact (Finset.sum_le_sum (s := Finset.range k) fun i _ ↦ h i).trans_eq (by simp)

theorem price_step (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (i : ℕ) (V : Ω)
    (ht : t ∈ I₁) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let d := discrepancy β t Y u T a k B ρ
    let P := squareAt β t Y u T a k B ρ
    1032 * pairing β t Y v (prefixWeight f i) (d i) - 3 ≤
      266256 * average β t Y v (P i) := by
  intro v f d P
  have cp : Continuous (P i) := regular_section (square_regular β hc u T a k B ρ i) ht
  have ca : Continuous (prefixWeight f i) := prefix_ct (trial_ct β t hc u T a k ρ) i
  have cd : Continuous (d i) := regular_section (gap_ct β hc u T a k B ρ i) ht
  let g := fun W ↦ prefixWeight f i W * d i W
  have cg : Continuous g := ca.mul cd
  have h := ordered_mean β t hc v (f := fun W ↦ 1032 * g W - 3)
    (g := fun W ↦ 266256 * P i W) ((continuous_const.mul cg).sub continuous_const)
    (continuous_const.mul cp) (fun W ↦ square_bounds (g W))
  erw [avg_sub β t hc v (continuous_const.mul cg) continuous_const,
    expectation_scale β t hc v cg,mean_on_fiber β t hc v (fun _ ↦ 3) 3 (fun _ ↦ rfl),
    expectation_scale β t hc v cp] at h
  exact h

set_option maxHeartbeats 1400000 in
-- Sum the predictable discrepancy, keeping the actual prefix in every summand.
/-- The innovation is orthogonal to the anchor weight. On each positive
anchor its entire bracket is below one third. The predictable term has
linear size even after the prefix weights. -/
theorem block_floor (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (hk : 258 ≤ k) (B : Finset L)
    (hd : separate Y u (T a) (WilsonFresh4D.sampled T a k Nat.succ) k)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ I₁)
    (V : Ω) (h : 0 < excessCharge β t w p l Y u T R e a k V) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k Nat.succ
    let d := discrepancy β t Y u T a k B Nat.succ
    let H := record T a k B Nat.succ
    let U := innovation β t Y v H f
    let P := blockSquare β t Y u T a k B Nat.succ
    (∑ i ∈ Finset.range k, pairing β t Y v (U i) (U i)) < 1 / 3 ∧
    (k:ℝ) / 258 ≤ ∑ i ∈ Finset.range k, pairing β t Y v (prefixWeight f i) (d i) ∧
    1 ≤ 266256 * average β t Y v P := by
  intro v f d H U P
  let S := alive β t Y v f
  let r := fun i ↦ 1 - frozenMean β t Y u T a k Nat.succ i V
  have hr (i) (hi : i < k) : 1/129 < r i :=
    ((signed_pairs β t hc u T R e a k hk hd hw hw' hp hl ht V h).1 i hi).1
  have hn := (wall_nonneg β t hc u _).trans
    (energy_envelope β t hc u T a (Nat.zero_le k))
  have hh : 0 < retained β t w p l Y u T R e a k V :=
    (div_nonneg (mul_nonneg hp.1 hn) (by norm_num : (0:ℝ) ≤ 32)).trans_lt
      (sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _)))
  have hs : ∀ i ≤ k, 2/3 < S i :=
    (hazard_ceiling β t hc u T R e a k hw hw' hp hl ht V hh Nat.succ k).1
  have cf := trial_ct β t hc u T a k Nat.succ
  have hb := run_energy β t hc (anchor_records β t Y u T a k B Nat.succ V).2
    cf (fun _ _ ↦ accept_bounds _ _) k
  have hz : S 0 = 1 := mean_on_fiber β t hc v _ _ fun _ ↦ by simp [prefixWeight]
  let C := fun i ↦ pairing β t Y v (prefixWeight f i) (d i)
  have hi (i) (hi : i < k) : (2:ℝ)/387 - (S i - S (i+1)) ≤ C i := by
    have hr' := mul_le_mul (hs i hi.le).le (hr i hi).le
      (by norm_num : (0:ℝ) ≤ 1/129) (by linarith only [hs i hi.le])
    have he : C i = S i * r i - (S i - S (i+1)) :=
      (prefix_drift β t hc u T a k B Nat.succ i V).2.1
    rw [he]
    linarith only [hr']
  have hc₀ : (k:ℝ)/258 ≤ ∑ i ∈ Finset.range k, C i := by
    have hv := Finset.sum_le_sum (s := Finset.range k) fun i hi' ↦ hi i (Finset.mem_range.mp hi')
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub',hz,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul] at hv
    linarith only [hv,hs k le_rfl,show (258:ℝ) ≤ k by exact_mod_cast hk]
  refine ⟨hb.1.symm.trans_lt (hb.2.trans_lt ?_),hc₀,?_⟩
  · change 1 - S k < 1/3
    linarith only [hs k le_rfl]
  let D := squareAt β t Y u T a k B Nat.succ
  have cc (i) : Continuous (D i) := regular_section
    (square_regular β hc u T a k B Nat.succ i) ht
  have he : average β t Y v P =
      (∑ i ∈ Finset.range k, average β t Y v (D i)) / (k:ℝ) := by
    let F := fun W ↦ ∑ i ∈ Finset.range k, D i W
    have cF : Continuous F := continuous_finsetSum _ fun i _ ↦ cc i
    have hp' : P = fun W ↦ (k:ℝ)⁻¹ * F W := by
      funext W
      exact div_eq_inv_mul _ _
    rw [hp',expectation_scale β t hc v cF,div_eq_inv_mul]
    unfold F
    rw [mean_sum β t hc v cc]
  have hv (i) : 1032*C i - 3 ≤ 266256*average β t Y v (D i) :=
    price_step β t hc u T a k B Nat.succ i V ht
  have hv' := Finset.sum_le_sum (s := Finset.range k) fun i _ ↦ hv i
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at hv'
  rw [he,← mul_div_assoc,le_div_iff₀ (by exact_mod_cast (by omega : 0 < k) : (0:ℝ) < k)]
  linarith only [hv',hc₀]

def tailWeight (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (A : Finset L) (V : Ω) :=
  max 0 (wallSignal β t Y u A V ^ 2 - 2)

def charge (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) (B : Finset L) (V : Ω) :=
  tailWeight β t Y u (T a) V * blockSquare β t Y u T a k B Nat.succ V

theorem charge_regular (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) :
    regular (fun t ↦ charge β t Y u T a k B) := by
  have h := block_regular β hc u T a k B Nat.succ
  unfold regular at *
  exact (continuous_const.max (((signal_ct β hc u (T a)
    (continuous_subtype_val.comp continuous_fst) continuous_snd).pow 2).sub
      continuous_const)).mul h

theorem block_cap (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ I₁)
    (V : Ω) :
    excessCharge β t w p l Y u T R e a k V ≤ p * tailWeight β t Y u (T a) V := by
  let v := fasten (T a) u V
  let b := tailWeight β t Y u (T a) V
  let D := debit β t Y u T a k
  let Z := low β t w p l Y u T R e a k
  have hb : 0 ≤ b := le_max_left _ _
  have hn := (wall_nonneg β t hc u _).trans (energy_envelope β t hc u T a (Nat.zero_le k))
  have hh : 0 ≤ average β t Y v D :=
    (ratio_charge β t hc u T R e a k hw hw' hp hl ht V Nat.succ ∅).2.1
  have cz : Continuous Z := regular_section (low_regular β w p l hc u T R e a k) ht
  have h : average β t Y v Z ≤ average β t Y v (fun _ ↦ p*b) := by
    refine fiber_order β t hc v cz continuous_const fun W ↦ ?_
    have hf := (joint_failure β t Y u T R e a k Nat.succ 0 hw hw' hp hl (fill v W)).1
    simpa only [Z,b,tailWeight,v,signal_fixed β t Y u (Finset.Subset.refl (T a)) u V W,
      prefixWeight,Finset.range_zero,Finset.prod_empty,mul_one] using hf
  rw [mean_on_fiber β t hc v (fun _ ↦ p*b) (p*b) (fun _ ↦ rfl)] at h
  exact max_le (mul_nonneg hp.1 hb)
    ((sub_le_self _ (div_nonneg (mul_nonneg hp.1 hn) (by norm_num))).trans
      (max_le (mul_nonneg hp.1 hb) ((sub_le_self _ (mul_nonneg
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 4/5) hp.1) hh)).trans h)))

set_option maxHeartbeats 1100000 in
-- Integrate the anchor disintegration with the global normalizer.
/-- The upper estimate uses a charge defined without the excess, the
excursion or a survivor-conditioned denominator. -/
theorem pay_block (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (hk : 258 ≤ k) (B : Finset L)
    (hd : separate Y u (T a) (WilsonFresh4D.sampled T a k Nat.succ) k)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ I₁) :
    let Z := excessCharge β t w p l Y u T R e a k
    let P := blockSquare β t Y u T a k B Nat.succ
    average β t Y u Z ≤ 266256 * pairing β t Y u Z P ∧
    pairing β t Y u Z P ≤ p * average β t Y u (charge β t Y u T a k B) := by
  intro Z P
  have cz : Continuous Z := regular_section (excess_regular β w p l hc u T R e a k) ht
  have cp : Continuous P := regular_section (block_regular β hc u T a k B Nat.succ) ht
  have cc := regular_section (charge_regular β hc u T a k B) ht
  let G₀ := redraw β t Y (T a) u P
  have cg : Continuous G₀ := redraw_cont β t hc cp _ _
  have he : pairing β t Y u Z G₀ = pairing β t Y u Z P :=
    pull β t hc u (T a) cz cp (excess_fixed β t w p l Y u T R e a k)
  constructor
  · rw [← he]
    have c : Continuous (fun V ↦ Z V * G₀ V) := cz.mul cg
    rw [pairing,← expectation_scale β t hc u c]
    refine ordered_mean β t hc u cz (continuous_const.mul c) fun V ↦ ?_
    rcases (show 0 ≤ Z V from le_max_left _ _).eq_or_lt with hz|hz
    · rw [← hz,zero_mul,mul_zero]
    have h : 1 ≤ 266256 * G₀ V := (block_floor β t hc u T R e a k hk B hd
      hw hw' hp hl ht V hz).2.2
    linarith only [mul_le_mul_of_nonneg_left h hz.le]
  rw [← expectation_scale β t hc u cc]
  refine ordered_mean β t hc u (cz.mul cp) (continuous_const.mul cc) fun V ↦ ?_
  change Z V * P V ≤ p * (tailWeight β t Y u (T a) V * P V)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (block_cap β t hc u T R e a k hw hw' hp hl ht V)
    (block_unit β t hc u T a k B Nat.succ V).1

def chargeSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w : ℝ) (a k : ℕ) (B : Finset L) :=
  ∫ t in (0:ℝ)..w, S.indicator (fun s ↦ average β s Y u (charge β s Y u T a k B)) t

theorem pay_slice (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S)
    (R e a k : ℕ) (hk : 258 ≤ k) (B : Finset L)
    (hd : separate Y u (T a) (WilsonFresh4D.sampled T a k Nat.succ) k)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) :
    excessSlice β Y u T S w p l R e a k ≤
      266256 * (p * chargeSlice β Y u T S w a k B) := by
  let test := fun (g : ℝ → Ω → ℝ) ↦ S.indicator (fun s ↦ average β s Y u (g s))
  let Z := fun t ↦ excessCharge β t w p l Y u T R e a k
  let C := fun t ↦ charge β t Y u T a k B
  have it (g : ℝ → Ω → ℝ) (cg : regular g) : IntervalIntegrable (test g) volume 0 w := by
    apply restrict_time le_rfl hw.le hw'
    apply masked hs
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed_parameter β hc (t := fun t : I₁ ↦ (t : ℝ)) continuous_subtype_val u
      (f := fun t V ↦ g t V) cg
  change (∫ t in (0:ℝ)..w, test Z t) ≤ 266256 * (p * ∫ t in (0:ℝ)..w, test C t)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hw.le (it Z (excess_regular β w p l hc u T R e a k))
    (((it C (charge_regular β hc u T a k B)).const_mul p).const_mul _) fun t ht ↦ ?_
  by_cases he : t ∈ S
  · simp only [test,Set.indicator_of_mem he]
    have h := pay_block β t hc u T R e a k hk B hd hw hw' hp hl ⟨ht.1,ht.2.trans hw'⟩
    exact h.1.trans (mul_le_mul_of_nonneg_left h.2 (by norm_num))
  simp [test,Set.indicator_of_notMem he]

def chargeTotal (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) (B : ℕ → ℕ → Finset L) :=
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  ∑ i ∈ Finset.range 5, q^i * blocks (fun j ↦ chargeSlice β Y u T S
    (if i = 4 then cutoff β q R else 1) (i*D+j*k) k (B i j)) (rounds R)

theorem suppress_five (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {q z : ℝ} (hq : q ∈ I₁) (hz : 0 ≤ z)
    (R D J : ℕ) (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1)
    (hk : 258 ≤ span R J) (B : ℕ → ℕ → Finset L)
    (hd : ∀ a k, a + k ≤ 4 * D + J → separate Y u (T a) (WilsonFresh4D.sampled T a k Nat.succ) k) :
    excessTotal β q R Y u T D J z ≤ 266256 * chargeTotal β q R Y u T D J B := by
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  let w := fun i : ℕ ↦ if i = 4 then cutoff β q R else 1
  have hs := persistent_measurable β hc u T (4*D) J R
  unfold excessTotal chargeTotal
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  unfold blocks
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have he : i*D+j*k+k ≤ 4*D+J := by
    have h : (j+1)*k ≤ J := (Nat.mul_le_mul_right k (Finset.mem_range.mp hj)).trans (by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self J (rounds R))
    have h' := Nat.mul_le_mul_right D (show i ≤ 4 by have := Finset.mem_range.mp hi; omega)
    rw [Nat.succ_mul] at h
    omega
  have hw : 0 < w i ∧ w i ≤ 1 := by
    unfold w
    split
    · exact ⟨ha,ha'⟩
    exact ⟨zero_lt_one,le_rfl⟩
  have h := pay_slice β hc u T hs R (4*D+J) (i*D+j*k) k hk (B i j) (hd _ _ he)
    hw.1 hw.2 ⟨pow_nonneg hq.1 i,pow_le_one₀ hq.1 hq.2⟩
    (by unfold floorAt; positivity : 0 ≤ floorAt z j)
  refine (mul_le_mul_of_nonneg_left h
    (by unfold ratio; positivity : 0 ≤ ratio^j / 113)).trans_eq ?_
  ring


/-- Reanchor the loss at the first wall of an adjacent pair. Take its
true conditional mean with only that anchor fixed, and keep the sign. -/
def adjacentGap (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a : ℕ) :=
  let x := wallSignal β t Y u (T a)
  let g := failAt (trial β t Y u T a 1 Nat.succ) 0
  let r := fun V ↦ 1 - frozenMean β t Y u T a 1 Nat.succ 0 V
  pairing β t Y u (fun V ↦ x V ^ 2) (fun V ↦ r V - redraw β t Y (T a) u g V)

theorem adjacent_time (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a : ℕ) :
    IntervalIntegrable (fun t ↦ adjacentGap β t Y u T a) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  rw [continuousOn_iff_continuous_domRestrict]
  have h := gap_ct β hc u T a 1 ∅ Nat.succ 0
  simp only [regular,discrepancy,record,Finset.range_zero,Finset.biUnion_empty,
    Finset.union_empty] at h
  exact fixed_parameter β hc (t := fun t : I₁ ↦ (t:ℝ)) continuous_subtype_val u
    (f := fun t V ↦ wallSignal β t.1 Y u (T a) V ^ 2 *
      ((1 - frozenMean β t.1 Y u T a 1 Nat.succ 0 V) -
        redraw β t.1 Y (T a) u (failAt (trial β t.1 Y u T a 1 Nat.succ) 0) V))
    (((signal_ct β hc u _ (continuous_subtype_val.comp continuous_fst) continuous_snd).pow 2).mul h)

theorem tangent {s W r : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ W) (h : s ≤ (s + 4 * W) * r) :
    9*s ≤ 25*(s*r) + 4*W := by
  rcases (show 0 ≤ s+4*W by positivity).eq_or_lt with he|he
  · have hh : s = 0 := by linarith only [hs,hw,he]
    rw [hh]
    linarith only [hw]
  apply le_of_mul_le_mul_left _ he
  linarith only [mul_le_mul_of_nonneg_left h hs,sq_nonneg (s-W)]

theorem forecast_loss (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a j : ℕ) (h : forecast β t Y u T a j Finset.univ) :
    let W := fun i ↦ wallEnergy β t Y u (T i)
    let X := fun i ↦ wallSignal β t Y u (T i)
    W a ≤ W j ∧ average β t Y u (fun V ↦ (X j V - X a V)^2) = W j - W a := by
  intro W X
  have he : redraw β t Y Finset.univ u (X j) = X j := by
    funext V
    refine mean_on_fiber β t hc _ _ _ fun U ↦ ?_
    exact signal_fixed β t Y u (Finset.subset_univ _) u V U
  unfold WilsonFresh4D.forecast at h
  dsimp only at h
  unfold X at he
  rw [he] at h
  have hd : W j = W a + average β t Y u (fun V ↦ (X j V - X a V)^2) := h.2.1
  exact ⟨le_trans (le_add_of_nonneg_right h.1) hd.ge,by linarith only [hd]⟩

set_option maxHeartbeats 1200000 in
-- Only the frozen global draw uses centering at zero.
theorem adjacent_step (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a : ℕ) (ht : t ∈ I₁)
    (h : forecast β t Y u T a (a + 1) Finset.univ) :
    let W := fun i ↦ wallEnergy β t Y u (T i)
    W a ≤ 5 * adjacentGap β t Y u T a + 10 + 21 * (W (a+1) - W a) := by
  intro W
  let x := wallSignal β t Y u (T a)
  let y := wallSignal β t Y u (T (a+1))
  let f := trial β t Y u T a 1 Nat.succ
  let z := fun V ↦ x V ^ 2
  let g := failAt f 0
  let r := fun V ↦ 1 - frozenMean β t Y u T a 1 Nat.succ 0 V
  let m := redraw β t Y (T a) u g
  have cx : Continuous x := wallSignal_cont β t hc u _
  have cy : Continuous y := wallSignal_cont β t hc u _
  have cz : Continuous z := cx.pow 2
  have cg : Continuous g := continuous_const.sub (trial_ct β t hc u T a 1 Nat.succ 0)
  have cr : Continuous r := continuous_const.sub
    (regular_section (frozen_ct β hc u T a 1 Nat.succ 0) ht)
  have cm : Continuous m := redraw_cont β t hc cg _ _
  have hw : 0 ≤ W (a+1) := wall_nonneg β t hc u _
  have hr (V) : 9*z V ≤ 25*(z V * r V) + 4*W (a+1) := by
    have hr' := mean_comparison β t hc u (Finset.Subset.refl (T a)) (T (a+1)) V
    dsimp only at hr'
    rw [frozen β t Y u (Finset.Subset.refl (T a)),sub_add_sub_cancel] at hr'
    exact tangent (sq_nonneg _) hw hr'
  have h₁ := ordered_mean β t hc u (f := fun V ↦ 9*z V)
    (g := fun V ↦ 25*(z V * r V) + 4*W (a+1)) (continuous_const.mul cz)
    ((continuous_const.mul (cz.mul cr)).add continuous_const) hr
  erw [expectation_scale β t hc u cz,expectation_add β t hc u
    (continuous_const.mul (cz.mul cr)) continuous_const,expectation_scale β t hc u (cz.mul cr),
    mean_on_fiber β t hc u (fun _ ↦ 4*W (a+1)) (4*W (a+1)) (fun _ ↦ rfl)] at h₁
  change 9*W a ≤ 25*pairing β t Y u z r + 4*W (a+1) at h₁
  have hg (V) : z V * g V ≤ 2 + 4*(y V - x V)^2 := by
    change x V ^ 2 * (1 - accept (x V) (y V)) ≤ _
    by_cases he : 2 ≤ x V ^ 2 - 4*(y V-x V)^2
    · rw [accept_of_margin he,sub_self,mul_zero]
      positivity
    exact (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (accept_bounds _ _).1)).trans
      (by linarith only [not_le.mp he])
  have cd : Continuous (fun V ↦ (y V - x V)^2) := (cy.sub cx).pow 2
  have h₂ := ordered_mean β t hc u (f := fun V ↦ z V * g V)
    (g := fun V ↦ 2 + 4*(y V - x V)^2) (cz.mul cg)
    (continuous_const.add (continuous_const.mul cd)) hg
  erw [expectation_add β t hc u continuous_const (continuous_const.mul cd),
    expectation_scale β t hc u cd,mean_on_fiber β t hc u (fun _ ↦ 2) 2 (fun _ ↦ rfl)] at h₂
  obtain ⟨hn,hd⟩ := forecast_loss β t hc u T a (a+1) h
  change W a ≤ W (a+1) at hn
  change average β t Y u (fun V ↦ (y V - x V)^2) = W (a+1) - W a at hd
  rw [hd] at h₂
  change pairing β t Y u z g ≤ 2 + 4*(W (a+1)-W a) at h₂
  have hp : pairing β t Y u z m = pairing β t Y u z g :=
    pull β t hc u (T a) cz cg fun V U ↦ congrArg (· ^ 2)
      (signal_fixed β t Y u (Finset.Subset.refl (T a)) u V U)
  have he : adjacentGap β t Y u T a = pairing β t Y u z r - pairing β t Y u z g :=
    (sub_right β t hc u cr cm cz).trans (by rw [hp])
  linarith only [hn,h₁,h₂,he]

def meanGap (β t : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (a k : ℕ) := (∑ i ∈ Finset.range k, adjacentGap β t Y u T (a+i)) / (k:ℝ)

def gapSlice (β : ℝ) (Y : Ω → ℝ) (u : L → Option G) (T : ℕ → Finset L)
    (S : Set ℝ) (w : ℝ) (a k : ℕ) :=
  ∫ t in (0:ℝ)..w, S.indicator (fun s ↦ meanGap β s Y u T a k) t

def gapTotal (β q : ℝ) (R : ℕ) (Y : Ω → ℝ) (u : L → Option G)
    (T : ℕ → Finset L) (D J : ℕ) := five β q R Y u T D J (gapSlice β Y u T)

set_option maxHeartbeats 1200000 in
-- Disjoint adjacent increments sum to one endpoint difference.
/-- The joint empty tuple can use a zero allowance. -/
theorem adjacent_block (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (hk : 258 ≤ k) (ht : t ∈ I₁)
    (hf : ∀ i j, i ≤ j → j ≤ a + k → forecast β t Y u T i j Finset.univ)
    (n : ℕ) (hn : n = 0 → Y = fun _ ↦ 0) :
    100 * wallEnergy β t Y u (T a) ≤
      500 * meanGap β t Y u T a k + tariffAt β t Y u T a k + 1000*n := by
  let W := fun i ↦ wallEnergy β t Y u (T (a+i))
  let G₀ := fun i ↦ adjacentGap β t Y u T (a+i)
  have hh (i) (hi : i ≤ k) :=
    forecast_loss β t hc u T a (a+i) (hf _ _ (by omega) (by omega))
  have hb : 10*(W k-W 0) ≤ tariffAt β t Y u T a k := by
    let X := fun V ↦ (wallSignal β t Y u (T (a+k)) V - wallSignal β t Y u (T a) V)^2
    let D := debit β t Y u T a k
    have cx : Continuous X :=
      ((wallSignal_cont β t hc u _).sub (wallSignal_cont β t hc u _)).pow 2
    have cd : Continuous D := regular_section (debit_ct β hc u T a k) ht
    have he : average β t Y u X = W k-W 0 := (hh k le_rfl).2
    rw [← he,← expectation_scale β t hc u cx]
    exact ordered_mean β t hc u (continuous_const.mul cx) cd fun V ↦
      mul_le_mul_of_nonneg_left (excursion_ge (pathAt β t Y u T a V) (le_refl k)) (by norm_num)
  have hd : 0 ≤ W k-W 0 := sub_nonneg.mpr (hh k le_rfl).1
  have he (i) (hi : i < k) : W 0 ≤ 5*G₀ i + 10 + 21*(W (i+1)-W i) := by
    have h := adjacent_step β t hc u T (a+i) ht (hf _ _ (by omega) (by omega))
    unfold W
    rw [← Nat.add_assoc]
    exact (hh i hi.le).1.trans h
  rcases Nat.eq_zero_or_pos n with en|pn
  · have hz (A : Finset L) (V : Ω) : wallSignal β t Y u A V = 0 := by
      refine mean_on_fiber β t hc _ _ _ fun U ↦ ?_
      rw [mean_on_fiber β t hc u Y 0 (fun _ ↦ by rw [hn en]),sub_zero]
      exact congrFun (hn en) _
    have hw : wallEnergy β t Y u (T a) = 0 :=
      mean_on_fiber β t hc u _ _ fun V ↦ by simp [hz]
    have hg : meanGap β t Y u T a k = 0 := by
      unfold meanGap
      rw [Finset.sum_eq_zero,zero_div]
      intro i _
      unfold adjacentGap pairing
      exact mean_on_fiber β t hc u _ _ fun V ↦ by simp [hz]
    rw [hw,hg,en,Nat.cast_zero]
    linarith only [hb,hd]
  have hs := Finset.sum_le_sum (s := Finset.range k) fun i hi ↦ he i (Finset.mem_range.mp hi)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_range_sub,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have hp : (258:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast pn
  change 100 * W 0 ≤ 500 * ((∑ i ∈ Finset.range k, G₀ i)/(k:ℝ)) + _ + _
  rw [← mul_div_assoc,← sub_le_iff_le_add,← sub_le_iff_le_add,le_div_iff₀ (by linarith only [hp])]
  linarith only [hs,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hp hd,hd,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) k)]

theorem adjacent_slice (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {S : Set ℝ} (hs : MeasurableSet S)
    (R e a k : ℕ) (hk : 258 ≤ k)
    (hf : ∀ t i j, i ≤ j → j ≤ a + k → forecast β t Y u T i j Finset.univ)
    (n : ℕ) (hn : n = 0 → Y = fun _ ↦ 0)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) :
    100 * excessSlice β Y u T S w p l R e a k ≤
      p * (500 * gapSlice β Y u T S w a k + tariffSlice β Y u T S w a k) + 1000*n := by
  let Z := fun t ↦ excessCharge β t w p l Y u T R e a k
  let X := S.indicator (fun t ↦ average β t Y u (Z t))
  let M₀ := S.indicator (fun t ↦ meanGap β t Y u T a k)
  let D := S.indicator (fun t ↦ tariffAt β t Y u T a k)
  have hz : IntervalIntegrable X volume 0 w := by
    apply restrict_time le_rfl hw.le hw'
    apply masked hs
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    rw [continuousOn_iff_continuous_domRestrict]
    exact fixed_parameter β hc (t := fun t : I₁ ↦ (t:ℝ)) continuous_subtype_val u
      (f := fun t V ↦ Z t V) (excess_regular β w p l hc u T R e a k)
  have hm : IntervalIntegrable M₀ volume 0 w := by
    apply restrict_time le_rfl hw.le hw'
    apply masked hs
    unfold meanGap
    apply IntervalIntegrable.div_const
    rw [show (fun t ↦ ∑ i ∈ Finset.range k, adjacentGap β t Y u T (a+i)) =
        ∑ i ∈ Finset.range k, (fun t ↦ adjacentGap β t Y u T (a+i)) by ext; simp]
    exact IntervalIntegrable.sum _ fun i _ ↦ adjacent_time β hc u T (a+i)
  have hd := restrict_time le_rfl hw.le hw' (masked hs (tariff_time β hc u T a k))
  have h (t) (ht : t ∈ Set.Icc 0 w) : 100*X t ≤ p*(500*M₀ t + D t) + 1000*n := by
    by_cases he : t ∈ S
    · simp only [X,M₀,D,Set.indicator_of_mem he]
      have ht' : t ∈ I₁ := ⟨ht.1,ht.2.trans hw'⟩
      have cx : Continuous (fun V ↦ wallSignal β t Y u (T a) V ^ 2) :=
        (wallSignal_cont β t hc u (T a)).pow 2
      have cz : Continuous (Z t) := regular_section (excess_regular β w p l hc u T R e a k) ht'
      have hu : average β t Y u (Z t) ≤ p*wallEnergy β t Y u (T a) := by
        unfold wallEnergy
        rw [← expectation_scale β t hc u cx]
        refine ordered_mean β t hc u cz (continuous_const.mul cx) fun V ↦ ?_
        exact (block_cap β t hc u T R e a k hw hw' hp hl ht' V).trans
          (mul_le_mul_of_nonneg_left (max_le (sq_nonneg _) (sub_le_self _ (by norm_num))) hp.1)
      have hb := adjacent_block β t hc u T a k hk ht' (hf t) n hn
      linarith only [hu,mul_le_mul_of_nonneg_left hb hp.1,
        mul_le_mul_of_nonneg_right hp.2 (Nat.cast_nonneg (α := ℝ) n)]
    simp only [X,M₀,D,Set.indicator_of_notMem he,mul_zero,add_zero,zero_add]
    positivity
  have hi := intervalIntegral.integral_mono_on hw.le (hz.const_mul 100)
    ((((hm.const_mul 500).add hd).const_mul p).add (intervalIntegrable_const (c := 1000*(n:ℝ)))) h
  change 100 * (∫ t in (0:ℝ)..w, X t) ≤ p * (500 * (∫ t in (0:ℝ)..w, M₀ t) +
    (∫ t in (0:ℝ)..w, D t)) + _
  rw [intervalIntegral.integral_add (((hm.const_mul 500).add hd).const_mul p)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hm.const_mul 500) hd,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  exact hi.trans (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hw'))

set_option maxHeartbeats 1300000 in
-- Sum the signed comparison with the existing masks and geometric weights.
theorem adjacent_five (β : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) {q z : ℝ} (hq : q ∈ I₁) (hz : 0 ≤ z)
    (R D J : ℕ) (ha : 0 < cutoff β q R) (ha' : cutoff β q R ≤ 1)
    (hk : 258 ≤ span R J) (n : ℕ) (hn : n = 0 → Y = fun _ ↦ 0)
    (hf : ∀ t i j, i ≤ j → j ≤ 4 * D + J → forecast β t Y u T i j Finset.univ) :
    100 * excessTotal β q R Y u T D J z ≤
      500 * gapTotal β q R Y u T D J + paid β q R Y u T D J + 5000*n := by
  let S := persistent β Y u T (4*D) J R
  let k := span R J
  let w := fun i : ℕ ↦ if i = 4 then cutoff β q R else 1
  let Z := fun i j ↦ excessSlice β Y u T S (w i) (q^i) (floorAt z j) R (4*D+J) (i*D+j*k) k
  let G₀ := fun i j ↦ gapSlice β Y u T S (w i) (i*D+j*k) k
  let P := fun i j ↦ tariffSlice β Y u T S (w i) (i*D+j*k) k
  let b := fun (f : ℕ → ℕ → ℝ) i ↦ blocks (f i) (rounds R)
  have hs := persistent_measurable β hc u T (4*D) J R
  have hconst : blocks (fun _ ↦ 1000*(n:ℝ)) (rounds R) ≤ 1000*n := by
    have h := sum_cost (f := fun _ ↦ 1000*(n:ℝ)) (g := fun _ ↦ 0)
      (show 0 ≤ 1000*(n:ℝ) by positivity) (rounds R) (fun _ _ ↦ by simp)
    simpa only [blocks,mul_zero,Finset.sum_const_zero,sub_zero] using h.2
  have hb (i : ℕ) (hi : i ∈ Finset.range 5) :
      100*b Z i - (500*(q^i*b G₀ i) + q^i*b P i) ≤ 1000*n := by
    have hw : 0 < w i ∧ w i ≤ 1 := by
      unfold w
      split
      · exact ⟨ha,ha'⟩
      exact ⟨zero_lt_one,le_rfl⟩
    refine le_trans ?_ hconst
    unfold b blocks
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have he : i*D+j*k+k ≤ 4*D+J := by
      have h : (j+1)*k ≤ J := (Nat.mul_le_mul_right k (Finset.mem_range.mp hj)).trans (by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self J (rounds R))
      have h' := Nat.mul_le_mul_right D (show i ≤ 4 by have := Finset.mem_range.mp hi; omega)
      rw [Nat.succ_mul] at h
      omega
    have hu : 100 * Z i j ≤ q^i * (500 * G₀ i j + P i j) + 1000*n :=
      adjacent_slice β hc u T hs R (4*D+J) (i*D+j*k) k hk
        (fun t x y h₁ h₂ ↦ hf t x y h₁ (h₂.trans he)) n hn hw.1 hw.2
        ⟨pow_nonneg hq.1 i,pow_le_one₀ hq.1 hq.2⟩
        (by unfold floorAt; positivity : 0 ≤ floorAt z j)
    linarith only [mul_le_mul_of_nonneg_left hu
      (by unfold ratio; positivity : 0 ≤ ratio^j / 113)]
  have h := Finset.sum_le_sum hb
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  change 100 * excessTotal β q R Y u T D J z -
    (500 * gapTotal β q R Y u T D J + paid β q R Y u T D J) ≤ (↑(5:ℕ):ℝ) * (1000*n) at h
  norm_num at h
  linarith only [h]

set_option maxHeartbeats 6800000 in
-- Keep the original windows and allow different pretrial records on every pass.
/-- The canonical innovation bill is paid once over both clocks.
The signed adjacent gaps and the alternative truncated square charges
still require uniform control. The excursion is charged only once. -/
theorem physical_suppression {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {M₁ : ℕ} [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * slopeC ≤ b₀) (hd : ∀ m, -slopeC ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∃ (D : ℕ) (P : ℝ), 0 < D ∧ 0 < P ∧
    ∀ (c : Bool → ℝ) (N : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := sched b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R : ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    let J := R / 32 - 4 * D
    0 < cutoff β q R ∧ cutoff β q R ≤ ε * (start β)^3 ∧ 32 ≤ J ∧ max N 258 ≤ span R J ∧
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    let Y := source β R c b σ x
    let T := fun i ↦ joined x R (i*D)
    let B := allEnds β q Y blank T
    let U := residual β q R Y blank (joined x R) D J
    let G₁ := kept β q R Y blank (joined x R) D J
    let A₁ := paid β q R Y blank (joined x R) D J
    (∀ d ≤ R / 32, ∀ a w : ℝ, cutoff β q R ≤ a → a ≤ w → w ≤ 1 →
      q^4 * jointAbs β a w R d c b σ x ≤ ε * n) ∧
    (∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β Y blank T ≤ ε * n) ∧
    (∀ r d, r ≤ d → d ≤ R / 32 → ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 →
      let F := fun i ↦ windowEnergy β a w Y blank (joined x R i)
      jointAbs β a w R d c b σ x - F d ∈ Set.Icc (0:ℝ) (jointAbs β a w R r c b σ x - F r)) ∧
    0 ≤ A₁ ∧ U + A₁ ≤ G₁ + ε * n ∧
    outstanding β q R Y blank T - U ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    U ≤ 2 * B ∧ B ≤ U + 2 * ε * n ∧
    ∀ (u v : Fin n → Link4D (cube4 M₂) → Option G),
      (∀ j, throughRadius (x j) (4 * R / 5) (u j)) →
      (∀ j, throughRadius (x j) (4 * R / 5) (v j)) →
    ∀ (E : Fin n → ℕ → List (Link4D (cube4 M₂))),
      (∀ j i, i ≤ 5 → (E j i).Nodup ∧ ∀ l, l ∈ E j i ↔ l ∈ nearPair (x j) R D i) →
    let Z := fun j ↦ origin β R c (b j) (σ j) (x j) (u j) (v j)
    let Ls := fun j ↦ nearPair (x j) R D
    let W := ∑ j, residual β q R (Z j) (u j) (rim (x j) R) D J
    let B' := ∑ j, allEnds β q (Z j) (u j) (Ls j)
    let C := ∑ j, cleanPrice β q (mixed β Y (u j) (v j)) (u j) 5 (E j)
    let G₂ := ∑ j, kept β q R (Z j) (u j) (rim (x j) R) D J
    let A₂ := ∑ j, paid β q R (Z j) (u j) (rim (x j) R) D J
    let X := fun j ↦ mixed β Y (u j) (v j)
    let H := high β q R Y blank (joined x R) D J (ε * n) +
      ∑ j, high β q R (X j) (u j) (rim (x j) R) D J ε
    let F := deficits β q R Y blank (joined x R) D J (ε * n) +
      ∑ j, deficits β q R (X j) (u j) (rim (x j) R) D J ε
    let L₁ := lowTotal β q R Y blank (joined x R) D J (ε*n)
    let L₂ := ∑ j, lowTotal β q R (X j) (u j) (rim (x j) R) D J ε
    (∀ j, ∀ d ≤ R / 32, ∀ a w : ℝ, cutoff β q R ≤ a → a ≤ w → w ≤ 1 →
      q^4 * mixedAbs β a w R d c (b j) (σ j) (x j) (u j) (v j) ≤ ε) ∧
    (∀ j, ∀ T : Finset (Link4D (cube4 M₂)), q^4 * forwardPart β (Z j) (u j) T ≤ ε) ∧
    (∀ j, ∀ r d, r ≤ d → d ≤ R / 32 → ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 →
      let F := fun i ↦ windowEnergy β a w (Z j) (u j) (rim (x j) R i)
      let A := fun i ↦ mixedAbs β a w R i c (b j) (σ j) (x j) (u j) (v j)
      A d - F d ∈ Set.Icc (0:ℝ) (A r - F r)) ∧
    (∀ j, ∀ d ≤ R / 32, ∀ a w : ℝ, 0 ≤ a → a ≤ w → w ≤ 1 → (w-a) * (R:ℝ)^2 ≤ 1 →
      let A := mixedAbs β a w R d c (b j) (σ j) (x j) (u j) (v j)
      let I := windowEnergy β a w (Z j) (u j) (rim (x j) R d)
      q^4 * |heldEdge β a w R d c (b j) (σ j) (x j) (u j) (v j)| ≤ ε ∧
      q^4 * (A - I) ∈ Set.Icc (0:ℝ) (2*ε)) ∧
    0 ≤ A₂ ∧ W + A₂ ≤ G₂ + ε * n ∧
    U + W + (A₁ + A₂) ≤ G₁ + G₂ + 2 * ε * n ∧
    H - F ∈ Set.Icc (0 : ℝ) (1920 * n) ∧
    U + W + (A₁ + A₂) ≤ F + (1920 + 22 * ε) * n ∧
    B + B' + (A₁ + A₂) ≤ F + (1920 + 26 * ε) * n ∧
    ordinaryBand β Y blank (joined x R) (4*D+J) ∧
    (∀ j, ordinaryBand β (X j) (u j) (rim (x j) R) (4*D+J)) ∧
    0 ≤ L₁ ∧ 0 ≤ L₂ ∧ F - (L₁ + L₂) ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    U + W + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 23 * ε) * n ∧
    B + B' + (A₁ + A₂) ≤ L₁ + L₂ + (1920 + 27 * ε) * n ∧
    (∑ j, outstanding β q R (Z j) (u j) (Ls j)) - W ∈ Set.Icc (0 : ℝ) (ε * n) ∧
    W ≤ 2 * B' ∧ B' ≤ W + 2 * ε * n ∧
    W ≤ 3/2 * C + ε * n ∧ C ≤ 3/2 * W + 5/2 * ε * n ∧
    let Q₁ := retainedTotal β q R Y blank (joined x R) D J (ε*n)
    let Q₂ := ∑ j, retainedTotal β q R (X j) (u j) (rim (x j) R) D J ε
    0 ≤ Q₁ ∧ Q₁ ≤ L₁ ∧ 5 * (L₁-Q₁) ≤ 4*A₁ ∧
    0 ≤ Q₂ ∧ Q₂ ≤ L₂ ∧ 5 * (L₂-Q₂) ≤ 4*A₂ ∧
    L₁ + L₂ ≤ 5 * (Q₁ + Q₂) + 4 * (1920 + 23 * ε) * n ∧
    U + W + (A₁ + A₂)/5 ≤ Q₁ + Q₂ + (1920 + 23 * ε) * n ∧
    B + B' + (A₁ + A₂)/5 ≤ Q₁ + Q₂ + (1920 + 27 * ε) * n ∧
    let Z₁ := excessTotal β q R Y blank (joined x R) D J (ε*n)
    let Z₂ := ∑ j, excessTotal β q R (X j) (u j) (rim (x j) R) D J ε
    0 ≤ Z₁ ∧ Z₁ ≤ Q₁ ∧ 32 * (Q₁-Z₁) ≤ 2*G₁ + A₁ ∧
    0 ≤ Z₂ ∧ Z₂ ≤ Q₂ ∧ 32 * (Q₂-Z₂) ≤ 2*G₂ + A₂ ∧
    17*(Q₁+Q₂) ≤ 32*(Z₁+Z₂) + 15*(1920 + 23*ε)*n ∧
    L₁+L₂ ≤ 10*(Z₁+Z₂) + 9*(1920 + 23*ε)*n ∧
    U+W+(A₁+A₂)/5 ≤ 2*(Z₁+Z₂) + 2*(1920 + 23*ε)*n ∧
    B+B'+(A₁+A₂)/5 ≤ 2*(Z₁+Z₂) + (3840 + 50*ε)*n ∧
    let M₄ := gapTotal β q R Y blank (joined x R) D J
    let M₅ := ∑ j, gapTotal β q R (X j) (u j) (rim (x j) R) D J
    100*Z₁ ≤ 500*M₄+A₁+5000*n ∧ 100*Z₂ ≤ 500*M₅+A₂+5000*n ∧
    90*(Z₁+Z₂) ≤ 500*(M₄+M₅) + (29200 + 230*ε)*n ∧
    B+B'+9/50*(A₁+A₂) ≤ 10*(M₄+M₅) + (4040 + 50*ε)*n ∧
    ∀ (M₀ : ℕ → ℕ → Finset (Link4D (cube4 M₂)))
      (M₃ : Fin n → ℕ → ℕ → Finset (Link4D (cube4 M₂))),
    let I := billTotal β q R Y blank (joined x R) D J M₀ (fun _ _ ↦ Nat.succ)
    let I' := ∑ j, billTotal β q R (X j) (u j) (rim (x j) R) D J (M₃ j) (fun _ _ ↦ Nat.succ)
    let P₁ := chargeTotal β q R Y blank (joined x R) D J M₀
    let P₂ := ∑ j, chargeTotal β q R (X j) (u j) (rim (x j) R) D J (M₃ j)
    0 ≤ I ∧ 0 ≤ I' ∧ I+I' ≤ 2*(4 + cutoff β q R)*n ∧ I+I' ≤ 10*n ∧
    Z₁ ≤ 266256 * P₁ ∧ Z₂ ≤ 266256 * P₂ ∧
    Z₁+Z₂ ≤ 266256 * (P₁+P₂) ∧
    B+B'+(A₁+A₂)/5 ≤ 532512 * (P₁+P₂) + (3840 + 50*ε)*n := by
  obtain ⟨D,P,hD,hP,h⟩ := physical_pairs (M₁ := M₁) hℓ hδ hb hd ha hK
  refine ⟨D,P,hD,hP,?_⟩
  intro c N ε hε
  filter_upwards [h c (max N 258) ε hε, h c (max N 258) 1 zero_lt_one,
    physical_price (M₁ := M₁) hℓ hδ hb hd hP zero_lt_one,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK] with m hm h₁ hp hx
  intro R β M₂ q J
  have hJ : 32 ≤ J := hm.2.2.1
  have hR : 128 ≤ R := by unfold J at hJ; omega
  have hβ : 0 ≤ β := ((twoLoopBetaSchedule_pos_and_tendsto_atTop G
    su2IsCompactConnectedSimpleLieGroup hb hd).2.1 m).le
  have hcut : cutoff β q R ≤ 1 := h₁.2.1.trans (by
    rw [one_mul]
    exact pow_le_one₀ (start_mem hβ).1.le (start_mem hβ).2)
  have hqR : q * R ≤ 1 := hp _ (by positivity) le_rfl
  have hq : q ∈ I₁ := by
    have hq₀ : 0 ≤ q := by unfold q; positivity
    exact ⟨hq₀, (le_mul_of_one_le_right hq₀
      (by exact_mod_cast (show 1 ≤ R by omega) : 1 ≤ (R:ℝ))).trans hqR⟩
  refine ⟨hm.1,hm.2.1,hJ,(le_max_left _ _).trans hm.2.2.2.1,?_⟩
  intro n b σ x sep Y T B U G₁ A₁
  obtain ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',hh⟩ := hm.2.2.2.2 n b σ x sep
  refine ⟨ha₁,hf₁,he₁,hn₁,hg₁,ho₁,hb₁,hb₁',?_⟩
  intro u v hu hv E hE Z Ls W B' C G₂ A₂ X H F L₁ L₂
  obtain ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hprice,hf,hb',ho,ho',hL,hL',hdiff,hU,hB,
    ho₂,hb₂,hb₂',hc,hc',hq₁,hq₁',h₁',hq₂,hq₂',h₂',hl,hr,hb₁₀,
    hz₁,hz₁',hz₁'',hz₂,hz₂',hz₂'',hQ,hLL,hUW,hBB⟩ := hh u v hu hv E hE
  refine ⟨ha₂,hf₂,he₂,hs₂,hn₂,hg₂,hg,hprice,hf,hb',ho,ho',hL,hL',hdiff,hU,hB,
    ho₂,hb₂,hb₂',hc,hc',?_⟩
  intro Q₁ Q₂
  refine ⟨hq₁,hq₁',h₁',hq₂,hq₂',h₂',hl,hr,hb₁₀,?_⟩
  intro Z₁ Z₂
  refine ⟨hz₁,hz₁',hz₁'',hz₂,hz₂',hz₂'',hQ,hLL,hUW,hBB,?_⟩
  intro M₄ M₅
  have hs : ∀ i j, i ≠ j → 4 * R < torusInfDist M₂ (x i) (x j) :=
    fun i j h' ↦ hx.2.2.2 _ _ (sep i j h')
  have hy : Continuous Y := source_cont _ _ _ _ _ _
  have hj : 4*D+J ≤ R/32 := by unfold J at hJ ⊢; omega
  have hk : 258 ≤ span R J := (le_max_right _ _).trans hm.2.2.2.1
  have h₀ : 0 ≤ U := base_nonneg β hy blank (joined x R) hq.1 R D J hm.1
  have h₀' : 0 ≤ W := Finset.sum_nonneg fun j _ ↦
    base_nonneg β (mixed_cont _ (source_cont _ _ _ _ _ _) _ _)
      (u j) (rim (x j) R) hq.1 R D J hm.1
  have hz : n = 0 → Y = fun _ ↦ 0 := by
    intro he
    have : IsEmpty (Fin n) := ⟨fun i ↦ by have := i.isLt; omega⟩
    funext V
    simp [Y,source]
  have hm₄ : 100*Z₁ ≤ 500*M₄+A₁+5000*n :=
    adjacent_five β hy blank (joined x R) hq (mul_nonneg hε.le (Nat.cast_nonneg n))
      R D J hm.1 hcut hk n hz fun t i j hij hj' ↦
        (both_forecasts β t hR c b σ x hs hij (hj'.trans hj)).1 _ (Finset.subset_univ _)
  have hm₅ : 100*Z₂ ≤ 500*M₅+A₂+5000*n := by
    have h (j : Fin n) :
        100*excessTotal β q R (X j) (u j) (rim (x j) R) D J ε ≤
          500*gapTotal β q R (X j) (u j) (rim (x j) R) D J +
          paid β q R (Z j) (u j) (rim (x j) R) D J + 5000 := by
      have h₁ := adjacent_five β (mixed_cont β hy (u j) (v j)) (u j) (rim (x j) R) hq
        hε.le R D J hm.1 hcut hk 1 (by simp) fun t i d hid hd' ↦
          (both_forecasts β t hR c b σ x hs hid (hd'.trans hj)).2 j (u j) (v j)
            (hu j) (hv j) _ (Finset.subset_univ _)
      rw [Nat.cast_one,mul_one] at h₁
      have he : paid β q R (X j) (u j) (rim (x j) R) D J =
          paid β q R (Z j) (u j) (rim (x j) R) D J :=
        (selected_budget β q hR c b σ x hs j (hu j) (v j) D J).2.2.2.1
      change 100*excessTotal β q R (X j) (u j) (rim (x j) R) D J ε ≤
          500*gapTotal β q R (X j) (u j) (rim (x j) R) D J +
          paid β q R (X j) (u j) (rim (x j) R) D J + 5000 at h₁
      rwa [he] at h₁
    have h' := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h j
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ)] at h'
    exact h'
  change U+W+(A₁+A₂)/5 ≤ 2*(Z₁+Z₂) + 2*(1920 + 23*ε)*n at hUW
  change B+B'+(A₁+A₂)/5 ≤ 2*(Z₁+Z₂) + (3840 + 50*ε)*n at hBB
  refine ⟨hm₄,hm₅,?_,?_,?_⟩
  · linarith only [hm₄,hm₅,hUW,h₀,h₀']
  · linarith only [hm₄,hm₅,hBB]
  intro M₀ M₃ I I' P₁ P₂
  have hP₁ : Z₁ ≤ 266256 * P₁ :=
    suppress_five β hy blank (joined x R) hq (mul_nonneg hε.le (Nat.cast_nonneg n))
      R D J hm.1 hcut hk M₀ fun a k he ↦
        (both_separate β hR a k (he.trans hj) c b σ x hs).1
  have hP₂ : Z₂ ≤ 266256 * P₂ := by
    unfold P₂
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact suppress_five β (mixed_cont β hy (u j) (v j)) (u j) (rim (x j) R) hq hε.le
      R D J hm.1 hcut hk (M₃ j) fun a k he ↦
        (both_separate β hR a k (he.trans hj) c b σ x hs).2 j (u j) (v j) (hu j) (hv j)
  have hP : Z₁+Z₂ ≤ 266256 * (P₁+P₂) := by rw [mul_add]; exact add_le_add hP₁ hP₂
  have hI := both_bills β R D J ⟨hm.1.le,hcut⟩ c b σ x u v M₀ (fun _ _ ↦ Nat.succ)
    M₃ (fun _ _ _ ↦ Nat.succ)
  refine ⟨hI.1,hI.2.1,hI.2.2.1,hI.2.2.1.trans hI.2.2.2,hP₁,hP₂,hP,?_⟩
  change B+B'+(A₁+A₂)/5 ≤ 2*(Z₁+Z₂) + (3840 + 50*ε)*n at hBB
  linarith only [hP,hBB]

/-- Reading the tested wall already determines the trial, even if the
new occurrence has another index. This applies in particular to a
pretrial record enlarged by the whole field. -/
theorem revealed_zero (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (B : Finset L) (ρ : ℕ → ℕ) (i : ℕ)
    (hr : WilsonFresh4D.sampled T a k ρ i ⊆ record T a k B ρ i)
    (v : L → Option G) (W : Ω) :
    innovation β t Y v (record T a k B ρ) (trial β t Y u T a k ρ) i W = 0 := by
  let f := trial β t Y u T a k ρ
  let H := record T a k B ρ i
  have ha : T a ⊆ H := fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have he : redraw β t Y H v (f i) W = f i W := by
    refine mean_on_fiber β t hc _ _ _ fun U ↦ ?_
    change WilsonFresh4D.sampled T a k ρ i ⊆ H at hr
    simp only [f,trial,checkWall,signal_fixed β t Y u ha v W U,signal_fixed β t Y u hr v W U]
  change prefixWeight f i W * (f i W - redraw β t Y H v (f i) W) = 0
  rw [he,sub_self,mul_zero]

/-- Charge each one-wall mean under the actual anchor law to the same
excursion. The bound for low uses the very same occurrence. -/
theorem single_price (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (ρ : ℕ → ℕ) (i : ℕ)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ I₁)
    (V : Ω) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let b := tailWeight β t Y u (T a) V
    let m := average β t Y v (failAt f i)
    let D := average β t Y v (debit β t Y u T a k)
    5*b*m ≤ 2*D ∧ average β t Y v (low β t w p l Y u T R e a k) ≤ p*b*(1-m) := by
  intro v f b m D
  let d := debit β t Y u T a k
  let Z := low β t w p l Y u T R e a k
  let g := failAt f i
  have cd : Continuous d := regular_section (debit_ct β hc u T a k) ht
  have cz : Continuous Z := regular_section (low_regular β w p l hc u T R e a k) ht
  have cg : Continuous g := continuous_const.sub (trial_ct β t hc u T a k ρ i)
  have h (W) : let U := fill v W
      Z U ≤ p*b*(1-g U) ∧ 5*b*g U ≤ 2*d U := by
    intro U
    have hb : tailWeight β t Y u (T a) U = b := by
      simp only [b,U,v,tailWeight,signal_fixed β t Y u (Finset.Subset.refl (T a)) u V W]
    have he : prefixWeight (trial β t Y u T a k (fun _ ↦ ρ i)) 1 U = f i U := by
      simp [prefixWeight,f,trial,WilsonFresh4D.sampled]
    have h₀ := joint_failure β t Y u T R e a k (fun _ ↦ ρ i) 1 hw hw' hp hl U
    change Z U ≤ p * tailWeight β t Y u (T a) U * _ ∧
      5 * tailWeight β t Y u (T a) U * (1 - _) ≤ 2*d U at h₀
    rw [hb,he] at h₀
    simpa only [g,failAt,sub_sub_cancel] using h₀
  have h₁ := fiber_order β t hc v (f := fun W ↦ 5*b*g W) (g := fun W ↦ 2*d W)
    (continuous_const.mul cg) (continuous_const.mul cd) (fun W ↦ (h W).2)
  have h₂ := fiber_order β t hc v (g := fun W ↦ p*b*(1-g W))
    cz (continuous_const.mul (continuous_const.sub cg)) (fun W ↦ (h W).1)
  rw [expectation_scale β t hc v cg,expectation_scale β t hc v cd] at h₁
  erw [expectation_scale β t hc v (continuous_const.sub cg),avg_sub β t hc v continuous_const cg,
    mean_on_fiber β t hc v (fun _ ↦ 1) 1 (fun _ ↦ rfl)] at h₂
  exact ⟨h₁,h₂⟩

/-- Both orders and the exact number of off-diagonal occurrence pairs.
The product of means is retained on the left. -/
theorem tariff_pairs (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (a k : ℕ) (ρ : ℕ → ℕ) (J : Finset ℕ) (ht : t ∈ I₁) (V : Ω) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k ρ
    let b := tailWeight β t Y u (T a) V
    let m := fun i ↦ average β t Y v (failAt f i)
    let C := fun i j ↦ pairing β t Y v (failAt f i) (failAt f j)
    let D := average β t Y v (debit β t Y u T a k)
    5*b*(offDiag J m C + ∑ i ∈ J, ∑ j ∈ J.erase i, m i * m j) ≤
      (J.card:ℝ) * ((J.card - 1 : ℕ):ℝ) * (2*D) := by
  intro v f b m C D
  have hb : 0 ≤ b := le_max_left _ _
  have h := moments β t hc v (trial_ct β t hc u T a k ρ)
    (fun _ _ ↦ accept_bounds _ _) J
  have hu (i j) : 5*b*C i j ≤ 2*D := by
    have hh : C i j ≤ m i := ((h.2.2 i j).2.trans (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
      (single_price β t hc u T 0 0 a k ρ i zero_lt_one le_rfl
        ⟨zero_le_one,le_rfl⟩ (le_refl 0) ht V).1
  unfold offDiag
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := J) (g := fun i ↦ ∑ _j ∈ J.erase i, 2*D) ?_).trans_eq ?_
  · intro i _
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [sub_add_cancel]
    exact hu i j
  calc
    _ = ∑ _i ∈ J, ((J.card - 1 : ℕ):ℝ) * (2*D) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_const,Finset.card_erase_of_mem hi,nsmul_eq_mul]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

set_option maxHeartbeats 900000 in
-- Use the mean at one occurrence to avoid a quadratic loss in 258.
/-- The second branch has a finite tariff price. The coefficient 102
is too large for the unspent fraction of the five-pass comparison. -/
theorem second_price (β t : ℝ) {Y : Ω → ℝ} (hc : Continuous Y) (u : L → Option G)
    (T : ℕ → Finset L) (R e a k : ℕ) (hk : 258 ≤ k)
    (hd : separate Y u (T a) (WilsonFresh4D.sampled T a k Nat.succ) k)
    {w p l : ℝ} (hw : 0 < w) (hw' : w ≤ 1) (hp : p ∈ I₁) (hl : 0 ≤ l) (ht : t ∈ I₁)
    (V : Ω) (h : 0 < excessCharge β t w p l Y u T R e a k V) :
    let v := fasten (T a) u V
    let f := trial β t Y u T a k Nat.succ
    let r := fun i ↦ 1 - frozenMean β t Y u T a k Nat.succ i V
    let m := fun i ↦ average β t Y v (failAt f i)
    let C := fun i j ↦ pairing β t Y v (failAt f i) (failAt f j)
    let D := average β t Y v (debit β t Y u T a k)
    let J := Finset.range k
    (∑ i ∈ J, (r i - m i)) ≤ (k:ℝ)/258 →
      ((k:ℝ)/258)^2 < offDiag J m C ∧
      excessCharge β t w p l Y u T R e a k V ≤ 102*p*D := by
  intro v f r m C D J he
  have hh := signed_pairs β t hc u T R e a k hk hd hw hw' hp hl ht V h
  refine ⟨hh.2.2.resolve_left (not_lt.mpr he),?_⟩
  have hm : ∃ i ∈ J, 1/258 ≤ m i := by
    by_contra! hn
    have hs := Finset.sum_lt_sum_of_nonempty
      (show J.Nonempty from Finset.nonempty_range_iff.mpr (by omega))
      (f := fun _ ↦ (1:ℝ)/258) (g := fun i ↦ r i - m i)
      (fun i hi ↦ by
        have hr : 1/129 < r i := (hh.1 i (Finset.mem_range.mp hi)).1
        linarith only [hr,hn i hi])
    rw [Finset.sum_const,show J.card = k from Finset.card_range k,nsmul_eq_mul] at hs
    linarith only [hs,he]
  obtain ⟨i,_,hi⟩ := hm
  let b := tailWeight β t Y u (T a) V
  let L₀ := average β t Y v (low β t w p l Y u T R e a k)
  have hb : 0 ≤ b := le_max_left _ _
  have hd₀ : 0 ≤ D := (ratio_charge β t hc u T R e a k hw hw' hp hl ht V Nat.succ J).2.1
  have hp' := single_price β t hc u T R e a k Nat.succ i hw hw' hp hl ht V
  have h₁ : 5*b*m i ≤ 2*D := hp'.1
  have h₂ : L₀ ≤ p*b*(1-m i) := hp'.2
  have h₃ : p*b/258 ≤ p*b*m i := by
    linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg hp.1 hb)]
  have hn := (wall_nonneg β t hc u _).trans (energy_envelope β t hc u T a (Nat.zero_le k))
  have h₀ : 0 ≤ 102*p*D := mul_nonneg (mul_nonneg (by norm_num) hp.1) hd₀
  refine max_le h₀ ((sub_le_self _ (div_nonneg (mul_nonneg hp.1 hn) (by norm_num))).trans
    (max_le h₀ ?_))
  change L₀ - (4/5)*p*D ≤ 102*p*D
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ hp.1]

end
end Aperanton.WilsonSuppression4D
