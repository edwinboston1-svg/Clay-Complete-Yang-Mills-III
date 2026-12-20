/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SparseWilson4D
import Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
import Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
import Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
import Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D
import Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
import Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
import Aperanton.UVBrillingerCumulantAndGoodEventAF4D

/-!
# Sparse excision for the rescaled Wilson cube field on the diagonal sequence

The torus side is 2 M 2^(2m). Pay first for its volume and then for four
insertions of the canonical cube scale. A fixed cap on rough plaquettes per
ball suffices. Both the two-point and connected four-point errors use the
same event. Their bounds are uniform in the insertion sites.

## The fields it supplies

On the diagonal sequence, with the faithful two-loop schedule of couplings, three hypotheses of
the continuum half are each equivalent to the same statement read on the sparse event of root
1403 (fewer than a fixed number of rough plaquettes in every ball):

* `cube_floor_iff`: `CubeFieldFourPointFloorHyp` (root 1224), the floor of the connected
  four-point function of the cube field on separated test supports;
* `wilson_match_iff`, `pair_match_iff`: `WilsonTwoLoopTwoPointMatch` (root 1234), and
  `LatticeTwoPointMatch` of the rescaled cube field for every weight and every model;
* `midpoint_iff`: `TestFreeOffDiagMidpointHyp` (root 692), the midpoint test of the moments
  of every order.

## The estimates under them

* `diagonal_excision`: at all sites the two-point function and the connected four-point
  function differ from their sparse forms by at most `24 * (Z ^ 2 * cost)` and
  `768 * (Z ^ 4 * cost)`; `cost` is summable and `Z ^ n * cost` tends to zero for `n ≤ 4`
  (`cost_summable`, `scaled_cost`, `scaled_cost_zero`, `weighted_summable`).
* `moment_excision`: the moment of every order at arbitrary sites, coincidences included,
  differs from its sparse form by at most `sourceError`, which is summable along the sequence
  (`sourceError_summable`).
* `escape_powerset`, `weighted_escape`: the escape probability with the count of all subsets
  of a ball, for every radius, and a cap `ballCap` that grows with the volume of the ball and
  with the logarithmic size of the observable.
* `annulus_excision`: the annulus weight `exp (c * R ^ 4 * |·|)` on the good event differs
  from its sparse form by at most `(2 * M) ^ 4 * exp (-(p * m))`, for every `R ≥ 1` and
  every `c ≥ 0`.
-/

namespace Aperanton.SparseWilsonCubeCorrelators4D
open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.Peristrophe
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D

noncomputable section
set_option autoImplicit false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
variable (F : FaithfulGaugeCarrier G d)

abbrev box (M m : ℕ) := cube4 (twoLoopTorusSide M (fun n ↦ n) m)

def slope : ℝ := faithfulOneLoopSlope F * Real.log 2

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem slope_pos : 0 < slope F := by
  have h := F.hc_R_pos
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold slope faithfulOneLoopSlope
  positivity

def rate (p : ℝ) := 8 * Real.log 2 + p

/-- Cap chosen once for a requested decay rate and a plaquette threshold. -/
def cutoff (ε p : ℝ) := cap ε (slope F / 2) (rate p)

def retained (M : ℕ) [NeZero M] (ε p β : ℝ) (m : ℕ) :=
  sparse F ε (radius ε β) (cutoff F ε p) (box M m)

def cost (M : ℕ) (ε p : ℝ) (m : ℕ) :=
  bound M (cutoff F ε p) (rate p) (m+m)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem cost_summable (M : ℕ) (ε : ℝ) {p : ℝ} (hp : 0 < p) :
    Summable (cost F M ε p) := by
  have h : 0 < rate p := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold rate
    positivity
  exact (bound_summable M (cutoff F ε p) h).comp_injective
    (show Function.Injective (fun m : ℕ ↦ m+m) by intro i j he; dsimp only at he; omega)

/-- Includes the extra factor 2^m of spatial and temporal growth in physical units. -/
theorem diagonal_escape (M : ℕ) [NeZero M] {ε p : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, slope F * m ≤ β →
      escape F ε β (radius ε β) (cutoff F ε p) (box M m) ≤ cost F M ε p m := by
  filter_upwards [(grows (slope_pos F)).eventually
    (eventually_ge_atTop (slrpPeierlsBetaMin d ε 1))] with m hm
  intro β hβ
  have he : ∀ μ, box M m μ = 2 * (2^(m+m) * M) := by
    intro μ
    simp [box, cube4, twoLoopTorusSide, dyadicConfBase, pow_add, mul_assoc]
  have hv : Fintype.card (Site4D (box M m)) ≤ (2 * (2^(m+m) * M))^4 := by
    simp [he]
  exact escape_dyadic F (fun _ ↦ 2^(m+m) * M) he hv hε (half_pos (slope_pos F))
    (hm.trans hβ) (by push_cast; linarith)

def Z (ℓ : ℝ) (M m : ℕ) := canonicalCubeScale F.c_R (twoLoopSpacing ℓ M) m

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The normalization is paid before passing to a limit, for any number of
insertions. With n = 4 the remaining exponential rate is exactly 2 p. -/
theorem scaled_cost (ℓ : ℝ) (M : ℕ) (ε p : ℝ) (n m : ℕ) :
    Z F ℓ M m ^ n * cost F M ε p m =
    (Z F ℓ M 0 ^ n * ((2 * (M:ℝ))^4 * 486 ^ cutoff F ε p)) *
      Real.exp ((m:ℝ) * (4 * n * Real.log 2 - 2 * rate p)) := by
  have hz : Z F ℓ M m = Z F ℓ M 0 * ((2:ℝ)^m)^4 := by
    simp only [Z, canonicalCubeScale, twoLoopSpacing, dyadicConfBase, pow_zero, one_mul,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, inv_div, div_pow]
    ring
  have hpow : (((2:ℝ)^m)^4)^n = Real.exp ((m * (4 * (n:ℝ))) * Real.log 2) := by
    rw [← pow_mul, ← pow_mul, show (m * (4 * (n:ℝ))) = ((m*4*n:ℕ):ℝ) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num), mul_assoc]
  rw [hz, mul_pow, hpow]
  unfold cost bound
  push_cast
  rw [show (m:ℝ) * (4 * n * Real.log 2 - 2 * rate p) =
    (m * (4 * (n:ℝ))) * Real.log 2 + (m + m:ℝ) * (-rate p) by ring, Real.exp_add]
  ring

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The source error is summable even after multiplying by exp(p m)
at orders zero through four. -/
theorem weighted_summable (ℓ : ℝ) (M : ℕ) (ε : ℝ) {p : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : n ≤ 4) :
    Summable (fun m : ℕ ↦ Real.exp ((m:ℝ)*p) *
      (Z F ℓ M m ^ n * cost F M ε p m)) := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  have hneg : p + (4 * n * Real.log 2 - 2 * rate p) < 0 := by
    unfold rate
    nlinarith [mul_le_mul_of_nonneg_right hn' hlog.le]
  refine ((Real.summable_exp_nat_mul_iff.mpr hneg).mul_left
    (Z F ℓ M 0 ^ n * ((2*(M:ℝ))^4 * 486 ^ cutoff F ε p))).congr ?_
  intro m
  rw [scaled_cost, mul_add, Real.exp_add]
  ring

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem scaled_cost_zero (ℓ : ℝ) (M : ℕ) (ε : ℝ) {p : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : n ≤ 4) :
    Tendsto (fun m ↦ Z F ℓ M m ^ n * cost F M ε p m) atTop (𝓝 0) := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn' : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  have hneg : 4 * n * Real.log 2 - 2 * rate p < 0 := by
    unfold rate
    nlinarith [mul_le_mul_of_nonneg_right hn' hlog.le]
  simp_rw [scaled_cost]
  exact ((Real.summable_exp_nat_mul_iff.mpr hneg).mul_left _).tendsto_atTop_zero

def fullTwo (ℓ : ℝ) (M : ℕ) [NeZero M] (β : ℝ) (m : ℕ) (x y : Site4D (box M m)) :=
  Z F ℓ M m ^ 2 * ymExpect4D G F.wilsonPlaq β (box M m) (fun U ↦
    centred F.wilsonPlaq β (box M m) (plaqCubeCellField F.wilsonPlaq) x U *
    centred F.wilsonPlaq β (box M m) (plaqCubeCellField F.wilsonPlaq) y U)

def sparseTwo (ℓ : ℝ) (M : ℕ) [NeZero M] (ε p β : ℝ) (m : ℕ) (x y : Site4D (box M m)) :=
  Z F ℓ M m ^ 2 * condSiteCov4D G F.wilsonPlaq β (box M m) (retained F M ε p β m)
    (plaqCubeCellField F.wilsonPlaq) x y

def fullFour (ℓ : ℝ) (M : ℕ) [NeZero M] (β : ℝ) (m : ℕ) (σ : Fin 4 → Site4D (box M m)) :=
  Z F ℓ M m ^ 4 * connSiteCumulant4 G F.wilsonPlaq β (box M m)
    (plaqCubeCellField F.wilsonPlaq) σ

def sparseFour (ℓ : ℝ) (M : ℕ) [NeZero M] (ε p β : ℝ) (m : ℕ) (σ : Fin 4 → Site4D (box M m)) :=
  Z F ℓ M m ^ 4 * condSiteCumulant4D G F.wilsonPlaq β (box M m) (retained F M ε p β m)
    (plaqCubeCellField F.wilsonPlaq) σ

/-- Both errors include the change of centering, and the fourth includes
the change of all three disconnected pair products. No separation is needed. -/
theorem diagonal_excision (ℓ : ℝ) (M : ℕ) [NeZero M] {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, slope F * m ≤ β →
      ∀ (x y : Site4D (box M m)) (σ : Fin 4 → Site4D (box M m)),
        |fullTwo F ℓ M β m x y - sparseTwo F ℓ M ε p β m x y| ≤
          24 * (Z F ℓ M m ^ 2 * cost F M ε p m) ∧
        |fullFour F ℓ M β m σ - sparseFour F ℓ M ε p β m σ| ≤
          768 * (Z F ℓ M m ^ 4 * cost F M ε p m) := by
  filter_upwards [diagonal_escape F M (p := p) hε,
    (cost_summable F M ε hp).tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with m he hc
  intro β hβ x y σ
  have hbad := he β hβ
  have hb := abs_wilsonPlaq_le_and_one_pos F
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hm : MeasurableSet (retained F M ε p β m) := sparse_meas F ε _ _
  obtain ⟨h₂,h₄⟩ := ymExpect4D_goodEvent_excision_cov2_and_cumulant4 hs β (box M m)
    (φ := plaqCubeCellField F.wilsonPlaq) (continuous_plaqCubeCellField hs)
    (plaqCubeCellField_shift _) (abs_plaqCubeCellField_le _ hb.1 hb.2)
    hm (hbad.trans hc.le) x y σ
  constructor
  · unfold fullTwo sparseTwo
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm (24:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (h₂.trans (mul_le_mul_of_nonneg_left hbad (by norm_num))) (sq_nonneg _)
  · unfold fullFour sparseFour
    have hz : 0 ≤ Z F ℓ M m ^ 4 := by positivity
    rw [← mul_sub, abs_mul, abs_of_nonneg hz, mul_left_comm (768:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (h₄.trans (mul_le_mul_of_nonneg_left hbad (by norm_num))) hz

open Aperanton.ClayMillenniumSpec4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.ContinuumRungBridge4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D

/-- The linear bound used by both estimates on the schedule of the diagonal theorem. -/
theorem schedule_floor {b : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b)
    {δ : ℕ → ℝ} (hδ : ∀ m, -faithfulOneLoopSlope F ≤ δ m) (m : ℕ) :
    slope F * m ≤ faithfulTwoLoopBetaSchedule F b δ m := by
  have h := faithfulTwoLoopBetaSchedule_linear_floor F hb hδ m
  have hp : 0 < faithfulOneLoopSlope F := by
    have := F.hc_R_pos
    unfold faithfulOneLoopSlope
    positivity
  unfold slope
  linarith

def testFloor (W : ℕ → SpacetimeN 4 → ℝ) : Prop :=
  ∃ (T : SeparatedTestQuadruple4D) (c : ℝ),
    (∀ i v, (T.f i v).im = 0) ∧ (∀ i v, 0 ≤ (T.f i v).re) ∧
    0 < quadIntegralProd T ∧ 0 < c ∧
    ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 4,
      (∀ i, T.f i (x i) ≠ 0) → c ≤ W m x

private lemma floor_transfer {A B : ℕ → SpacetimeN 4 → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hd : ∀ᶠ m in atTop, ∀ x, |A m x - B m x| ≤ e m) :
    testFloor A → testFloor B := by
  rintro ⟨T,c,hr,hn,hi,hc,h⟩
  refine ⟨T,c/2,hr,hn,hi,half_pos hc,?_⟩
  filter_upwards [h, hd, he.eventually (gt_mem_nhds (half_pos hc))] with m hm hd' he'
  intro x hx
  linarith [(abs_le.mp (hd' x)).2, hm x hx]

/-- The very same separated supports can be used for either floor. -/
theorem cube_floor_iff (ℓ : ℝ) (M : ℕ) [NeZero M] {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {b : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b)
    {δ : ℕ → ℝ} (hδ : ∀ m, -faithfulOneLoopSlope F ≤ δ m) :
    let β := faithfulTwoLoopBetaSchedule F b δ
    CubeFieldFourPointFloorHyp F ℓ M (fun m ↦ m) β ↔
      testFloor (fun m x ↦ sparseFour F ℓ M ε p (β m) m
        (fun i ↦ idxSite (box M m) (cellIdx (twoLoopSpacing ℓ M m) 4 x i))) := by
  intro β
  let sites := fun (m : ℕ) (x : SpacetimeN 4) (i : Fin 4) ↦
    idxSite (box M m) (cellIdx (twoLoopSpacing ℓ M m) 4 x i)
  let A := fun m x ↦ fullFour F ℓ M (β m) m (sites m x)
  let B := fun m x ↦ sparseFour F ℓ M ε p (β m) m (sites m x)
  let e := fun m ↦ 768 * (Z F ℓ M m ^ 4 * cost F M ε p m)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (scaled_cost_zero F ℓ M ε hp (n := 4) le_rfl).const_mul (768:ℝ)
  have hd : ∀ᶠ m in atTop, ∀ x, |A m x - B m x| ≤ e m := by
    filter_upwards [diagonal_excision F ℓ M hε hp] with m hm
    exact fun x ↦ (hm (β m) (schedule_floor F hb hδ m) 0 0 (sites m x)).2
  change testFloor A ↔ testFloor B
  exact ⟨floor_transfer he hd, floor_transfer he (hd.mono fun m hm x ↦
    (abs_sub_comm _ _).trans_le (hm x))⟩

/-- The weighted, separated pair test with the same order of quantifiers
as LatticeTwoPointMatch. -/
def pairTest (W : ℕ → SpacetimeN 2 → ℝ) (wt mdl : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
    ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      euclidNormSq4 (x 0) ≤ δ ^ 2 →
      euclidNormSq4 (x 1 - ![r,0,0,0]) ≤ δ ^ 2 →
      wt r * |W m x - mdl (euclidNorm4 (x 0 - x 1))| ≤ η

private lemma pair_transfer {A B : ℕ → SpacetimeN 2 → ℝ} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (hd : ∀ᶠ m in atTop, ∀ x, |A m x - B m x| ≤ e m) (wt mdl : ℝ → ℝ) :
    pairTest A wt mdl → pairTest B wt mdl := by
  intro h η hη
  obtain ⟨r₀,hr₀,hw⟩ := h (η/2) (half_pos hη)
  refine ⟨r₀,hr₀,?_⟩
  intro r hr hr' δ hδ hδ'
  have he' : Tendsto (fun m ↦ wt r * e m) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (wt r)
  filter_upwards [hw r hr hr' hδ hδ', hd, he'.eventually (gt_mem_nhds (half_pos hη))]
    with m hm hd' hb
  intro x hx hy
  by_cases hwt : 0 ≤ wt r
  · have ht := abs_sub_le (B m x) (A m x) (mdl (euclidNorm4 (x 0 - x 1)))
    rw [abs_sub_comm (B m x) (A m x)] at ht
    have hstep := mul_le_mul_of_nonneg_left
      (ht.trans (add_le_add_left (hd' x) _)) hwt
    linarith [hm x hx hy]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hwt) (abs_nonneg _)).trans hη.le

def sparsePair (ℓ : ℝ) (M : ℕ) [NeZero M] (ε p : ℝ) (β : ℕ → ℝ)
    (m : ℕ) (x : SpacetimeN 2) :=
  sparseTwo F ℓ M ε p (β m) m
    (cellSite (box M m) (twoLoopSpacing ℓ M m) (x 0))
    (cellSite (box M m) (twoLoopSpacing ℓ M m) (x 1))

variable (L : IsCompactConnectedSimpleLieGroup G) (hf : Function.Injective L.carrier.rep.ρ)

private lemma field_eq (ℓ : ℝ) (M : ℕ) [NeZero M] (β : ℝ) (m : ℕ) (x : SpacetimeN 2) :
    let C := FaithfulGaugeCarrier.ofSimpleLieGroup L hf
    siteCorr L.carrier.wilsonPlaq β (box M m) (twoLoopSpacing ℓ M m)
      (rescaledCubeField L.carrier (Z C ℓ M m) β (box M m)) 2 x =
    fullTwo C ℓ M β m (cellSite (box M m) (twoLoopSpacing ℓ M m) (x 0))
      (cellSite (box M m) (twoLoopSpacing ℓ M m) (x 1)) := by
  intro C
  rw [show rescaledCubeField L.carrier (Z C ℓ M m) β (box M m) =
      fun y U ↦ Z C ℓ M m * centred L.carrier.wilsonPlaq β (box M m)
        (plaqCubeCellField L.carrier.wilsonPlaq) y U from rfl,
    siteCorr_smul, siteCorr_two]
  rfl

/-- The original match and the restricted test use the very same weight and
model, with the same normalization and the same order of limits. -/
theorem pair_match_iff (ℓ : ℝ) (M : ℕ) [NeZero M] {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {b : ℝ} (hb : 2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hf) ≤ b)
    {δ : ℕ → ℝ}
    (hδ : ∀ m, -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hf) ≤ δ m)
    (wt mdl : ℝ → ℝ) :
    let C := FaithfulGaugeCarrier.ofSimpleLieGroup L hf
    let β := faithfulTwoLoopBetaSchedule C b δ
    LatticeTwoPointMatch L (twoLoopTorusSide M (fun m ↦ m))
      (fun _ ↦ NeZero.pos _) (twoLoopSpacing ℓ M) β
      (fun m ↦ rescaledCubeField L.carrier (Z C ℓ M m) (β m) (box M m)) wt mdl ↔
      pairTest (sparsePair C ℓ M ε p β) wt mdl := by
  intro C β
  let A := fun m x ↦ siteCorr L.carrier.wilsonPlaq (β m) (box M m) (twoLoopSpacing ℓ M m)
    (rescaledCubeField L.carrier (Z C ℓ M m) (β m) (box M m)) 2 x
  let B := sparsePair C ℓ M ε p β
  let e := fun m ↦ 24 * (Z C ℓ M m ^ 2 * cost C M ε p m)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (scaled_cost_zero C ℓ M ε hp (n := 2) (by decide)).const_mul (24:ℝ)
  have hd : ∀ᶠ m in atTop, ∀ x, |A m x - B m x| ≤ e m := by
    filter_upwards [diagonal_excision C ℓ M hε hp] with m hm
    intro x
    unfold A B sparsePair
    rw [field_eq L hf]
    exact (hm (β m) (schedule_floor C hb hδ m) _ _ (fun _ ↦ 0)).1
  change pairTest A wt mdl ↔ pairTest B wt mdl
  exact ⟨pair_transfer he hd wt mdl, pair_transfer he (hd.mono fun m hm x ↦
    (abs_sub_comm _ _).trans_le (hm x)) wt mdl⟩

theorem wilson_match_iff (ℓ : ℝ) (M : ℕ) [NeZero M] {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {b : ℝ} (hb : 2 * faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hf) ≤ b)
    {δ : ℕ → ℝ}
    (hδ : ∀ m, -faithfulOneLoopSlope (FaithfulGaugeCarrier.ofSimpleLieGroup L hf) ≤ δ m) :
    let C := FaithfulGaugeCarrier.ofSimpleLieGroup L hf
    let β := faithfulTwoLoopBetaSchedule C b δ
    WilsonTwoLoopTwoPointMatch L ℓ M (fun m ↦ m) β ↔
      ∃ Λ : ℝ, 0 < Λ ∧ pairTest (sparsePair C ℓ M ε p β)
        (twoLoopMatchWeight (twoLoopRatio4D G L) Λ)
        (twoLoopModelRadial (UVShortDistanceAFAndAnnulus4D.cAFCube L.repDim
          (SimpleLieKillingCasimir4D.killingRatio L)
          (SimpleLieSharpRateAndE8Group4D.simpleLieDim L)) (twoLoopRatio4D G L) Λ) := by
  intro C β
  unfold WilsonTwoLoopTwoPointMatch
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ pair_match_iff L hf ℓ M hε hp hb hδ _ _

open MeasureTheory Set Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D

section AllOrders
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

private lemma excise_product {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    (β : ℝ) {f : (Link4D N → G) → ℝ}
    (hf : Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * f U) (linkHaar4D G N))
    {B : ℝ} (hb : ∀ U, |f U| ≤ B) :
    |ymExpect4D G F.wilsonPlaq β N f - ymExpect4D G F.wilsonPlaq β N (E.indicator f)| ≤
    B * ymExpect4D G F.wilsonPlaq β N (Eᶜ.indicator fun _ ↦ 1) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hz := wilsonPartition4D_pos G hs β N
  let W := fun U : Link4D N → G ↦ wilsonBoltzmann4D F.wilsonPlaq β U
  let μ := linkHaar4D G N
  have split (A : Set (Link4D N → G)) (g : (Link4D N → G) → ℝ) :
      (fun U ↦ W U * A.indicator g U) = A.indicator (fun U ↦ W U * g U) := by
    funext U
    by_cases hu : U ∈ A <;> simp [hu]
  have hi : Integrable (fun U ↦ W U * f U) μ := hf
  have hk : Integrable (fun U ↦ W U * E.indicator f U) μ := by
    rw [split]
    exact hi.indicator hE
  have hi' : Integrable (fun U ↦ W U * Eᶜ.indicator (fun _ ↦ (1:ℝ)) U) μ := by
    rw [split]
    exact (integrable_wB_mul hs β continuous_const).indicator hE.compl
  have h := norm_integral_le_of_norm_le (μ := μ)
    (f := fun U ↦ W U * f U - W U * E.indicator f U) (hi'.const_mul B)
    (Eventually.of_forall fun U ↦ by
      rw [Real.norm_eq_abs]
      have hw : 0 < W U := wilsonBoltzmann4D_pos _ _ _
      by_cases hu : U ∈ E
      · simp [hu]
      · simp only [hu, Set.mem_compl_iff, not_false_eq_true, Set.indicator_of_mem,
          Set.indicator_of_notMem, mul_zero, sub_zero, mul_one, abs_mul, abs_of_pos hw]
        exact (mul_le_mul_of_nonneg_left (hb U) hw.le).trans_eq (mul_comm _ _))
  rw [Real.norm_eq_abs, integral_sub hi hk, integral_const_mul] at h
  unfold ymExpect4D
  rw [← sub_div, abs_div, abs_of_pos hz, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hz.le

private lemma product_bound (β z : ℝ) (n : ℕ) (σ : Fin n → Site4D N) (U : Link4D N → G) :
    |∏ i, faithfulRescaledCubeField F z β N (σ i) U| ≤ (|z| * 2)^n := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  obtain ⟨ht, hp⟩ := abs_wilsonPlaq_le_and_one_pos F
  have hb := abs_plaqCubeCellField_le F.wilsonPlaq ht hp (N := N)
  have hm : |fieldMean F.wilsonPlaq β N (plaqCubeCellField F.wilsonPlaq)| ≤ 1 :=
    (abs_ymExpect4D_le hs β _ continuous_const (hb 0)).trans_eq (ymExpect4D_const hs β 1)
  rw [Finset.abs_prod]
  have hprod : (|z| * 2)^n = ∏ _i : Fin n, |z| * 2 := by simp
  rw [hprod]
  apply Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _)
  intro i _
  unfold faithfulRescaledCubeField aff
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub _ _).trans ((add_le_add (hb (σ i) U) hm).trans (by norm_num))

end AllOrders


/-- A single cap through order four, then two additional log 2 per insertion
in the escape exponent measured against the dyadic box index 2m. -/
def sourceRate (p : ℝ) (n : ℕ) := p + 2 * ((n-4:ℕ) : ℝ) * Real.log 2

def sourceError (ℓ : ℝ) (M : ℕ) (ε p : ℝ) (n m : ℕ) :=
  (|Z F ℓ M m| * 2)^n * cost F M ε (sourceRate p n) m

/-- The original centering and partition function are kept. Only the
numerator of the moment is restricted. -/
def sparseMoment (ℓ : ℝ) (M : ℕ) [NeZero M] (ε p β : ℝ) (n m : ℕ)
    (σ : Fin n → Site4D (box M m)) :=
  ymExpect4D G F.wilsonPlaq β (box M m)
    ((retained F M ε (sourceRate p n) β m).indicator
      fun U ↦ ∏ i, faithfulRescaledCubeField F (Z F ℓ M m) β (box M m) (σ i) U)

def fullMoment (ℓ : ℝ) (M : ℕ) [NeZero M] (β : ℝ) (n m : ℕ)
    (σ : Fin n → Site4D (box M m)) :=
  siteCorrSites F.wilsonPlaq β (box M m)
    (faithfulRescaledCubeField F (Z F ℓ M m) β (box M m)) n σ

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem sourceError_nonneg (ℓ : ℝ) (M : ℕ) (ε p : ℝ) (n m : ℕ) :
    0 ≤ sourceError F ℓ M ε p n m :=
  mul_nonneg (by positivity) (bound_nn _ _ _ _)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem sourceError_summable (ℓ : ℝ) (M : ℕ) (ε : ℝ) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Summable (sourceError F ℓ M ε p n) := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn : (n:ℝ) ≤ 4 + ((n-4:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 4 + (n-4) by omega)
  have hneg : 4 * n * Real.log 2 - 2 * rate (sourceRate p n) < 0 := by
    unfold rate sourceRate
    nlinarith [mul_le_mul_of_nonneg_right hn hlog.le]
  have hs : Summable (fun m ↦ Z F ℓ M m ^ n * cost F M ε (sourceRate p n) m) := by
    simp_rw [scaled_cost]
    exact (Real.summable_exp_nat_mul_iff.mpr hneg).mul_left _
  refine (hs.abs.mul_left ((2:ℝ)^n)).congr ?_
  intro m
  change 2^n * |Z F ℓ M m ^ n * cost F M ε (sourceRate p n) m| = _
  have hnn : 0 ≤ cost F M ε (sourceRate p n) m := bound_nn _ _ _ _
  rw [abs_mul, abs_pow, abs_of_nonneg hnn, sourceError, mul_pow]
  ring

/-- All fixed orders and arbitrary insertion sites, including coincidences. -/
theorem moment_excision (ℓ : ℝ) (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε)
    (p : ℝ) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, slope F * m ≤ β →
      ∀ σ : Fin n → Site4D (box M m),
      |fullMoment F ℓ M β n m σ - sparseMoment F ℓ M ε p β n m σ| ≤
        sourceError F ℓ M ε p n m := by
  filter_upwards [diagonal_escape F M (p := sourceRate p n) hε] with m hm
  intro β hβ σ
  have hE : MeasurableSet (retained F M ε (sourceRate p n) β m) := sparse_meas F ε _ _
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hf : Continuous (fun U ↦ ∏ i, faithfulRescaledCubeField F (Z F ℓ M m) β
      (box M m) (σ i) U) := by
    exact continuous_finsetProd _ fun i _ ↦ continuous_const.mul
      ((continuous_plaqCubeCellField hs (σ i)).sub continuous_const)
  exact (excise_product F hE β (integrable_wB_mul hs β hf)
    (product_bound F β _ n σ)).trans
    (mul_le_mul_of_nonneg_left (hm β hβ) (by positivity))


/-- The midpoint test on a family of moments, with its two derivatives and
uniform support bounds. -/
def midpointTest (ℓ : ℝ) (M : ℕ) [NeZero M]
    (W : ∀ n m, (Fin n → Site4D (box M m)) → ℝ) : Prop :=
  ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R : ℝ}, 0 < δ → 0 < R →
    ∃ (K : ℕ → SpacetimeN k → ℝ) (e : ℕ → ℝ) (C : ℝ) (q : ℕ),
      (∀ m, 0 ≤ e m) ∧ Tendsto e atTop (𝓝 0) ∧ 0 ≤ C ∧
      (∀ m (Q : Matrix.orthogonalGroup (Fin 4) ℝ) x, K m (o4EquivN k Q x) = K m x) ∧
      (∀ m y, y ∈ offDiagOpenShell4D k (δ / 2) → ContDiffAt ℝ (2 : ℕ) (K m) y) ∧
      ∀ᶠ m : ℕ in atTop,
        let a := twoLoopSpacing ℓ M m
        (∀ y ∈ offDiagShell4D k δ, (∀ i, euclidNormSq4 (y i) ≤ R ^ 2) →
          |K m y| ≤ C * (1 + |Real.log a|) ^ q ∧
          ‖fderiv ℝ (K m) y‖ ≤ C * (1 + |Real.log a|) ^ q ∧
          ‖fderiv ℝ (fderiv ℝ (K m)) y‖ ≤ C * (1 + |Real.log a|) ^ q) ∧
        (∀ t : Fin k → Fin 4 → ℤ,
          gridMidpointN a k t ∈ offDiagShell4D k δ →
          (∀ i, euclidNormSq4 (gridMidpointN a k t i) ≤ R ^ 2) →
          |W k m (fun i ↦ idxSite (box M m) (t i)) - K m (gridMidpointN a k t)| ≤ e m)

private lemma midpoint_transfer {ℓ : ℝ} {M : ℕ} [NeZero M]
    {A B : ∀ n m, (Fin n → Site4D (box M m)) → ℝ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ n m, 0 ≤ f n m) (hs : ∀ n, Summable (f n))
    (hd : ∀ n, ∀ᶠ m in atTop, ∀ σ, |A n m σ - B n m σ| ≤ f n m) :
    midpointTest ℓ M A → midpointTest ℓ M B := by
  intro h n hn δ R hδ hR
  obtain ⟨K,e,C,q,he,he0,hC,hK,hK',hm⟩ := h hn hδ hR
  refine ⟨K,fun m ↦ e m + f n m,C,q,fun m ↦ add_nonneg (he m) (hf n m),?_,hC,hK,hK',?_⟩
  · simpa only [add_zero] using he0.add (hs n).tendsto_atTop_zero
  filter_upwards [hm, hd n] with m h₁ h₂
  refine ⟨h₁.1,?_⟩
  intro t ht hr
  rw [add_comm (e m)]
  refine (abs_sub_le _ (A n m (fun i ↦ idxSite (box M m) (t i))) _).trans
    (add_le_add ?_ (h₁.2 t ht hr))
  rw [abs_sub_comm]
  exact h₂ _

/-- The same invariant kernels, differentiability and derivative constants
work in both directions. Only the midpoint tolerance changes. -/
theorem midpoint_iff (ℓ : ℝ) (M : ℕ) [NeZero M] {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    {b : ℝ} (hb : 2 * faithfulOneLoopSlope F ≤ b)
    {δ : ℕ → ℝ} (hδ : ∀ m, -faithfulOneLoopSlope F ≤ δ m) :
    let β := faithfulTwoLoopBetaSchedule F b δ
    TestFreeOffDiagMidpointHyp F ℓ M (fun m ↦ m) β ↔
      midpointTest ℓ M (fun n m ↦ sparseMoment F ℓ M ε p (β m) n m) := by
  intro β
  let A := fun n m ↦ fullMoment F ℓ M (β m) n m
  let B := fun n m ↦ sparseMoment F ℓ M ε p (β m) n m
  let f := sourceError F ℓ M ε p
  have hd : ∀ n, ∀ᶠ m in atTop, ∀ σ, |A n m σ - B n m σ| ≤ f n m := by
    intro n
    filter_upwards [moment_excision F ℓ M hε p n] with m hm
    exact hm (β m) (schedule_floor F hb hδ m)
  have hs := sourceError_summable F ℓ M ε hp
  have hn := sourceError_nonneg F ℓ M ε p
  change midpointTest ℓ M A ↔ midpointTest ℓ M B
  exact ⟨midpoint_transfer hn hs hd, midpoint_transfer hn hs fun n ↦
    (hd n).mono fun _ hm σ ↦ (abs_sub_comm _ _).trans_le (hm σ)⟩


open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D

section Annulus

def seats (r : ℕ) := 6 * (2*r+1)^4

/-- Counting all subsets instead of ordered tuples avoids a factor log r per
rough plaquette when k grows with the volume of the ball. -/
theorem witness_powerset (N : Fin 4 → ℕ) [∀ a, NeZero (N a)] (r k : ℕ) :
    (witnesses N r k).card ≤ Fintype.card (Site4D N) * 2^seats r := by
  classical
  unfold witnesses
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _z : Site4D N, 2^seats r := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [Finset.card_powersetCard]
      refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
      rw [localPlaqs, Finset.card_product, Finset.card_univ, card_orientedPlanes4D, mul_comm]
      exact Nat.mul_le_mul_left _ (card_siteInfBall_le N r z)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The Wilson union estimate with the powerset count, for every radius. -/
theorem escape_powerset {N : Fin 4 → ℕ} [∀ a, NeZero (N a)]
    (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {ε β : ℝ} (hε : 0 < ε) (hβ : slrpPeierlsBetaMin d ε 1 ≤ β) (r k : ℕ) :
    escape F ε β r k N ≤
      (Fintype.card (Site4D N) : ℝ) * 2^seats r * Real.exp (-(ε/48 * β * k)) := by
  classical
  have hb : ((witnesses N r k).card : ℝ) ≤
      (Fintype.card (Site4D N) : ℝ) * 2^seats r * 1^k := by
    rw [one_pow, mul_one]
    exact_mod_cast witness_powerset N r k
  have hh := peierls_plaqAnimal_and_summedCluster_exp_le_evenBox.2.2.1 F n hN
    hε (le_refl (1:ℝ)) (M_0 := (Fintype.card (Site4D N) : ℝ) * 2^seats r)
    (by positivity) hβ (witnesses N r k) hb
    (fun S hS ↦ (witness_size r k S hS).ge)
  refine le_trans ?_ hh
  unfold escape ymExpect4D
  refine div_le_div_of_nonneg_right ?_
    (wilsonPartition4D_pos G (continuous_charPlaq G F.rep) β N).le
  have hw : Integrable (wilsonBoltzmann4D F.wilsonPlaq β) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      (continuous_wilsonBoltzmann4D G (continuous_charPlaq G F.rep) β)
  have hi (E : Set (Link4D N → G)) (hE : MeasurableSet E) :
      Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * E.indicator (fun _ ↦ (1:ℝ)) U)
        (linkHaar4D G N) := by
    have he : (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * E.indicator (fun _ ↦ (1:ℝ)) U) =
        E.indicator (wilsonBoltzmann4D F.wilsonPlaq β) := by
      funext U; by_cases h : U ∈ E <;> simp [h]
    rw [he]
    exact hw.indicator hE
  refine integral_mono (hi _ (sparse_meas F ε r k).compl) ?_ ?_
  · simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ fun S _ ↦ hi _ (rough_meas F ε S)
  · intro U
    apply mul_le_mul_of_nonneg_left _ (wilsonBoltzmann4D_pos _ _ _).le
    have ht (S : Finset (Plaquette4D N)) :
        0 ≤ (roughPlaqAnimalEvent4D F ε S).indicator (fun _ ↦ (1:ℝ)) U :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    by_cases h : U ∈ (sparse F ε r k N)ᶜ
    · rw [Set.indicator_of_mem h]
      unfold sparse at h
      rw [compl_compl] at h
      obtain ⟨S,hS,hU⟩ := Set.mem_iUnion₂.mp h
      exact (Set.indicator_of_mem hU (fun _ ↦ (1:ℝ))).symm.le.trans
        (Finset.single_le_sum (fun T _ ↦ ht T) hS)
    · rw [Set.indicator_of_notMem h]
      exact Finset.sum_nonneg fun S _ ↦ ht S

/-- The cost of the insertion is t in logarithmic units. -/
def ballCap (ε p t : ℝ) (m r : ℕ) :=
  ⌈((8 * Real.log 2 + p) * m + seats r * Real.log 2 + t) /
    (ε/48 * (slope F * m))⌉₊

/-- Uniform in both the radius and the logarithmic size of the observable. -/
theorem weighted_escape (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, slope F * m ≤ β → ∀ (r : ℕ) (t : ℝ),
      Real.exp t * escape F ε β r (ballCap F ε p t m r) (box M m) ≤
        (2*(M:ℝ))^4 * Real.exp (-(p*m)) := by
  filter_upwards [eventually_ge_atTop 1, (grows (slope_pos F)).eventually
    (eventually_ge_atTop (slrpPeierlsBetaMin d ε 1))] with m hm hb
  intro β hβ r t
  let k := ballCap F ε p t m r
  have hside : ∀ μ, box M m μ = 2 * (2^(m+m) * M) := by
    intro μ
    simp [box, cube4, twoLoopTorusSide, dyadicConfBase, pow_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (escape_powerset F (fun _ ↦ 2^(m+m)*M) hside hε
    (hb.trans hβ) r k) (Real.exp_pos t).le).trans ?_
  have hc : (Fintype.card (Site4D (box M m)) : ℝ) =
      (2*(M:ℝ))^4 * Real.exp (8 * (m:ℝ) * Real.log 2) := by
    have he : Fintype.card (Site4D (box M m)) = (2 * (2^(m+m) * M))^4 := by simp [hside]
    rw [he, mul_assoc (8:ℝ) (m:ℝ), show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    push_cast
    rw [pow_add]
    ring
  have hx : (2:ℝ)^seats r = Real.exp ((seats r:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hs := slope_pos F
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hk : (8 * Real.log 2 + p) * m + seats r * Real.log 2 + t ≤
      ε/48 * (slope F * m) * k := by
    rw [mul_comm (ε/48 * _)]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ
    (show 0 ≤ ε/48 by positivity)) (Nat.cast_nonneg (α := ℝ) k)
  rw [hc, hx, mul_comm (Real.exp t)]
  simp only [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith

def annulusIntegrand (M : ℕ) [NeZero M] (β c : ℝ) (R : ℕ) (U : Link4D (cube4 M) → G) :=
  Real.exp (c * (R:ℝ)^4 * |annulusCondCentred G F.wilsonPlaq β M R
    (plaqCubeCellField F.wilsonPlaq) 0 U|)

theorem annulus_integrand_bound (M : ℕ) [NeZero M] (β : ℝ) {c : ℝ} (hc : 0 ≤ c)
    {R : ℕ} (hR : 1 ≤ R) (U : Link4D (cube4 M) → G) :
    |annulusIntegrand F M β c R U| ≤ Real.exp (2 * c * (R:ℝ)^4) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hφ := continuous_plaqCubeCellField hs (N := cube4 M) 0
  have hb := abs_wilsonPlaq_le_and_one_pos F
  have hsup := ((siteZeroSupNorm_laws (plaqCubeCellField F.wilsonPlaq) hφ).2.2 1).mp
    (abs_plaqCubeCellField_le _ hb.1 hb.2 0)
  have h := annulusCondCentred_abs_le_two_mul_supNorm hs β hR
    (plaqCubeCellField F.wilsonPlaq) hφ U
  unfold annulusIntegrand
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  rw [show 2 * c * (R:ℝ)^4 = c * (R:ℝ)^4 * 2 by ring]
  exact mul_le_mul_of_nonneg_left (h.trans (by linarith)) (by positivity)

def annulusWeight (M : ℕ) [NeZero M] (β c ε₀ : ℝ) (R : ℕ) :=
  (spanningCutSetGoodEvent4D F ε₀ M R).indicator (annulusIntegrand F M β c R)

/-- The weighted tail in the annulus clause, simultaneously for every R ≥ 1.
The retained numerator keeps the original conditional means and partition
function. The Wilson coupling and the radius may both vary with the rung. -/
theorem annulus_excision (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, slope F * m ≤ β →
      ∀ (c : ℝ), 0 ≤ c → ∀ (ε₀ : ℝ) (R : ℕ), 1 ≤ R →
        let L := twoLoopTorusSide M (fun j ↦ j) m
        let W := annulusWeight F L β c ε₀ R
        let k := ballCap F ε p (2*c*(R:ℝ)^4) m (2*R)
        |ymExpect4D G F.wilsonPlaq β (box M m) W -
          ymExpect4D G F.wilsonPlaq β (box M m)
            ((sparse F ε (2*R) k (box M m)).indicator W)| ≤
          (2*(M:ℝ))^4 * Real.exp (-(p*m)) := by
  filter_upwards [weighted_escape F M hε p] with m hm
  intro β hβ c hc ε₀ R hR L W k
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hcut := (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell
    F ε₀ (M := L) (R := R)).2.1
  have ha : Continuous (annulusIntegrand F L β c R) :=
    (continuous_const.mul (continuous_annulusCondCentred G hs β (R := R)
      (continuous_plaqCubeCellField hs) 0).abs).rexp
  have hi : Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * W U)
      (linkHaar4D G (box M m)) := by
    convert (integrable_wB_mul hs β ha).indicator hcut using 1
    funext U
    unfold W annulusWeight
    by_cases h : U ∈ spanningCutSetGoodEvent4D F ε₀ L R <;> simp [h]
  have hb : ∀ U, |W U| ≤ Real.exp (2*c*(R:ℝ)^4) := by
    intro U
    unfold W annulusWeight
    by_cases h : U ∈ spanningCutSetGoodEvent4D F ε₀ L R
    · rw [Set.indicator_of_mem h]
      exact annulus_integrand_bound F L β hc hR U
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact (Real.exp_pos _).le
  exact (excise_product F (sparse_meas F ε (2*R) k) β hi hb).trans (hm β hβ _ _)

end Annulus

end
end Aperanton.SparseWilsonCubeCorrelators4D
