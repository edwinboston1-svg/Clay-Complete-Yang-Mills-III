/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.TheVarianceSharedByWilsonArcsAtOneFixedCut4D

/-!
# Second-cut variation in the signed Wilson tail

Let D and d be the shifts of the two-cut and first-cut densities at
doubling, r = 1 + d and a the defect. Apply the energy inequality to
the doubled row of the Wilson slab. This controls the six-arc integral
at each first cut. The conditional second moment of 1 + D is at most
r exp(a/2). Integrating with weight 1/r gives

    E[(D − d)² / r] ≤ exp(a/2) − 1.

Write the tail of root 2785 as P − D Y, including the original common
multiplier in both P and Y. For any continuous function c of the first
cut set z = Y − c. Keep the whole favorable part of (D − d) z in the
signed mean. The remaining positive contribution has square at most

    (exp(a/2) − 1) E[1_{(D − d) z < 0} r z²].

The last theorem carries both terms into the curvature estimate.
-/

namespace Aperanton.WilsonSecondCut

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D Aperanton.LayerReflectionForm4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SlabTwoSliceReduction4D Aperanton.WilsonPinnedArcs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.OnePinnedSliceAndTheWilsonVacuumFraction4D
  (energy evolve energy_square)
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
  (cuts tilt tilt_cont integral_cuts circle circle_pos closed_square)
open Aperanton.TraceRung (slice4 kernel_box_facts)
open Aperanton.WilsonCutVariance Aperanton.WilsonCutRows
open private ratio periods lifted row_integral from
  Aperanton.TheVarianceSharedByWilsonArcsAtOneFixedCut4D
open private read delta_cont from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D

noncomputable section
set_option autoImplicit false
local notation "G" => SU2Group
local notation "W" => su2GaugeCarrier
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D G χ
local notation "E" => ymExpect4D G χ
variable (N : ℕ) [NeZero N]
local notation "M" => slice4 N
local notation "H" => (2 * N)
local notation "L" => (2 * H)
local notation "P" => cons4 H M
local notation "Ω" => (Link4D P → G)
local notation "Ξ" => (Link3D M → G)
local notation "μ" => sliceHaar3D G M
local notation "i₀" => (N - 1)
local notation "i₁" => (i₀ + i₀ + 1)
local notation "slabs" => (fun b : ℝ ↦ wilsonSlab W b M)
local notation "Z" => (fun b : ℝ ↦ circle W b M)

local notation "i₂" => (3 * i₀ + 2)

/-- Density of the first cut in the long circle relative to the short one. -/
def massRatio (t : ℝ) (x : Ξ) := 1 + shift N t x

theorem ratio_pos (t : ℝ) (x : Ξ) : 0 < massRatio N t x := by
  rw [massRatio, shift, add_comm 1, sub_add_cancel]
  exact mul_pos (div_pos (circle_pos W t M H) (circle_pos W t M L))
    (div_pos (row_pos N t i₁ x) (row_pos N t i₀ x))

theorem ratio_cont (t : ℝ) : Continuous (massRatio N t) :=
  continuous_const.add (shift_cont N t)

private theorem joined_energy {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {w j : X → X → ℝ}
    (hw : Continuous (Function.uncurry w)) (hj : Continuous (Function.uncurry j))
    (hs : ∀ y z, w y z = w z y) (x : X) :
    energy ν (joinSlabs ν j w x) ^ 2 ≤ mass ν (joinSlabs ν w w) * energy ν (j x) ^ 2 := by
  have hf : Continuous (j x) := hj.comp (continuous_const.prodMk continuous_id)
  have h := energy_square ν hw hs hf
  have hg : evolve ν w (j x) = joinSlabs ν j w x := by
    funext y
    unfold evolve joinSlabs
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [hs y z, mul_comm]
  rw [hg] at h
  exact h

/-- Evolving a doubled row once more controls the six-arc integral
at each prescribed value of the first cut. -/
theorem six_arcs (t : ℝ) (x : Ξ) :
    row N t i₂ x ^ 2 ≤ Z t L * row N t i₁ x ^ 2 := by
  have hc := wilsonLayer_continuous W t M
  have hb : Continuous (Function.uncurry (slabs t i₀)) := continuous_slab μ hc i₀
  have hj : Continuous (Function.uncurry (slabs t i₁)) := continuous_slab μ hc i₁
  have hs (z y : Ξ) : slabs t i₀ z y = slabs t i₀ y z :=
    slab_symm μ hc (wilsonLayer_symm W t M) i₀ z y
  have h := joined_energy μ hb hj hs x
  have hw : mass μ (slabs t i₁) = Z t L := (closed_square W t M i₁ L (periods N).2).symm
  have he : joinSlabs μ (slabs t i₁) (slabs t i₀) = slabs t i₂ := by
    have hj' : joinSlabs μ (slabs t i₁) (slabs t i₀) = slabs t (i₁ + i₀ + 1) :=
      join_slab μ hc i₁ i₀
    rw [hj', show i₁ + i₀ + 1 = i₂ by omega]
  have hk : joinSlabs μ (slabs t i₀) (slabs t i₀) = slabs t i₁ := join_slab μ hc i₀ i₀
  rw [he, hk, hw] at h
  exact h

/-- The conditional second moment of the joint likelihood ratio. -/
def moment (t : ℝ) (x : Ξ) :=
  (Z t H / Z t L) ^ 2 * row N t i₂ x / row N t i₀ x

theorem moment_le {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) (x : Ξ) :
    moment N t x ≤ massRatio N t x * Real.exp (a / 2) := by
  have hp := circle_pos W t M H
  have hq := circle_pos W t M L
  have hr := row_pos N t i₀ x
  have hm := six_arcs N t x
  have hh := ratio_pos N t x
  apply le_of_sq_le_sq _ (mul_nonneg hh.le (Real.exp_pos _).le)
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves, ← ratio N ht he,
    massRatio, shift, add_comm 1, sub_add_cancel, moment]
  field_simp
  nlinarith only [hm]

theorem moment_cont (t : ℝ) : Continuous (moment N t) :=
  (continuous_const.mul (row_cont N t i₂)).div (row_cont N t i₀)
    (fun x ↦ (row_pos N t i₀ x).ne')

/-- Integrate with an arbitrary test of the first cut. No estimate
of either partition function separately is made. -/
theorem second_marginal (t : ℝ) {g : Ξ → ℝ} (hg : Continuous g) :
    E t P (fun U ↦ (1 + delta N t U) ^ 2 * g (leftCut N U)) =
      E t P (fun U ↦ moment N t (leftCut N U) * g (leftCut N U)) := by
  let z := Z t H / Z t L
  let k :=
    Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D.tilt W t M i₀ H
  have hk : Continuous k := tilt_cont W t M i₀ H
  have e : (fun U : Ω ↦ (1 + delta N t U) ^ 2 * g (leftCut N U)) =
      fun U ↦ k (cuts M i₀ H U) ^ 2 * g (cuts M i₀ H U).1 := by
    funext U
    change (1 + (k (cuts M i₀ H U) - 1)) ^ 2 * _ = _
    rw [add_comm 1, sub_add_cancel]
    rfl
  rw [e]
  refine (integral_cuts W t M i₀ H (periods N).1
    (F := fun p ↦ k p ^ 2 * g p.1) ((hk.pow 2).mul (hg.comp continuous_fst))).trans ?_
  refine Eq.trans ?_ (row_integral N t i₀ H (periods N).1
    (g := fun x ↦ moment N t x * g x) ((moment_cont N t).mul hg)).symm
  have he (p : Ξ × Ξ) : slabs t i₀ p.1 p.2 ^ 2 * (k p ^ 2 * g p.1) =
      slabs t i₂ p.1 p.2 ^ 2 * (z ^ 2 * g p.1) := by
    have hp : 0 < slabs t i₀ p.1 p.2 :=
      slab_pos μ (wilsonLayer_continuous W t M) (wilsonLayer_pos W t M) i₀ _ _
    change _ * ((z * (slabs t i₂ p.1 p.2 / slabs t i₀ p.1 p.2)) ^ 2 * _) = _
    field_simp
  have hc : Continuous (Function.uncurry (slabs t i₂)) :=
    continuous_slab μ (wilsonLayer_continuous W t M) i₂
  have hi : Integrable (fun p : Ξ × Ξ ↦ slabs t i₂ p.1 p.2 ^ 2 * (z ^ 2 * g p.1))
      ((μ).prod μ) := integrable_of_continuous_compact _
    ((hc.pow 2).mul (continuous_const.mul (hg.comp continuous_fst)))
  change (∫ p : Ξ × Ξ, slabs t i₀ p.1 p.2 ^ 2 * (k p ^ 2 * g p.1) ∂(μ).prod μ) / _ = _
  simp_rw [he]
  rw [integral_prod _ hi]
  simp_rw [integral_mul_const]
  refine congrArg (· / Z t H) (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
  change row N t i₂ x * (z ^ 2 * g x) = row N t i₀ x * (moment N t x * g x)
  have hr := row_pos N t i₀ x
  change _ = _ * (z ^ 2 * row N t i₂ x / row N t i₀ x * g x)
  field_simp

def changeAtSecond (t : ℝ) (U : Ω) := delta N t U - shift N t (leftCut N U)

theorem change_cont (t : ℝ) : Continuous (changeAtSecond N t) :=
  (delta_cont N t).sub (lifted N (shift_cont N t))

theorem change_orthogonal (t : ℝ) {g : Ξ → ℝ} (hg : Continuous g) :
    E t P (fun U ↦ changeAtSecond N t U * g (leftCut N U)) = 0 := by
  simp_rw [changeAtSecond, sub_mul]
  have hs := continuous_charPlaq G su2FundRep
  have hc := lifted N hg
  rw [ymExpect4D_sub G hs t P (F := fun U ↦ delta N t U * g (leftCut N U))
    (F' := fun U ↦ shift N t (leftCut N U) * g (leftCut N U)) ((delta_cont N t).mul hc)
    ((lifted N (shift_cont N t)).mul hc), marginal N t hg, sub_self]

/-- Normalize by the actual marginal density before averaging.
The estimate stays finite even for arbitrarily small positive densities. -/
theorem normalized_change {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) :
    E t P (fun U ↦ changeAtSecond N t U ^ 2 / massRatio N t (leftCut N U)) ≤
      Real.exp (a / 2) - 1 := by
  let g := fun x ↦ (massRatio N t x)⁻¹
  have hg : Continuous g := (ratio_cont N t).inv₀ fun x ↦ (ratio_pos N t x).ne'
  let d : C(Ω, ℝ) := ⟨delta N t, delta_cont N t⟩
  let j : C(Ω, ℝ) := ⟨fun U ↦ shift N t (leftCut N U), lifted N (shift_cont N t)⟩
  let f : C(Ω, ℝ) := ⟨fun U ↦ (1 + delta N t U) ^ 2 * g (leftCut N U),
    ((continuous_const.add (delta_cont N t)).pow 2).mul (lifted N hg)⟩
  have hd : read N t H d = 0 := delta_mean N t
  have hj : read N t H j = 0 := shift_mean N t
  have hs := continuous_charPlaq G su2FundRep
  have ho : read N t H 1 = 1 := ymExpect4D_const G hs t P 1
  have hf : read N t H f ≤ Real.exp (a / 2) := by
    refine (second_marginal N t hg).trans_le ?_
    refine le_trans ?_ (ymExpect4D_const G hs t P (Real.exp (a / 2))).le
    apply ymExpect4D_mono G hs t P ((lifted N (moment_cont N t)).mul (lifted N hg))
      continuous_const
    intro U
    change moment N t (leftCut N U) * (massRatio N t (leftCut N U))⁻¹ ≤ _
    rw [← div_eq_mul_inv, div_le_iff₀' (ratio_pos N t _)]
    exact moment_le N ht he _
  have hpt (U : Ω) : changeAtSecond N t U ^ 2 / massRatio N t (leftCut N U) =
      (f - (2 : ℝ) • d + j - 1) U := by
    let x := leftCut N U
    have hp := ratio_pos N t x
    change (delta N t U - shift N t x) ^ 2 / massRatio N t x =
      (1 + delta N t U) ^ 2 * (massRatio N t x)⁻¹ - 2 * delta N t U + shift N t x - 1
    unfold massRatio at hp ⊢
    field_simp
    ring
  simp_rw [hpt]
  change read N t H (f - (2 : ℝ) • d + j - 1) ≤ _
  rw [map_sub, map_add, map_sub, map_smul, hd, hj, ho, smul_eq_mul, mul_zero,
    sub_zero, add_zero]
  exact sub_le_sub hf le_rfl

/-- Only opposite signs contribute to the upper estimate. -/
def adverse (t : ℝ) (z : Ω → ℝ) (U : Ω) :=
  max (-(changeAtSecond N t U * z U)) 0

def penalty (t : ℝ) (z : Ω → ℝ) :=
  {U : Ω | changeAtSecond N t U * z U < 0}.indicator
    (fun U ↦ massRatio N t (leftCut N U) * z U ^ 2)

private theorem adverse_cont (t : ℝ) {z : Ω → ℝ} (hz : Continuous z) :
    Continuous (adverse N t z) :=
  (((change_cont N t).mul hz).neg).max continuous_const

private theorem young {r : ℝ} (hr : 0 < r) (b z k : ℝ) :
    2 * k * max (-(b * z)) 0 ≤ b ^ 2 / r +
      k ^ 2 * (if b * z < 0 then r * z ^ 2 else 0) := by
  by_cases h : b * z < 0
  · rw [ite_eq_left h, max_eq_left (neg_nonneg.mpr h.le), ← sub_le_iff_le_add, le_div_iff₀ hr]
    linarith only [sq_nonneg (b + k * r * z)]
  · rw [ite_eq_right h, max_eq_right (neg_nonpos.mpr (not_lt.mp h)), mul_zero, mul_zero, add_zero]
    exact div_nonneg (sq_nonneg _) hr.le

private theorem adverse_estimate (t k : ℝ) {z : Ω → ℝ} (hz : Continuous z) :
    2 * k * E t P (adverse N t z) ≤
      E t P (fun U ↦ changeAtSecond N t U ^ 2 / massRatio N t (leftCut N U)) +
      k ^ 2 * E t P (penalty N t z) := by
  have hc := continuous_charPlaq G su2FundRep
  let w : Ω → ℝ := wilsonBoltzmann4D χ t
  have hw : Continuous w := continuous_wilsonBoltzmann4D G hc t
  have hr := lifted N (ratio_cont N t)
  have hd := change_cont N t
  have hi : Integrable (fun U ↦ w U * penalty N t z U) (linkHaar4D G P) := by
    have hm : MeasurableSet {U : Ω | changeAtSecond N t U * z U < 0} :=
      isOpen_lt (hd.mul hz) continuous_const |>.measurableSet
    have h : Integrable (fun U ↦ w U * (massRatio N t (leftCut N U) * z U ^ 2))
        (linkHaar4D G P) :=
      integrable_continuous_linkHaar4D G (hw.mul (hr.mul (hz.pow 2)))
    refine (h.indicator hm).congr (Filter.Eventually.of_forall fun U ↦ ?_)
    exact Set.indicator_mul_right _ w (fun V ↦ massRatio N t (leftCut N V) * z V ^ 2)
  have hj : Integrable (fun U ↦ w U * (changeAtSecond N t U ^ 2 /
      massRatio N t (leftCut N U))) (linkHaar4D G P) :=
    integrable_continuous_linkHaar4D G (hw.mul ((hd.pow 2).div hr
      fun U ↦ (ratio_pos N t (leftCut N U)).ne'))
  have hl : Integrable (fun U ↦ 2 * k * (w U * adverse N t z U)) (linkHaar4D G P) :=
    (integrable_continuous_linkHaar4D G (hw.mul (adverse_cont N t hz))).const_mul _
  unfold ymExpect4D
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (wilsonPartition4D_pos G hc t P).le
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hj (hi.const_mul (k ^ 2))]
  refine integral_mono hl (hj.add (hi.const_mul (k ^ 2))) fun U ↦ ?_
  change 2 * k * (w U * adverse N t z U) ≤ w U * _ + k ^ 2 * (w U * penalty N t z U)
  rw [mul_left_comm, mul_left_comm (k ^ 2), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (wilsonBoltzmann4D_pos χ t U).le
  simpa only [adverse, penalty, Set.indicator, Set.mem_ofPred_eq] using
    young (ratio_pos N t (leftCut N U)) (changeAtSecond N t U) (z U) k

private theorem optimize {c b p : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (h : ∀ k : ℝ, 2 * k * b ≤ c + k ^ 2 * p) : b ^ 2 ≤ c * p := by
  rcases hb.eq_or_lt with h₀|h₀
  · rw [← h₀, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hc.le hp
  have hh := h (c / b)
  field_simp at hh
  nlinarith only [hh, hc, h₀]

/-- A signed covariance estimate. Even arbitrarily large variations
with the favorable sign carry zero cost in the square on the right. -/
theorem adverse_sq {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) (ha : 0 < a)
    {z : Ω → ℝ} (hz : Continuous z) :
    E t P (adverse N t z) ^ 2 ≤ (Real.exp (a / 2) - 1) * E t P (penalty N t z) := by
  have hs := continuous_charPlaq G su2FundRep
  have hc : 0 < Real.exp (a / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos ha))
  have hb : 0 ≤ E t P (adverse N t z) := ymExpect4D_nonneg G hs t P (fun U ↦ le_max_right _ _)
  have hp : 0 ≤ E t P (penalty N t z) := ymExpect4D_nonneg G hs t P
    (Set.indicator_nonneg fun U _ ↦ mul_nonneg (ratio_pos N t _).le (sq_nonneg _))
  exact optimize hc hb hp fun k ↦ (adverse_estimate N t k hz).trans
    (add_le_add (normalized_change N ht he) le_rfl)

open Aperanton.WilsonArcBalance (portion charge combined surplus)
open private portion_cont from Aperanton.TheConditionalVarianceInsideTheSignedWilsonArcExcess4D
open private energy_cont charge_ct from
  Aperanton.CancellationOfTheFourArcSquareAgainstThePinnedWilsonContact4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.WilsonSmallSlope (factor)
local notation "ø" => (fun _ : Ξ ↦ (0 : ℝ))

/-- The conditional mean square and variance keep the same multiplier
through the second cut. -/
def responseTerm (t a u m : ℝ) (U : Ω) :=
  (1 - portion N t ø 0 u a U) *
    (charge N t ø 0 u U - (u * m + shareRow N t a u m (leftCut N U)))

theorem response_eq (t a u m : ℝ) (U : Ω) :
    responseTerm N t a u m U = (1 - portion N t ø 0 u a U) *
      (u * (reading N t U ^ 2 + fluctuation N t U - m) -
        shareRow N t a u m (leftCut N U)) := by
  unfold responseTerm charge
  rw [contact_eq]
  ring

private theorem response_ct {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) (ha : 0 < a)
    (ha' : a ≤ 1 / 80) (u m : ℝ) : Continuous (responseTerm N t a u m) :=
  (continuous_const.sub (portion_cont N t u ha)).mul
    ((charge_ct N t (h := ø) continuous_const 0 u).sub
      (continuous_const.add (lifted N (shareRow_cont N ht he ha ha' u m))))

def signal (t a u : ℝ) (U : Ω) :=
  (1 - portion N t ø 0 u a U) * (u * WilsonArcBalance.energy N t ø U)

def difference (t a u m : ℝ) (c : Ξ → ℝ) (U : Ω) :=
  responseTerm N t a u m U - c (leftCut N U)

/-- Keep the favorable contribution in full and keep its sign. -/
def retained (t a u m : ℝ) (c : Ξ → ℝ) (U : Ω) :=
  signal N t a u U - shift N t (leftCut N U) * responseTerm N t a u m U -
    max (changeAtSecond N t U * difference N t a u m c U) 0

private theorem retained_ct {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) (ha : 0 < a)
    (ha' : a ≤ 1 / 80) (u m : ℝ) {c : Ξ → ℝ} (hc : Continuous c) :
    Continuous (retained N t a u m c) := by
  have hr := response_ct N ht he ha ha' u m
  have hp : Continuous (signal N t a u) := (continuous_const.sub (portion_cont N t u ha)).mul
    (continuous_const.mul (energy_cont N t (h := ø) continuous_const))
  exact (hp.sub ((lifted N (shift_cont N t)).mul hr)).sub
    (((change_cont N t).mul (hr.sub (lifted N hc))).max continuous_const)

theorem tail_mean {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) (ha : 0 < a)
    (ha' : a ≤ 1 / 80) (u m : ℝ) {c : Ξ → ℝ} (hc : Continuous c) :
    E t P (tail N t a u m) = E t P (retained N t a u m c) +
      E t P (adverse N t (difference N t a u m c)) := by
  let z := difference N t a u m c
  have hz : Continuous z := (response_ct N ht he ha ha' u m).sub (lifted N hc)
  have hr := retained_ct N ht he ha ha' u m hc
  have hb := adverse_cont N t hz
  have hq : Continuous (fun U ↦ changeAtSecond N t U * c (leftCut N U)) :=
    (change_cont N t).mul (lifted N hc)
  have e : tail N t a u m = fun U ↦
      (retained N t a u m c U + adverse N t z U) - changeAtSecond N t U * c (leftCut N U) := by
    funext U
    have hh : ∀ x : ℝ, max (-x) 0 = max x 0 - x := by
      intro x
      rcases le_total 0 x with h|h
      · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, sub_self]
      · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, zero_sub]
    dsimp only [retained, adverse, z]
    rw [hh]
    unfold tail WilsonArcBalance.excess recovered difference signal responseTerm changeAtSecond
    ring
  have hs := continuous_charPlaq G su2FundRep
  rw [e, ymExpect4D_sub G hs t P
      (F := fun U ↦ retained N t a u m c U + adverse N t z U)
      (F' := fun U ↦ changeAtSecond N t U * c (leftCut N U)) (hr.add hb) hq,
    change_orthogonal N t hc, sub_zero, ymExpect4D_add G hs t P hr hb]

/-- Direct bound for the signed mean in root 2785. The term under the
square root integrates only where the two changes have opposite signs.
The first cut may be centered by any continuous observable. -/
theorem signed_tail {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a) (ha : 0 < a)
    (ha' : a ≤ 1 / 80) (u m : ℝ) {c : Ξ → ℝ} (hc : Continuous c) :
    E t P (tail N t a u m) ≤ E t P (retained N t a u m c) +
      Real.sqrt ((Real.exp (a / 2) - 1) * E t P (penalty N t (difference N t a u m c))) := by
  have hz : Continuous (difference N t a u m c) :=
    (response_ct N ht he ha ha' u m).sub (lifted N hc)
  rw [tail_mean N ht he ha ha' u m hc]
  exact add_le_add le_rfl (Real.le_sqrt_of_sq_le (adverse_sq N ht he ha hz))

/-- The original pin and both reflection terms are carried through
the estimate for the second cut. -/
theorem weighted_second_cut (hn : 4 ≤ N) {t a : ℝ} (ht : 0 < t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80)
    (seq : ℕ → ℝ) {B : Fin 4 → ℕ} [∀ i, NeZero (B i)] {r : ℕ} (e : scaleBox4D r B = P) :
    let u := factor a * a / t ^ 2
    ∃ m : ℝ, reserve N t ≤ m ∧ (∀ x, m ≤ base N t x) ∧
    ∀ c : Ξ → ℝ, Continuous c →
      factor a * (weightedShift N t + slope N t ^ 2 / 2 +
          (overlap N t + surplus N t ø) / t ^ 2) +
        2 * captured seq t B r e (combined N t ø 0 u a) / a ≤
      10 + 4 * (E t P (retained N t a u m c) +
        Real.sqrt ((Real.exp (a / 2) - 1) * E t P (penalty N t (difference N t a u m c)))) / a := by
  intro u
  obtain ⟨x, hx, hm, hw⟩ := weighted_rows N hn ht he ha ha' seq e
  refine ⟨base N t x, hx, hm, fun c hc ↦ hw.trans ?_⟩
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (signed_tail N ht.le he ha ha' u _ hc) (by norm_num)) ha.le)

end
end Aperanton.WilsonSecondCut
