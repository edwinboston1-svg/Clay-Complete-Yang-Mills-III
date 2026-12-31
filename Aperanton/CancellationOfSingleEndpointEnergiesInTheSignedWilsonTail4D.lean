/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.SignedSecondCutVariationOfTheInteractingWilsonTail4D

/-!
# The mean square paid by the two Wilson reflections

Apply the full-circle surplus in root 2785 at the diagonal endpoint
field h(x) = f(x,x)/2. Here f is the conditional mean of the centered
arc. On the short circle this pays exactly the expectation of

    (1 + D) Γ,    Γ = u (f² − (f − h(x) − h(y))²).

Turn the short circle by half a period. The density shift D is unchanged.
Use the difference square in the overlap before estimating the signal.
The sole remaining positive square in the signal is u times the square of

    (f(x,y) + f(y,x) − f(x,x) − f(y,y)) / 2.

This cancels any additive endpoint functions. The antisymmetric square
left over has a negative sign. Average the second response plus Γ over
the two orientations and remove k(x) + k(y) for any continuous k.
The cost of these last two terms is exactly their signed first-marginal
pairing. Apply the six-arc estimate to the remaining interaction.
The joint multiplier and the original pinned energy are unchanged.
-/

namespace Aperanton.WilsonMixedCuts

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SlabTwoSliceReduction4D Aperanton.WilsonPinnedArcs
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
open Aperanton.WilsonArcBalance Aperanton.WilsonCutVariance Aperanton.WilsonCutRows
open Aperanton.WilsonSecondCut
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D (cuts contrast)
open Aperanton.TraceRung (slice4)
open private read delta_cont arc_ct proj_ct from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D
open private crossing energy_cont from
  Aperanton.CancellationOfTheFourArcSquareAgainstThePinnedWilsonContact4D
open private portion_cont from Aperanton.TheConditionalVarianceInsideTheSignedWilsonArcExcess4D
open private lifted from Aperanton.TheVarianceSharedByWilsonArcsAtOneFixedCut4D
open private response_ct adverse_cont from
  Aperanton.SignedSecondCutVariationOfTheInteractingWilsonTail4D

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
local notation "ø" => (fun _ : Ξ ↦ (0 : ℝ))

def turn (U : Ω) : Ω := shift0Conf (N : ℤ) U

omit [NeZero N] in
theorem turn_cont : Continuous (turn N) :=
  continuous_pi fun e ↦ continuous_apply (shift0Site (N : ℤ) e.1, e.2)

theorem turn_mean (t : ℝ) (b : Ω → ℝ) :
    E t P (fun U ↦ b (turn N U)) = E t P b :=
  ymExpect4D_shift0Conf G χ t P (N : ℤ) b

private theorem cut_form (U : Ω) :
    cuts M (N - 1) H U = (leftCut N U, leftCut N (turn N U)) := by
  have hm : N - 1 + 1 = N := by have := NeZero.pos N; omega
  simp only [cuts, leftCut, turn, sliceAt_shift0Conf, zero_add, Int.cast_natCast, hm]

omit [NeZero N] in
theorem back (U : Ω) : leftCut N (turn N (turn N U)) = leftCut N U := by
  have e : (N : ZMod H) + N = 0 := by rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  simp only [leftCut, turn, sliceAt_shift0Conf, zero_add, Int.cast_natCast, e]

theorem delta_turn (t : ℝ) (U : Ω) : delta N t (turn N U) = delta N t U := by
  have hs (i : ℕ) (x y : Ξ) : wilsonSlab W t M i x y = wilsonSlab W t M i y x :=
    slab_symm (sliceHaar3D G M) (wilsonLayer_continuous W t M) (wilsonLayer_symm W t M) i x y
  unfold delta contrast
  rw [cut_form, cut_form, back]
  simp only [Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D.tilt]
  rw [hs _ (leftCut N (turn N U)), hs _ (leftCut N (turn N U))]

theorem reading_form (t : ℝ) (U : Ω) :
    reading N t U = face N t (centre N t) (leftCut N U) (leftCut N (turn N U)) := by
  rw [reading, cut_form]

theorem reading_ct (t : ℝ) : Continuous (reading N t) := by
  have h : reading N t = proj N t (centre N t) H 0 := by
    funext U
    rw [reading_form]
    simp only [proj, leftCut, turn, sliceAt_shift0Conf, zero_add, Int.cast_natCast, zero_mul,
      Nat.cast_zero, one_mul]
  rw [h]
  exact proj_ct N t _ _ _

/-- Diagonal half value. For an additive symmetric score this recovers
the entire one-cut function without solving an integral equation. -/
def diagonal (t : ℝ) (x : Ξ) := face N t (centre N t) x x / 2

theorem diagonal_cont (t : ℝ) : Continuous (diagonal N t) := by
  have h : Continuous (fun p : Ξ × Ξ ↦ face N t (centre N t) p.1 p.2) :=
    continuous_slabTwoSliceFn G (continuous_charPlaq G su2FundRep) t (0 : ZMod H) N
      (arc_ct N t (centre N t) H 0)
  have hdiag : Continuous (fun x : Ξ ↦ (x,x)) := continuous_id.prodMk continuous_id
  exact (h.comp' hdiag).div_const 2

def mixed (t : ℝ) (U : Ω) :=
  (reading N t U + reading N t (turn N U)) / 2 -
    diagonal N t (leftCut N U) - diagonal N t (leftCut N (turn N U))

theorem mixed_eq (t : ℝ) (U : Ω) :
    let f := face N t (centre N t)
    let x := leftCut N U
    let y := leftCut N (turn N U)
    mixed N t U = (f x y + f y x - f x x - f y y) / 2 := by
  dsimp only
  rw [mixed, reading_form, reading_form, back]
  unfold diagonal
  ring

def gap (t : ℝ) (U : Ω) := (reading N t U - reading N t (turn N U)) ^ 2

theorem overlap_eq (t : ℝ) :
    overlap N t = 2 * E t P (gap N t) + 4 * (oppositePair N t 0 + oppositePair N t 1) := by
  have h : (fun U ↦ (proj N t (centre N t) H 0 U - proj N t (centre N t) H 1 U) ^ 2) =
      gap N t := by
    funext U
    rw [gap, reading_form, reading_form, back]
    simp only [proj, leftCut, turn, sliceAt_shift0Conf, zero_add, Int.cast_natCast, zero_mul,
      Nat.cast_zero, one_mul, show 1 + 1 = (2 : ℕ) by rfl, ZMod.natCast_self]
  rw [overlap, h]

def credit (t u : ℝ) (U : Ω) :=
  u * (energy N t ø U - energy N t (diagonal N t) U)

private theorem credit_ct (t u : ℝ) : Continuous (credit N t u) :=
  continuous_const.mul ((energy_cont N t (h := ø) continuous_const).sub
    (energy_cont N t (diagonal_cont N t)))

def payment (t u : ℝ) (U : Ω) := (1 + delta N t U) * credit N t u U

private theorem payment_ct (t u : ℝ) : Continuous (payment N t u) :=
  (continuous_const.add (delta_cont N t)).mul (credit_ct N t u)

theorem payment_mean (t u : ℝ) :
    E t P (payment N t u) =
      u / 4 * (surplus N t ø - surplus N t (diagonal N t)) := by
  let d : C(Ω, ℝ) := ⟨delta N t, delta_cont N t⟩
  let p : C(Ω, ℝ) := ⟨energy N t ø, energy_cont N t continuous_const⟩
  let q : C(Ω, ℝ) := ⟨energy N t (diagonal N t), energy_cont N t (diagonal_cont N t)⟩
  have hp : read N t H (d * p) =
      E t (cons4 L M) (fun U ↦ remainder N t ø 0 U ^ 2) - read N t H p :=
    crossing N t (h := ø) continuous_const
  have hq : read N t H (d * q) =
      E t (cons4 L M) (fun U ↦ remainder N t (diagonal N t) 0 U ^ 2) - read N t H q :=
    crossing N t (diagonal_cont N t)
  have hh : payment N t u = ⇑(u • (p - q + (d * p - d * q))) := by
    funext U
    change (1 + d U) * (u * (p U - q U)) = u * (p U - q U + (d U * p U - d U * q U))
    ring
  rw [hh]
  change read N t H (u • (p - q + (d * p - d * q))) = _
  rw [map_smul, map_add, map_sub, map_sub, hp, hq, smul_eq_mul]
  unfold surplus
  ring

def clipped (t a u : ℝ) (U : Ω) :=
  portion N t ø 0 u a U * (u * energy N t ø U)

def joint (t a u m : ℝ) (U : Ω) := responseTerm N t a u m U + credit N t u U

/-- The signal after the endpoint payment and the short-circle square. -/
def reduced (t a u : ℝ) (U : Ω) :=
  u * mixed N t U ^ 2 - u / 4 * gap N t U -
    (clipped N t a u U + clipped N t a u (turn N U)) / 2

private theorem credit_point (t u : ℝ) (U : Ω) :
    credit N t u U = u * (reading N t U ^ 2 -
      (reading N t U - diagonal N t (leftCut N U) - diagonal N t (leftCut N (turn N U))) ^ 2) := by
  rw [credit, energy_zero, energy, cut_form, reading_form]

private theorem signal_one (t a u m : ℝ) (U : Ω) :
    tail N t a u m U - payment N t u U =
      u * reading N t U ^ 2 - clipped N t a u U - credit N t u U -
        delta N t U * joint N t a u m U := by
  unfold tail WilsonArcBalance.excess recovered payment joint responseTerm clipped
  rw [energy_zero]
  ring

def paired (t a u m : ℝ) (U : Ω) :=
  (joint N t a u m U + joint N t a u m (turn N U)) / 2

private theorem pay_pair (t a u m : ℝ) (U : Ω) :
    (tail N t a u m U - payment N t u U +
      (tail N t a u m (turn N U) - payment N t u (turn N U))) / 2 -
        u / 2 * gap N t U =
      reduced N t a u U - delta N t U * paired N t a u m U := by
  rw [signal_one, signal_one, credit_point, credit_point, back, delta_turn]
  unfold reduced mixed gap paired
  ring

def interaction (t a u m : ℝ) (k : Ξ → ℝ) (U : Ω) :=
  paired N t a u m U - k (leftCut N U) - k (leftCut N (turn N U))

def kept (t a u m : ℝ) (k : Ξ → ℝ) (U : Ω) :=
  reduced N t a u U - shift N t (leftCut N U) *
    (interaction N t a u m k U + 2 * k (leftCut N U)) -
    max (changeAtSecond N t U * interaction N t a u m k U) 0

private theorem interaction_ct {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80) (u m : ℝ) {k : Ξ → ℝ} (hk : Continuous k) :
    Continuous (interaction N t a u m k) := by
  have hj : Continuous (joint N t a u m) :=
    (response_ct N ht he ha ha' u m).add (credit_ct N t u)
  have hp : Continuous (paired N t a u m) :=
    (hj.add (hj.comp (turn_cont N))).div_const 2
  have hv := lifted N hk
  exact (hp.sub hv).sub (hv.comp (turn_cont N))

private theorem kept_ct {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80) (u m : ℝ) {k : Ξ → ℝ} (hk : Continuous k) :
    Continuous (kept N t a u m k) := by
  have hr := reading_ct N t
  have hj := hr.comp (turn_cont N)
  have hd := lifted N (diagonal_cont N t)
  have hf : Continuous (mixed N t) :=
    (((hr.add hj).div_const 2).sub hd).sub (hd.comp (turn_cont N))
  have hc : Continuous (clipped N t a u) := (portion_cont N t u ha).mul
    (continuous_const.mul (energy_cont N t (h := ø) continuous_const))
  have hg : Continuous (gap N t) := (hr.sub hj).pow 2
  have hp : Continuous (reduced N t a u) :=
    ((continuous_const.mul (hf.pow 2)).sub (continuous_const.mul hg)).sub
      ((hc.add (hc.comp (turn_cont N))).div_const 2)
  have hi := interaction_ct N ht he ha ha' u m hk
  have hl := lifted N (shift_cont N t)
  exact (hp.sub (hl.mul (hi.add (continuous_const.mul (lifted N hk))))).sub
    (((change_cont N t).mul hi).max continuous_const)

private theorem split (t a u m : ℝ) (k : Ξ → ℝ) (U : Ω) :
    reduced N t a u U - delta N t U * paired N t a u m U =
      kept N t a u m k U + adverse N t (interaction N t a u m k) U +
        2 * (shift N t (leftCut N U) * k (leftCut N U)) -
          delta N t U * k (leftCut N U) - delta N t U * k (leftCut N (turn N U)) := by
  have hh : ∀ x : ℝ, max (-x) 0 = max x 0 - x := by
    intro x
    rcases le_total 0 x with h|h
    · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h, sub_self]
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, zero_sub]
  rw [kept, adverse, hh]
  unfold changeAtSecond interaction
  ring

private theorem tail_ct {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80) (u m : ℝ) : Continuous (tail N t a u m) := by
  have hj : Continuous (joint N t a u m) :=
    (response_ct N ht he ha ha' u m).add (credit_ct N t u)
  have hc : Continuous (clipped N t a u) := (portion_cont N t u ha).mul
    (continuous_const.mul (energy_cont N t (h := ø) continuous_const))
  have h : tail N t a u m = fun U ↦
      u * reading N t U ^ 2 - clipped N t a u U - credit N t u U -
        delta N t U * joint N t a u m U + payment N t u U :=
    funext fun U ↦ sub_eq_iff_eq_add.mp (signal_one N t a u m U)
  rw [h]
  exact ((((continuous_const.mul ((reading_ct N t).pow 2)).sub hc).sub
    (credit_ct N t u)).sub ((delta_cont N t).mul hj)).add (payment_ct N t u)

/-- Exact signed accounting on the two periodic circles. The excess
on the right charges only opposite changes of the two-cut observables. -/
theorem mixed_mean {t a : ℝ} (ht : 0 ≤ t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80) (u m : ℝ) {k : Ξ → ℝ} (hk : Continuous k) :
    E t P (tail N t a u m) -
        u / 4 * (surplus N t ø - surplus N t (diagonal N t) + 2 * E t P (gap N t)) =
      E t P (kept N t a u m k) + E t P (adverse N t (interaction N t a u m k)) := by
  let b : C(Ω, ℝ) := ⟨tail N t a u m, tail_ct N ht he ha ha' u m⟩
  let p : C(Ω, ℝ) := ⟨payment N t u, payment_ct N t u⟩
  let rot (g : C(Ω, ℝ)) : C(Ω, ℝ) := ⟨fun U ↦ g (turn N U), g.continuous.comp (turn_cont N)⟩
  let l : C(Ω, ℝ) := ⟨fun U ↦ delta N t U * k (leftCut N U), (delta_cont N t).mul (lifted N hk)⟩
  let j : C(Ω, ℝ) := ⟨fun U ↦ shift N t (leftCut N U) * k (leftCut N U),
    (lifted N (shift_cont N t)).mul (lifted N hk)⟩
  let v : C(Ω, ℝ) := ⟨kept N t a u m k, kept_ct N ht he ha ha' u m hk⟩
  let w : C(Ω, ℝ) := ⟨adverse N t (interaction N t a u m k),
    adverse_cont N t (interaction_ct N ht he ha ha' u m hk)⟩
  have hf := reading_ct N t
  let q : C(Ω, ℝ) := ⟨gap N t, (hf.sub (hf.comp (turn_cont N))).pow 2⟩
  have hr (g : C(Ω, ℝ)) : read N t H (rot g) = read N t H g := turn_mean N t g
  have hj : read N t H l = read N t H j := marginal N t hk
  have hp : read N t H p = u / 4 * (surplus N t ø - surplus N t (diagonal N t)) :=
    payment_mean N t u
  have eq : (1 / 2 : ℝ) • ((b - p) + (rot b - rot p)) - (u / 2) • q =
      v + w + (2 : ℝ) • j - l - rot l := by
    ext U
    have hr' : rot l U = delta N t U * k (leftCut N (turn N U)) := by
      change delta N t (turn N U) * _ = _
      rw [delta_turn]
    change 1 / 2 * ((b U - p U) + (rot b U - rot p U)) - u / 2 * q U =
      v U + w U + 2 * j U - l U - rot l U
    rw [hr', one_div, inv_mul_eq_div]
    exact (pay_pair N t a u m U).trans (split N t a u m k U)
  have h := congrArg (read N t H) eq
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hr, hj, hp] at h
  change read N t H b - u / 4 *
    (surplus N t ø - surplus N t (diagonal N t) + 2 * read N t H q) =
      read N t H v + read N t H w
  linarith only [h]

open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.WilsonSmallSlope (factor)

/-- The positive signal is now a mixed difference. Both one-cut
terms of the second response can be removed before the square estimate.
Their signed first-marginal contributions remain in kept. -/
theorem weighted_mixed (hn : 4 ≤ N) {t a : ℝ} (ht : 0 < t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80)
    (seq : ℕ → ℝ) {B : Fin 4 → ℕ} [∀ i, NeZero (B i)] {r : ℕ} (e : scaleBox4D r B = P) :
    let u := factor a * a / t ^ 2
    ∃ x : Ξ, reserve N t ≤ base N t x ∧ (∀ y, base N t x ≤ base N t y) ∧
    ∀ k : Ξ → ℝ, Continuous k →
      factor a * (weightedShift N t + slope N t ^ 2 / 2 +
          (4 * (oppositePair N t 0 + oppositePair N t 1) + surplus N t (diagonal N t)) / t ^ 2) +
        2 * captured seq t B r e (combined N t ø 0 u a) / a ≤
      10 + 4 * (E t P (kept N t a u (base N t x) k) +
        Real.sqrt ((Real.exp (a / 2) - 1) *
          E t P (penalty N t (interaction N t a u (base N t x) k)))) / a := by
  intro u
  obtain ⟨x, hx, hv, hw⟩ := weighted_rows N hn ht he ha ha' seq e
  refine ⟨x, hx, hv, fun k hk ↦ ?_⟩
  let m := base N t x
  have h := mixed_mean N ht.le he ha ha' u m hk
  have hi := interaction_ct N ht.le he ha ha' u m hk
  have hab := Real.le_sqrt_of_sq_le (adverse_sq N ht.le he ha hi)
  let cost := u / 4 * (surplus N t ø - surplus N t (diagonal N t) + 2 * E t P (gap N t))
  have hb : E t P (tail N t a u m) - cost ≤ E t P (kept N t a u m k) +
      Real.sqrt ((Real.exp (a / 2) - 1) * E t P (penalty N t (interaction N t a u m k))) :=
    h.trans_le (add_le_add le_rfl hab)
  refine le_trans ?_ (add_le_add (le_refl (10 : ℝ))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4)) ha.le))
  calc
    _ = factor a * (weightedShift N t + slope N t ^ 2 / 2 +
          (overlap N t + surplus N t ø) / t ^ 2) +
        2 * captured seq t B r e (combined N t ø 0 u a) / a - 4 * cost / a := by
          rw [overlap_eq]
          unfold cost u
          field_simp
          ring
    _ ≤ 10 + 4 * E t P (tail N t a u m) / a - 4 * cost / a :=
      sub_le_sub hw le_rfl
    _ = _ := by ring

end
end Aperanton.WilsonMixedCuts
