/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondMirrorOfTheCrossedBoxAndTheEndlessWorld4D
import Aperanton.SignedWilsonIntervals4D
import Aperanton.LatticeSchwingerO4

/-!
# The second mirror of the cube of a cold box, and along a cold schedule
(`Aperanton.SecondMirrorOfTheCubeOfAColdBoxAndAlongAColdSchedule4D`)

The cube of the library, the box with four equal sides on which Wilson's expectation `ymExpect4D`
of the end theorems is taken, is a straight box: the exchange of time and length is a symmetry of
it and is not a mirror of it. Root 2485 gives the mirror on two crossed copies and says that a
cold box cannot tell how it is glued. Here the two are joined on the cube itself, and then along
the tori of a cold schedule, in the letters of the end theorems.

## What it proves

1. **The box of root 2485 is the box of the library** (`boxMean_eq_ymExpect4D`). The mean of what
   is read from the corner of a straight box is `ymExpect4D` at the character of the
   representation, for every compact group, every `β` and all four sides.
2. **The second mirror of the cube of a cold box** (`second_mirror_of_cold_straight`,
   `second_mirror_of_cold_cube`, `second_mirror_of_cold_cube_expect`). Let `β ≥ 0` and let the box
   of the side `2 n` keep `A ≤ 1/10`. For every continuous `Φ` of size at most `B` that looks only
   at links in the corner cube of the side `r < n` and only at the side where the time is ahead of
   the length, the mean of `Φ` read in the exchange of time and length times `Φ` is at least
   `-(9/5) B² √A` in the box of the time `2 n` and the sides `4 n`, and at least `-(18/5) B² √A`
   in the cube of the side `4 n`.
3. **Along a cold schedule** (`second_mirror_along_cold_schedule`). Let `ColdSchedule F M b e`
   hold. At every rung `m` with `1 ≤ K m`, on the torus `cube4 (twoLoopTorusSide M K m)` at the
   coupling of the schedule, the same mean is at least
   `-(18/5) B² √((2/19) (19/160)^(2^(K m)))`, for `r < 2^(K m - 1) * dyadicConfBase M m`.
4. **The loss fades against every power of the rung** (`tendsto_schedule_loss`). For `m ≤ K m`
   and every `D ≥ 0`: `D^m √((2/19) (19/160)^(2^(K m)))` tends to zero. A word of `k` rescaled
   cube fields at the rung `m` has a size of at most a constant times `(2^m)^(4 k)`; so the second
   mirror holds in the limit for every such word.

## From which hypotheses

Points 1 and 4 take none. Point 2 takes ONE box that keeps at most `1/10` at the setting, the
hypothesis `hA` of root 2485. Point 3 takes the cold schedule, the first hypothesis of the end
theorems, and nothing else: the box of the schedule at the rung `m` keeps at most `1/80`, the
torus of the rung is that box doubled `K m` times and closed to a cube, and every doubling squares
what is kept (`kept_squares` of root 2459).

## The constants at the values the hypotheses force

At the bar `A = 1/10`: `(18/5) √A = 1.139` against `2`, the largest difference of two means of a
function of size `1`. At `A = 1/80`: `0.403`. Along a schedule with `K m = m`:
`(18/5) √((2/19) (19/160)^(2^m))` is `0.139` at `m = 1`, `0.0165` at `m = 2`, `2.3e-4` at `m = 3`
and `4.6e-8` at `m = 4`. Times `(2^m)^16`, the square of the size of a word of two fields up to a
constant, it is `0.23` at `m = 6` and `1.1e-25` at `m = 7`.

## The controls

`second_mirror` of root 2485 is the same statement with no loss on the crossed box; on the cube
the loss is the price of the seam and of the one doubling from the cold box to the cube, and it
is zero when what is kept is zero. In point 3 the hypothesis `1 ≤ K m` cannot be dropped: at
`K m = 0` the torus is the cube of the cold box itself, and the side `r` of the corner would have
to be under half of the base. In point 4 the hypothesis `m ≤ K m` is the one of the end theorems
(`hK` of root 2374).

## The field it works towards

The midpoint clause of the second premise at two points (the second conjunct of
`CoverAnnulusOrdersLayer2AHyp`, root 2371): every limit of the two-point functions of the rungs
has the mirror of the time in each of the four directions, and by this module the mirror of two
exchanged directions; with the levels of the two mirrors and the bound of the rise,
`round_of_two_mirrors` of root 2485 makes it round.

## The names it supplies

`withImage`, `withImage_continuous`, `withImage_within`, `withImage_abs_le`,
`boxMean_eq_ymExpect4D`, `seamBound_le`, `onTheWay_zero`, `second_mirror_of_cold_straight`,
`second_mirror_of_cold_cube`, `second_mirror_of_cold_cube_expect`, `schedule_coupling_pos`,
`kept_schedule_le`, `second_mirror_along_cold_schedule`, `eventually_mul_le_two_pow`,
`tendsto_schedule_loss`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace Aperanton.SecondMirrorAlongAColdSchedule4D

open Aperanton.LatticeGaugeModel4D Aperanton.FifteenDoubles4D Aperanton.SecondMirror4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D (twoLoopTorusSide dyadicConfBase dyadicConfBase_pos)
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulTwoLoopBetaSchedule faithfulOneLoopSlope)
open Aperanton.Peristrophe (cube4)

noncomputable section

/-! ## What is looked at, with its image in the mirror of two exchanged directions -/

section Image

/-- `Φ` read in the exchange of time and length, times `Φ` -/
def withImage {G : Type*} (Φ : (EndlessLinks → G) → ℝ) : (EndlessLinks → G) → ℝ :=
  fun W ↦ exchanged (Equiv.swap 0 1) Φ W * Φ W

lemma withImage_continuous {G : Type*} [TopologicalSpace G] {Φ : (EndlessLinks → G) → ℝ}
    (cΦ : Continuous Φ) : Continuous (withImage Φ) :=
  (cΦ.comp (continuous_pi fun _ ↦ continuous_apply _)).mul cΦ

lemma withImage_within {G : Type*} {r : ℕ} {Φ : (EndlessLinks → G) → ℝ} (hΦ : Within r Φ) :
    Within r (withImage Φ) := by
  intro U W h
  have wx : exchanged (Equiv.swap (0 : Fin 4) 1) Φ U = exchanged (Equiv.swap (0 : Fin 4) 1) Φ W :=
    hΦ _ _ fun e he ↦ h _ fun κ ↦ he _
  unfold withImage
  rw [wx, hΦ U W h]

lemma withImage_abs_le {G : Type*} [One G] {Φ : (EndlessLinks → G) → ℝ} {B : ℝ}
    (hB : ∀ U, |Φ U| ≤ B) (U : EndlessLinks → G) : |withImage Φ U| ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  unfold withImage
  rw [abs_mul, pow_two]
  exact mul_le_mul (hB _) (hB _) (abs_nonneg _) hB0

end Image

/-! ## The box of root 2485 is the box of the library -/

section Bridge

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **THE BOX OF ROOT 2485 IS THE BOX OF THE LIBRARY.** The mean of what is read from the corner of
a straight box is Wilson's expectation `ymExpect4D` at the character of the representation. -/
theorem boxMean_eq_ymExpect4D {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (Φ : (EndlessLinks → G) → ℝ) :
    boxMean G R β N Φ
      = ymExpect4D G (charPlaq G R) β N (fun U ↦ Φ (unrolled (place N) U)) := by
  have hw : ∀ U : Link4D N → G,
      wave G R β (straight N) U = wilsonBoltzmann4D (charPlaq G R) β U := fun U ↦ rfl
  have hZ : whole G R β (straight N) = wilsonPartition4D G (charPlaq G R) β N := rfl
  change (∫ U : Link4D N → G, Φ (unrolled (place N) U) * wave G R β (straight N) U
        ∂(linkHaar4D G N)) / whole G R β (straight N)
      = (∫ U : Link4D N → G, wilsonBoltzmann4D (charPlaq G R) β U * Φ (unrolled (place N) U)
        ∂(linkHaar4D G N)) / wilsonPartition4D G (charPlaq G R) β N
  rw [hZ]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change Φ (unrolled (place N) U) * wave G R β (straight N) U
    = wilsonBoltzmann4D (charPlaq G R) β U * Φ (unrolled (place N) U)
  rw [hw U, mul_comm]

end Bridge

/-! ## The second mirror of the cube of a cold box -/

section Cube

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the price of one seam under the bar, in the root of what is kept -/
lemma seamBound_le {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 10) :
    seamBound A ≤ 9 / 5 * Real.sqrt A := by
  have hs0 := Real.sqrt_nonneg A
  have hs := Real.sq_sqrt hA0
  have h6 : Real.sqrt A ≤ 317 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have h1 : Real.sqrt (2 * A) ≤ 1415 / 1000 * Real.sqrt A := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hs]; nlinarith
  have h3 : A ≤ 317 / 1000 * Real.sqrt A := by nlinarith
  unfold seamBound
  linarith

/-- the first box on the way is the cube -/
lemma onTheWay_zero (N : ℕ) : onTheWay 0 N = fun _ ↦ 2 * N := by
  funext μ
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · rfl
  · change 2 * hs 0 N a = 2 * N
    simp [hs]

/-- **THE SECOND MIRROR OF A COLD BOX, READ FROM ITS CORNER.** Let `β ≥ 0` and let the box of the
side `2 n` keep at most a tenth. In the box of the time `2 n` and the sides `4 n`, what looks only
at the corner of the side `r < n` and at the side where the time is ahead of the length, times its
image in the exchange of time and length, has a mean of at least `-(9/5) B² √A`. -/
theorem second_mirror_of_cold_straight {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) [NeZero n] (hA : kept G R β (2 * n) ≤ 1 / 10) {r : ℕ} (hr : r < n)
    {Φ : (EndlessLinks → G) → ℝ} (cΦ : Continuous Φ) (hΦ : Within r Φ) (aΦ : TimeAhead Φ)
    {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) :
    -(9 / 5 * B ^ 2 * Real.sqrt (kept G R β (2 * n)))
      ≤ boxMean G R β (cold (2 * n)) (withImage Φ) := by
  have cs : Continuous (seen (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) Φ) :=
    cΦ.comp (continuous_pi fun _ ↦ continuous_apply _)
  have hl : r < 2 * n := by omega
  have key : (fun U ↦ seen (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) Φ
        ((crossedDiagonal (2 * n) (2 * (2 * n)) (2 * (2 * n))).mirror.act U)
        * seen (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) Φ U)
      = seen (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) (withImage Φ) := by
    funext U
    rw [seen_act]
    rfl
  have eF : Early (M := ![2 * n, 2 * (2 * n), 2 * (2 * n)]) n
      (seen (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) (withImage Φ)) :=
    early_seen n ![2 * n, 2 * (2 * n), 2 * (2 * n)] hr (withImage_within hΦ)
  rw [← key] at eF
  have h4 := second_mirror_of_cold_box G R hβ n hA cs (seen_sees G _ _ _ hl hΦ aΦ) eF
    fun U ↦ hB _
  have el : lengthOnly = Pi.single 1 1 := by funext μ; fin_cases μ <;> rfl
  have h5 := (one_wall_mean G R β (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) (cold (2 * n)) 1
    rfl (fun μ hμ ↦ by
      rcases fin4_cases μ with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd rfl hμ
      · rfl
      · rfl)).2 (r := r) (fun κ ↦ by
        rcases fin4_cases κ with rfl | rfl | rfl | rfl
        · change r < 2 * n; omega
        · change r < 2 * n; omega
        · change r < 2 * (2 * n); omega
        · change r < 2 * (2 * n); omega) (withImage_within hΦ)
  rw [h5, ← el, ← key]
  exact h4

/-- **THE SECOND MIRROR OF THE CUBE OF A COLD BOX.** Let `β ≥ 0` and let the box of the side `2 n`
keep at most a tenth. In the cube of the side `4 n`, what looks only at the corner of the side
`r < n` and at the side where the time is ahead of the length, times its image in the exchange of
time and length, has a mean of at least `-(18/5) B² √A`. -/
theorem second_mirror_of_cold_cube {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) [NeZero n] (hA : kept G R β (2 * n) ≤ 1 / 10) {r : ℕ} (hr : r < n)
    {Φ : (EndlessLinks → G) → ℝ} (cΦ : Continuous Φ) (hΦ : Within r Φ) (aΦ : TimeAhead Φ)
    {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) :
    -(18 / 5 * B ^ 2 * Real.sqrt (kept G R β (2 * n)))
      ≤ boxMean G R β (onTheWay 0 (2 * n)) (withImage Φ) := by
  have h1 := second_mirror_of_cold_straight G R hβ n hA hr cΦ hΦ aΦ hB
  have h2 := to_the_cube G R hβ n hA hr (withImage_continuous cΦ) (withImage_within hΦ)
    (withImage_abs_le hB)
  have hA0 := kept_nonneg G R β (2 * n)
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have hE : B ^ 2 * seamBound (kept G R β (2 * n))
      ≤ B ^ 2 * (9 / 5 * Real.sqrt (kept G R β (2 * n))) :=
    mul_le_mul_of_nonneg_left (seamBound_le hA0 hA) hB2
  have h3 := (abs_le.mp h2).2
  linarith

/-- **THE SAME, IN WILSON'S EXPECTATION OF THE LIBRARY.** -/
theorem second_mirror_of_cold_cube_expect {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (n : ℕ) [NeZero n] (hA : kept G R β (2 * n) ≤ 1 / 10) {r : ℕ} (hr : r < n)
    {Φ : (EndlessLinks → G) → ℝ} (cΦ : Continuous Φ) (hΦ : Within r Φ) (aΦ : TimeAhead Φ)
    {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) :
    -(18 / 5 * B ^ 2 * Real.sqrt (kept G R β (2 * n)))
      ≤ ymExpect4D G (charPlaq G R) β (cube4 (2 * (2 * n)))
          (fun U ↦ withImage Φ (unrolled (place (cube4 (2 * (2 * n)))) U)) := by
  have h1 := second_mirror_of_cold_cube G R hβ n hA hr cΦ hΦ aΦ hB
  have h2 : onTheWay 0 (2 * n) = cube4 (2 * (2 * n)) := onTheWay_zero (2 * n)
  rw [(box_congr G R β h2 (withImage Φ)).1, boxMean_eq_ymExpect4D] at h1
  exact h1

end Cube

/-! ## Along a cold schedule -/

section Schedule

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- the couplings of a cold schedule are positive -/
lemma schedule_coupling_pos {d : ℕ} (F : FaithfulGaugeCarrier G d) {b : ℝ} {e : ℕ → ℝ}
    (hb : 2 * faithfulOneLoopSlope F ≤ b) (he : ∀ m, -faithfulOneLoopSlope F ≤ e m) (m : ℕ) :
    0 < faithfulTwoLoopBetaSchedule F b e m := by
  have hc : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    exact mul_pos (by positivity) F.hc_R_pos
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : 2 ≤ b / faithfulOneLoopSlope F := by
    rw [le_div_iff₀ hc]; linarith
  have h2 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hl2
  have h3 : 0 ≤ Real.log (b / faithfulOneLoopSlope F + (m : ℝ) * Real.log 2) :=
    Real.log_nonneg (by linarith)
  have h4 : 0 ≤ (m : ℝ) * (faithfulOneLoopSlope F * Real.log 2) :=
    mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hc.le hl2)
  have h5 : 0 ≤ faithfulOneLoopSlope F * (51 / 121 : ℝ)
      * Real.log (b / faithfulOneLoopSlope F + (m : ℝ) * Real.log 2) :=
    mul_nonneg (mul_nonneg hc.le (by norm_num)) h3
  change 0 < b + (m : ℝ) * (faithfulOneLoopSlope F * Real.log 2)
    + faithfulOneLoopSlope F * (51 / 121 : ℝ)
      * Real.log (b / faithfulOneLoopSlope F + (m : ℝ) * Real.log 2) + e m
  linarith [he m]

/-- what the torus of a rung keeps: the box of the schedule, doubled `k` times -/
lemma kept_schedule_le {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ} {b : ℝ} {e : ℕ → ℝ}
    (hcs : SignedWilsonIntervals4D.ColdSchedule F M b e) (m k : ℕ) :
    kept G F.rep (faithfulTwoLoopBetaSchedule F b e m) (2 ^ k * dyadicConfBase M m) ≤ 1 / 10 ∧
      kept G F.rep (faithfulTwoLoopBetaSchedule F b e m) (2 ^ k * dyadicConfBase M m)
        ≤ 2 / 19 * (19 / 160) ^ 2 ^ k := by
  obtain ⟨-, -, -, hcold⟩ := hcs
  have h80 : kept G F.rep (faithfulTwoLoopBetaSchedule F b e m) (dyadicConfBase M m) ≤ 1 / 80 :=
    hcold m
  have h0 := kept_nonneg G F.rep (faithfulTwoLoopBetaSchedule F b e m) (dyadicConfBase M m)
  have h10 : kept G F.rep (faithfulTwoLoopBetaSchedule F b e m) (dyadicConfBase M m) ≤ 1 / 10 := by
    linarith
  obtain ⟨hk1, hk2⟩ := kept_squares G F.rep (faithfulTwoLoopBetaSchedule F b e m)
    (dyadicConfBase M m) h10 k
  refine ⟨hk1, ?_⟩
  have h3 : (19 / 2 * kept G F.rep (faithfulTwoLoopBetaSchedule F b e m) (dyadicConfBase M m))
      ^ 2 ^ k ≤ (19 / 160 : ℝ) ^ 2 ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  linarith

/-- **THE SECOND MIRROR ALONG A COLD SCHEDULE.** Let `ColdSchedule F M b e` hold. At every rung
`m` with `1 ≤ K m`, on the torus of the rung at the coupling of the schedule, what looks only at
the corner of the side `r < 2^(K m - 1) * dyadicConfBase M m` and at the side where the time is
ahead of the length, times its image in the exchange of time and length, has a mean of at least
`-(18/5) B² √((2/19) (19/160)^(2^(K m)))`. -/
theorem second_mirror_along_cold_schedule {d : ℕ} (F : FaithfulGaugeCarrier G d) {M : ℕ}
    [NeZero M] {b : ℝ} {e : ℕ → ℝ} (hcs : SignedWilsonIntervals4D.ColdSchedule F M b e)
    (K : ℕ → ℕ) (m : ℕ) (hK : 1 ≤ K m) {r : ℕ} (hr : r < 2 ^ (K m - 1) * dyadicConfBase M m)
    {Φ : (EndlessLinks → G) → ℝ} (cΦ : Continuous Φ) (hΦ : Within r Φ) (aΦ : TimeAhead Φ)
    {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) :
    -(18 / 5 * B ^ 2 * Real.sqrt (2 / 19 * (19 / 160) ^ 2 ^ K m))
      ≤ ymExpect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M K m))
          (fun U ↦ withImage Φ (unrolled (place (cube4 (twoLoopTorusSide M K m))) U)) := by
  have hβ : 0 ≤ faithfulTwoLoopBetaSchedule F b e m :=
    (schedule_coupling_pos F hcs.1 hcs.2.1 m).le
  have hL : 0 < dyadicConfBase M m := dyadicConfBase_pos (Nat.pos_of_ne_zero (NeZero.ne M)) m
  obtain ⟨k, hk⟩ : ∃ k, K m = k + 1 := ⟨K m - 1, by omega⟩
  have in' : NeZero (2 ^ k * dyadicConfBase M m) :=
    ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hL.ne'⟩
  have e2 : 2 * (2 ^ k * dyadicConfBase M m) = 2 ^ K m * dyadicConfBase M m := by
    rw [hk, pow_succ]; ring
  have hr' : r < 2 ^ k * dyadicConfBase M m := by
    have : K m - 1 = k := by omega
    rw [this] at hr; exact hr
  obtain ⟨hA, hA2⟩ := kept_schedule_le F hcs m (K m)
  rw [← e2] at hA hA2
  have h1 := second_mirror_of_cold_cube_expect G F.rep hβ (2 ^ k * dyadicConfBase M m) hA hr'
    cΦ hΦ aΦ hB
  have eN : 2 * (2 * (2 ^ k * dyadicConfBase M m)) = twoLoopTorusSide M K m := by
    unfold twoLoopTorusSide; rw [e2]
  have hs : Real.sqrt (kept G F.rep (faithfulTwoLoopBetaSchedule F b e m)
        (2 * (2 ^ k * dyadicConfBase M m)))
      ≤ Real.sqrt (2 / 19 * (19 / 160) ^ 2 ^ K m) := Real.sqrt_le_sqrt hA2
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have h2 : 18 / 5 * B ^ 2 * Real.sqrt (kept G F.rep (faithfulTwoLoopBetaSchedule F b e m)
        (2 * (2 ^ k * dyadicConfBase M m)))
      ≤ 18 / 5 * B ^ 2 * Real.sqrt (2 / 19 * (19 / 160) ^ 2 ^ K m) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have h3 : ymExpect4D G (charPlaq G F.rep) (faithfulTwoLoopBetaSchedule F b e m)
        (cube4 (2 * (2 * (2 ^ k * dyadicConfBase M m))))
        (fun U ↦ withImage Φ
          (unrolled (place (cube4 (2 * (2 * (2 ^ k * dyadicConfBase M m))))) U))
      = ymExpect4D G F.wilsonPlaq (faithfulTwoLoopBetaSchedule F b e m)
          (cube4 (twoLoopTorusSide M K m))
          (fun U ↦ withImage Φ (unrolled (place (cube4 (twoLoopTorusSide M K m))) U)) := by
    have hbm := (box_congr G F.rep (faithfulTwoLoopBetaSchedule F b e m)
      (congrArg cube4 eN) (withImage Φ)).1
    rw [boxMean_eq_ymExpect4D, boxMean_eq_ymExpect4D] at hbm
    exact hbm
  rw [h3] at h1
  linarith

end Schedule

/-! ## The loss fades against every power of the rung -/

section Fading

/-- a power of two outgrows every multiple of its exponent -/
lemma eventually_mul_le_two_pow (j : ℕ) : ∀ᶠ m : ℕ in atTop, 2 * j * m ≤ 2 ^ m := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)
  have hj : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  have h2 : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 1 / 2 ^ m < 1 / (2 * (j : ℝ) + 1) :=
    h.eventually_lt_const (by positivity)
  filter_upwards [h2] with m hm
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  rw [pow_one, div_lt_iff₀ h2m] at hm
  have h4 : (m : ℝ) * (2 * (j : ℝ) + 1) < 2 ^ m := by
    calc (m : ℝ) * (2 * (j : ℝ) + 1) < 1 / (2 * (j : ℝ) + 1) * 2 ^ m * (2 * (j : ℝ) + 1) :=
          mul_lt_mul_of_pos_right hm hj
      _ = 2 ^ m := by field_simp
  have h5 : (2 * (j : ℝ) * (m : ℝ)) ≤ 2 ^ m := by
    have h6 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  exact_mod_cast h5

/-- **THE LOSS FADES AGAINST EVERY POWER OF THE RUNG.** On tori with `m ≤ K m` the loss of the
second mirror along a cold schedule, times `D^m` for any `D ≥ 0`, tends to zero. -/
theorem tendsto_schedule_loss (K : ℕ → ℕ) (hK : ∀ m, m ≤ K m) {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (fun m : ℕ ↦ D ^ m * Real.sqrt (2 / 19 * (19 / 160) ^ 2 ^ K m)) atTop (𝓝 0) := by
  have hq0 : (0 : ℝ) ≤ 19 / 160 := by norm_num
  have hq1 : (19 / 160 : ℝ) ≤ 1 := by norm_num
  obtain ⟨j, hj⟩ : ∃ j : ℕ, D * (19 / 160 : ℝ) ^ j ≤ 1 / 2 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0
      (by norm_num : (19 / 160 : ℝ) < 1)).const_mul D
    rw [mul_zero] at h
    obtain ⟨j, hj⟩ := (h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists
    exact ⟨j, hj.le⟩
  have hbound : ∀ᶠ m : ℕ in atTop,
      D ^ m * Real.sqrt (2 / 19 * (19 / 160) ^ 2 ^ K m) ≤ (1 / 2 : ℝ) ^ m := by
    filter_upwards [eventually_mul_le_two_pow j] with m hm
    have he : 2 * (j * m) ≤ 2 ^ K m := by
      calc 2 * (j * m) = 2 * j * m := by ring
        _ ≤ 2 ^ m := hm
        _ ≤ 2 ^ K m := Nat.pow_le_pow_right (by norm_num) (hK m)
    have h1 : (19 / 160 : ℝ) ^ 2 ^ K m ≤ (19 / 160 : ℝ) ^ (2 * (j * m)) :=
      pow_le_pow_of_le_one hq0 hq1 he
    have h2 : Real.sqrt (2 / 19 * (19 / 160) ^ 2 ^ K m) ≤ (19 / 160 : ℝ) ^ (j * m) := by
      rw [Real.sqrt_le_left (by positivity)]
      calc 2 / 19 * (19 / 160 : ℝ) ^ 2 ^ K m ≤ 1 * (19 / 160 : ℝ) ^ (2 * (j * m)) :=
            mul_le_mul (by norm_num) h1 (by positivity) (by norm_num)
        _ = ((19 / 160 : ℝ) ^ (j * m)) ^ 2 := by
            rw [one_mul, ← pow_mul]; congr 1; ring
    have hDm : 0 ≤ D ^ m := pow_nonneg hD m
    calc D ^ m * Real.sqrt (2 / 19 * (19 / 160) ^ 2 ^ K m)
        ≤ D ^ m * (19 / 160 : ℝ) ^ (j * m) := mul_le_mul_of_nonneg_left h2 hDm
      _ = (D * (19 / 160 : ℝ) ^ j) ^ m := by rw [mul_pow, ← pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hj m
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ ?_) hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact mul_nonneg (pow_nonneg hD m) (Real.sqrt_nonneg _)

end Fading

end

end Aperanton.SecondMirrorAlongAColdSchedule4D
