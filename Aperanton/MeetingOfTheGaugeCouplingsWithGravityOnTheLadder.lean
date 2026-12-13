/-
  Aperanton.MeetingOfTheGaugeCouplingsWithGravityOnTheLadder
  On the ladder of the logarithm of the energy, a gauge coupling that does not grow toward short
  distances meets the coupling of gravity at exactly one rung. With the measured strong coupling,
  Newton's constant and the mass of the Z that rung is between 74 and 75 for the strong slope of
  the Standard Model, and the inverse strong coupling there is between 49.6 and 50.4. In the units
  of the dial's own scale the meeting is `τ e^τ = R_Λ / c`. The three gauge couplings do not meet
  gravity at one rung with the one-loop slopes of the Standard Model or of its supersymmetric
  completion: a common meeting would put the inverse fine-structure constant at the mass of the
  Z above 153, respectively above 141. A common meeting asks the two differences of slopes to lie
  between 8.2 and 8.6 and between 3.4 and 3.6.
-/
import Aperanton.CompactHaarPeterWeyl

set_option linter.style.header false

/-!
# The meeting of the gauge couplings with gravity on the ladder

## The ladder

The rung is `σ = log(E² / E_Z²)`, `E_Z` the energy of the mass of the Z. The dial of a coupling
`α` is `y = 4π / α`. At one loop the dial of a gauge coupling moves by a translation,
`y(σ) = y₀ + c σ`, with `c = −b` for the one-loop coefficient `b`: `c = 7` for the strong
coupling with the fields of the Standard Model, `c = 3` with those of its supersymmetric
completion, `c = 0` for a coupling that does not run. The dimensionless coupling of gravity at
the energy `E` is `α_G = G E² / (ħ c⁵)`, and its dial is `y_G(σ) = R e^{−σ}` with
`R = 2 h c⁵ / (G E_Z²)` (`gravityDialAtZ`; the `π` of `ħ` cancels the `4π` of the dial). This is
the ladder of `DOCS/III-ALPHA-SIEGE-FIFTH-STONE-DIABATHRA-PREREGISTRATION.md`.

For the `SU(2)` gauge field alone the slope is `c = 22/3`. In the lattice's coupling
`β = 4 / g²`, with `y = 4π² β`, that slope is the constant `11 / (3π²)` per unit of the logarithm
of the side which the one-loop instrument reads
(`STDLIB/build/aperanton/unb_oneloop/oneloop_bg.c`, in the kernel as
`OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D`): its record of the sides 4 to 128 is within
`0.14 %` of the constant at the last doubling. For the `SU(3)` field alone the slope is `11`.

## What the module proves

* `MG1` (`meetingGap_strictMono`, `meeting_unique`, `exists_meeting`, `existsUnique_meeting`,
  `meeting_mem_Ioo`). ONE DIAL AND GRAVITY MEET AT EXACTLY ONE RUNG. For `0 ≤ c`, `0 < y₀` and
  `0 < R` the equation `y₀ + c σ = R e^{−σ}` has exactly one real solution, and it lies between
  any two rungs at which the gap `y₀ + c σ − R e^{−σ}` is negative and positive.
* `MG2` (`fineStructure_of_common_meeting`). If three dials with the slopes `−b₁`, `−b₂`, `−b₃`
  pass through one point at the rung `σ`, then `(5/3) y₁ + y₂ = (8/3) y₃ + ((5/3) b₁ + b₂ −
  (8/3) b₃) σ`: the inverse fine-structure constant at the reference rung, times `4π`, from the
  third dial and the rung alone.
* `MG3` (`exp_neg_natCast`, `le_exp_neg_natCast`, `exp_neg_natCast_le`, `gravityDialAtZ_window`,
  `strongDial_window`; `gap_slope7_at_74_neg`, `gap_slope7_at_75_pos`, `gap_slope3_at_75_neg`,
  `gap_slope3_at_76_pos`, `gap_at_74_neg_of_slope_le`, `gap_at_77_pos_of_slope_nonneg`). The
  numbers: `e^{−n}` between the `n`-th powers of the inverses of `2.7182818286` and
  `2.7182818283`; `R` between `2.2524 · 10³⁵` and `2.2529 · 10³⁵` for `G = 6.67430(15) · 10⁻¹¹`
  and `M_Z = 91.1876(21)` GeV; the strong dial `4π / α_s` between `105.6` and `107.6` for
  `α_s = 0.1180(9)`; the signs of the gap at the rungs 74 to 77.
* `MG4` (`strong_meets_gravity_standardModel_slope`, `strong_meets_gravity_supersymmetric_slope`).
  THE STRONG COUPLING AND GRAVITY. With the slope `7` the meeting is between the rungs 74 and 75
  and the inverse strong coupling there is between `49.6` and `50.4`; with the slope `3` it is
  between the rungs 75 and 76 and the inverse coupling there is between `26.3` and `26.8`.
* `MG5` (`no_common_meeting_standardModel_slopes`, `no_common_meeting_supersymmetric_slopes`).
  THE THREE DO NOT MEET GRAVITY AT ONE RUNG WITH THESE SLOPES. If the three dials met gravity at
  one rung with the slopes of the Standard Model, `b = (41/10, −19/6, −7)`, the inverse
  fine-structure constant at the mass of the Z, `((5/3) y₁ + y₂) / (4π)`, would be above `153`;
  with the slopes of the supersymmetric completion, `b = (33/5, 1, −3)`, above `141`. It is
  measured at `127.930(8)`.
* `MG6` (`gapRung`, `dial_eq_slope_mul_rungs_above_gapRung`, `gapRung_lt_meeting`,
  `meeting_in_gap_units`, `strong_rungs_from_gapRung_to_gravity`). THE MEETING IN THE UNITS OF THE
  DIAL'S OWN SCALE. A dial with a positive slope `c` vanishes at one rung `σ_Λ = −y₀ / c`, the
  rung of the scale of the coupling itself, and it is `c τ` at `τ` rungs above it. The meeting
  with gravity is above that rung, and its `τ` satisfies `τ e^{τ} = R_Λ / c` with
  `R_Λ = R e^{−σ_Λ}` gravity's dial at that rung: the coupling at the meeting, `c τ / (4π)` in
  inverse, is fixed by the slope and by the ratio of the two scales alone. For the strong dial
  with the slope `7` the meeting is between `89` and `90.4` rungs above `σ_Λ`.
* `MG7` (`ElectroweakWindows`, `hyperchargeDial`, `weakDial`, `electromagneticDial_eq`,
  `hyperchargeDial_window`, `weakDial_window`, `slopes_of_common_meeting`,
  `standardModel_slopes_contradict_the_measured_dials`,
  `supersymmetric_slopes_contradict_the_measured_dials`). WHAT A COMMON MEETING ASKS OF THE
  SLOPES. With the two electroweak dials at their measured values (`α̂⁻¹ = 127.930(8)`,
  `ŝ² = 0.23129(4)`: `y₁` between `741.3` and `741.6`, `y₂` between `371.7` and `371.95`), if the
  three dials meet gravity at one rung with constant slopes and the strong slope `c = −b₃` between
  `0` and `11`, then the rung is between 74 and 77 and `b₁ − b₃` is between `8.2` and `8.6`,
  `b₂ − b₃` between `3.4` and `3.6`. The Standard Model has `111/10` and `23/6`, its
  supersymmetric completion `48/5` and `4`: with either, the measured dials contradict a common
  meeting.

## How it reads

A coupling has a value only against a scale. The strong coupling has one of its own, the scale
at which its dial reaches zero, and gravity has one, the scale at which its dial is of order
one. `MG1`, `MG4` and `MG6` say what the two give together: one rung, and one value of the
coupling at that rung, `τ e^{τ} = R_Λ / c` (the solution is Lambert's function of `R_Λ / c`). A
gauge dial moves on the ladder by a translation and gravity's by a dilation, and a line that does
not fall meets a falling exponential once. A dial with the slope zero (a coupling that does not
run) meets gravity once as well, but it has no scale of its own, and the rung is then set by its
value alone. On the box of the four knobs gravity's dial at a rung is `4π` times the square of
the step in Planck lengths: `α_G = (ℓ_P / a)²` for the step `a = ħ c / E`.

The combination `(5/3) y₁ + y₂` of `MG2` and `MG5` is the dial of the electromagnetic coupling:
the two dampings of the electroweak pair added on the coupler that turns both
(`wilsonBoltzmann4D_diagConf_two_dials`, `WilsonMeasureOfAProductOfTwoGaugeGroupsFactorises4D`),
the `5/3` being the weight of the hypercharge in the normalisation in which the three dials are
compared.

`MG5` is the test of the hypothesis that all three gauge couplings take gravity's value at one
rung, and `MG7` is the same test turned around: what the slopes would have to be. The differences
`17/2` and `7/2` lie in the two windows. The instrument's record of the same test, on the 131,072
members of the class of `STDLIB/iii/aether/poliorkia.iii`, is
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/crossfield_poc_2026-12-11/`: 19 members
pass at one part in a hundred, with three slope vectors, all on the line
`(29/6, −1/6, −11/3) + n (2/3) (1, 1, 1)`, whose differences are `17/2` and `7/2`; the same census
run on 81 false targets finds passers at 30 of them, at least 19 at 25 of them.

## Its strength

The running is at one loop from the reference rung, with no threshold. The windows of the five
measured numbers are one standard deviation. `MG5` and the last two statements of `MG7` are about
two slope vectors, and `MG7` about constant slopes; none of them says anything of slopes that
change between the mass of the Z and the meeting. A slope vector inside the windows of `MG7` is
a necessary condition met, and the census of the instrument says how often its class meets it
for a false target.
-/

set_option autoImplicit false

namespace Aperanton.MeetingOfTheGaugeCouplingsWithGravityOnTheLadder

noncomputable section

/-! ### One dial and gravity -/

/-- The gap between a gauge dial `y₀ + c σ` and gravity's dial `R e^{−σ}` at the rung `σ`. -/
def meetingGap (y₀ c R σ : ℝ) : ℝ := y₀ + c * σ - R * Real.exp (-σ)

/-- `MG1` (`meetingGap_strictMono`). The gap grows strictly with the rung. -/
theorem meetingGap_strictMono {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (y₀ : ℝ) :
    StrictMono (meetingGap y₀ c R) := by
  intro a b hab
  have h1 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (neg_lt_neg hab)
  have h2 : c * a ≤ c * b := mul_le_mul_of_nonneg_left hab.le hc
  have h3 : R * Real.exp (-b) < R * Real.exp (-a) := mul_lt_mul_of_pos_left h1 hR
  unfold meetingGap
  linarith

/-- `MG1` (`meeting_unique`). Two meetings of one dial with gravity are the same rung. -/
theorem meeting_unique {y₀ c R σ τ : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (hσ : y₀ + c * σ = R * Real.exp (-σ)) (hτ : y₀ + c * τ = R * Real.exp (-τ)) : σ = τ := by
  refine (meetingGap_strictMono hc hR y₀).injective ?_
  unfold meetingGap
  linarith

/-- `MG1` (`exists_meeting`). A dial that is positive at the reference rung and does not fall
with the rung meets gravity. -/
theorem exists_meeting {y₀ c R : ℝ} (hy : 0 < y₀) (hc : 0 ≤ c) (hR : 0 < R) :
    ∃ σ : ℝ, y₀ + c * σ = R * Real.exp (-σ) := by
  have hu : 0 ≤ y₀ / R := div_nonneg hy.le hR.le
  have hv : 0 ≤ R / y₀ := div_nonneg hR.le hy.le
  have hRu : R * (y₀ / R) = y₀ := by rw [mul_div_assoc', mul_div_cancel_left₀ y₀ hR.ne']
  have hyv : y₀ * (R / y₀) = R := by rw [mul_div_assoc', mul_div_cancel_left₀ R hy.ne']
  have hcont : Continuous (meetingGap y₀ c R) := by
    unfold meetingGap
    fun_prop
  have ha : meetingGap y₀ c R (-(y₀ / R)) ≤ 0 := by
    have h1 : y₀ / R + 1 ≤ Real.exp (y₀ / R) := Real.add_one_le_exp _
    have h2 : R * (y₀ / R + 1) ≤ R * Real.exp (y₀ / R) := mul_le_mul_of_nonneg_left h1 hR.le
    rw [mul_add, mul_one, hRu] at h2
    have h3 : 0 ≤ c * (y₀ / R) := mul_nonneg hc hu
    unfold meetingGap
    rw [neg_neg, mul_neg]
    linarith
  have hb : 0 ≤ meetingGap y₀ c R (R / y₀) := by
    have h1 : R / y₀ + 1 ≤ Real.exp (R / y₀) := Real.add_one_le_exp _
    have hpos : 0 < Real.exp (R / y₀) := Real.exp_pos _
    have h2 : y₀ * (R / y₀ + 1) ≤ y₀ * Real.exp (R / y₀) := mul_le_mul_of_nonneg_left h1 hy.le
    rw [mul_add, mul_one, hyv] at h2
    have h3 : R * Real.exp (-(R / y₀)) ≤ y₀ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
      linarith
    have h4 : 0 ≤ c * (R / y₀) := mul_nonneg hc hv
    unfold meetingGap
    linarith
  have hab : -(y₀ / R) ≤ R / y₀ := by linarith
  obtain ⟨σ, -, hσ⟩ := intermediate_value_Icc hab hcont.continuousOn (Set.mem_Icc.mpr ⟨ha, hb⟩)
  refine ⟨σ, ?_⟩
  unfold meetingGap at hσ
  linarith

/-- `MG1` (`existsUnique_meeting`). ONE DIAL AND GRAVITY MEET AT EXACTLY ONE RUNG. -/
theorem existsUnique_meeting {y₀ c R : ℝ} (hy : 0 < y₀) (hc : 0 ≤ c) (hR : 0 < R) :
    ∃! σ : ℝ, y₀ + c * σ = R * Real.exp (-σ) := by
  obtain ⟨σ, hσ⟩ := exists_meeting hy hc hR
  exact ⟨σ, hσ, fun τ hτ ↦ meeting_unique hc hR hτ hσ⟩

/-- `MG1` (`meeting_mem_Ioo`). The meeting lies between a rung at which the gap is negative and a
rung at which it is positive. -/
theorem meeting_mem_Ioo {y₀ c R a b σ : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (ha : meetingGap y₀ c R a < 0) (hb : 0 < meetingGap y₀ c R b)
    (hσ : y₀ + c * σ = R * Real.exp (-σ)) : a < σ ∧ σ < b := by
  have hmono := meetingGap_strictMono hc hR y₀
  have h0 : meetingGap y₀ c R σ = 0 := by
    unfold meetingGap
    linarith
  constructor
  · by_contra h
    have h1 := hmono.monotone (not_lt.mp h)
    linarith
  · by_contra h
    have h1 := hmono.monotone (not_lt.mp h)
    linarith

/-! ### The meeting in the units of the dial's own scale -/

/-- The rung at which the dial `y₀ + c σ` vanishes: the rung of the scale of the coupling
itself. -/
def gapRung (y₀ c : ℝ) : ℝ := -(y₀ / c)

/-- `MG6` (`dial_eq_slope_mul_rungs_above_gapRung`). A dial with a nonzero slope is the slope
times the number of rungs above the rung at which it vanishes. -/
theorem dial_eq_slope_mul_rungs_above_gapRung (y₀ : ℝ) {c : ℝ} (hc : c ≠ 0) (σ : ℝ) :
    y₀ + c * σ = c * (σ - gapRung y₀ c) := by
  have h : c * (y₀ / c) = y₀ := by rw [mul_div_assoc', mul_div_cancel_left₀ y₀ hc]
  unfold gapRung
  rw [sub_neg_eq_add, mul_add, h]
  exact add_comm y₀ (c * σ)

/-- `MG6` (`gapRung_lt_meeting`). The meeting with gravity is above the rung at which the dial
vanishes. -/
theorem gapRung_lt_meeting {y₀ c R σ : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hσ : y₀ + c * σ = R * Real.exp (-σ)) : gapRung y₀ c < σ := by
  have h1 := dial_eq_slope_mul_rungs_above_gapRung y₀ hc.ne' σ
  have h2 : 0 < R * Real.exp (-σ) := mul_pos hR (Real.exp_pos _)
  have h3 : 0 < c * (σ - gapRung y₀ c) := by
    rw [← h1, hσ]
    exact h2
  have h4 : 0 < σ - gapRung y₀ c := (mul_pos_iff_of_pos_left hc).mp h3
  linarith

/-- `MG6` (`meeting_in_gap_units`). THE MEETING IN THE UNITS OF THE DIAL'S OWN SCALE. With `τ` the
number of rungs from the rung at which the dial vanishes to the meeting, `τ e^{τ} = R_Λ / c`,
where `R_Λ = R e^{−σ_Λ}` is gravity's dial at the rung at which the gauge dial vanishes. -/
theorem meeting_in_gap_units {y₀ c R σ : ℝ} (hc : 0 < c)
    (hσ : y₀ + c * σ = R * Real.exp (-σ)) :
    (σ - gapRung y₀ c) * Real.exp (σ - gapRung y₀ c)
      = R * Real.exp (-gapRung y₀ c) / c := by
  have h1 := dial_eq_slope_mul_rungs_above_gapRung y₀ hc.ne' σ
  have h2 : Real.exp (-σ) * Real.exp (σ - gapRung y₀ c) = Real.exp (-gapRung y₀ c) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [eq_div_iff hc.ne']
  calc (σ - gapRung y₀ c) * Real.exp (σ - gapRung y₀ c) * c
      = c * (σ - gapRung y₀ c) * Real.exp (σ - gapRung y₀ c) := by ring
    _ = R * Real.exp (-σ) * Real.exp (σ - gapRung y₀ c) := by rw [← h1, hσ]
    _ = R * (Real.exp (-σ) * Real.exp (σ - gapRung y₀ c)) := by ring
    _ = R * Real.exp (-gapRung y₀ c) := by rw [h2]

/-! ### Three dials through one point -/

/-- `MG2` (`fineStructure_of_common_meeting`). If three dials with the one-loop coefficients
`b₁`, `b₂`, `b₃` pass through one point `g` at the rung `σ`, the combination `(5/3) y₁ + y₂` of
the first two at the reference rung is fixed by the third dial and the rung. -/
theorem fineStructure_of_common_meeting {y₁ y₂ y₃ b₁ b₂ b₃ σ g : ℝ}
    (h₁ : y₁ - b₁ * σ = g) (h₂ : y₂ - b₂ * σ = g) (h₃ : y₃ - b₃ * σ = g) :
    5 / 3 * y₁ + y₂ = 8 / 3 * y₃ + (5 / 3 * b₁ + b₂ - 8 / 3 * b₃) * σ := by
  have e₁ : y₁ = y₃ - b₃ * σ + b₁ * σ := by linarith
  have e₂ : y₂ = y₃ - b₃ * σ + b₂ * σ := by linarith
  rw [e₁, e₂]
  ring

/-! ### The numbers -/

/-- `MG3` (`exp_neg_natCast`). -/
theorem exp_neg_natCast (n : ℕ) : Real.exp (-(n : ℝ)) = (Real.exp 1)⁻¹ ^ n := by
  rw [← Real.exp_neg, ← Real.exp_nat_mul, mul_neg, mul_one]

/-- `MG3` (`le_exp_neg_natCast`). -/
theorem le_exp_neg_natCast (n : ℕ) : (2.7182818286 : ℝ)⁻¹ ^ n ≤ Real.exp (-(n : ℝ)) := by
  have h : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  rw [exp_neg_natCast]
  gcongr

/-- `MG3` (`exp_neg_natCast_le`). -/
theorem exp_neg_natCast_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (2.7182818283 : ℝ)⁻¹ ^ n := by
  have h : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
  rw [exp_neg_natCast]
  gcongr

/-- Planck's constant in SI units, `6.62607015 · 10⁻³⁴`. -/
def planckSI : ℝ := 662607015 / 10 ^ 42

/-- The speed of light in SI units. -/
def lightSI : ℝ := 299792458

/-- The elementary charge in SI units, `1.602176634 · 10⁻¹⁹`. -/
def chargeSI : ℝ := 1602176634 / 10 ^ 28

/-- Gravity's dial at the reference rung, `R = 2 h c⁵ / (G E_Z²)`, for Newton's constant `G` in
SI units and the mass `MZ` of the Z in GeV (`E_Z = MZ · 10⁹ · e` joules). -/
def gravityDialAtZ (G MZ : ℝ) : ℝ :=
  2 * planckSI * lightSI ^ 5 / (G * (MZ * 10 ^ 9 * chargeSI) ^ 2)

/-- The windows of the three measured numbers: `α_s(M_Z) = 0.1180(9)`,
`G = 6.67430(15) · 10⁻¹¹`, `M_Z = 91.1876(21)` GeV. -/
structure MeasuredWindows (αs G MZ : ℝ) : Prop where
  /-- the strong coupling, from below -/
  αs_lo : 1171 / 10 ^ 4 ≤ αs
  /-- the strong coupling, from above -/
  αs_hi : αs ≤ 1189 / 10 ^ 4
  /-- Newton's constant, from below -/
  G_lo : 667415 / 10 ^ 16 ≤ G
  /-- Newton's constant, from above -/
  G_hi : G ≤ 667445 / 10 ^ 16
  /-- the mass of the Z, from below -/
  MZ_lo : 911855 / 10 ^ 4 ≤ MZ
  /-- the mass of the Z, from above -/
  MZ_hi : MZ ≤ 911897 / 10 ^ 4

/-- `MG3` (`gravityDialAtZ_window`). Gravity's dial at the reference rung. -/
theorem gravityDialAtZ_window {G MZ : ℝ} (hG₁ : 667415 / 10 ^ 16 ≤ G)
    (hG₂ : G ≤ 667445 / 10 ^ 16) (hM₁ : 911855 / 10 ^ 4 ≤ MZ) (hM₂ : MZ ≤ 911897 / 10 ^ 4) :
    22524 * 10 ^ 31 < gravityDialAtZ G MZ ∧ gravityDialAtZ G MZ < 22529 * 10 ^ 31 := by
  have hGpos : (0 : ℝ) < G := lt_of_lt_of_le (by norm_num) hG₁
  have hMpos : (0 : ℝ) < MZ := lt_of_lt_of_le (by norm_num) hM₁
  have hc : (0 : ℝ) < chargeSI := by
    unfold chargeSI
    positivity
  have hD : 0 < G * (MZ * 10 ^ 9 * chargeSI) ^ 2 := by positivity
  have hlo : G * (MZ * 10 ^ 9 * chargeSI) ^ 2
      ≤ 667445 / 10 ^ 16 * (911897 / 10 ^ 4 * 10 ^ 9 * chargeSI) ^ 2 := by gcongr
  have hhi : 667415 / 10 ^ 16 * (911855 / 10 ^ 4 * 10 ^ 9 * chargeSI) ^ 2
      ≤ G * (MZ * 10 ^ 9 * chargeSI) ^ 2 := by gcongr
  have hnum₁ : 22524 * 10 ^ 31 * (667445 / 10 ^ 16 * (911897 / 10 ^ 4 * 10 ^ 9 * chargeSI) ^ 2)
      < 2 * planckSI * lightSI ^ 5 := by
    unfold chargeSI planckSI lightSI
    norm_num
  have hnum₂ : 2 * planckSI * lightSI ^ 5
      < 22529 * 10 ^ 31 * (667415 / 10 ^ 16 * (911855 / 10 ^ 4 * 10 ^ 9 * chargeSI) ^ 2) := by
    unfold chargeSI planckSI lightSI
    norm_num
  unfold gravityDialAtZ
  constructor
  · rw [lt_div_iff₀ hD]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlo (by norm_num)) hnum₁
  · rw [div_lt_iff₀ hD]
    exact lt_of_lt_of_le hnum₂ (mul_le_mul_of_nonneg_left hhi (by norm_num))

/-- `MG3` (`strongDial_window`). The strong dial at the reference rung. -/
theorem strongDial_window {αs : ℝ} (h₁ : 1171 / 10 ^ 4 ≤ αs) (h₂ : αs ≤ 1189 / 10 ^ 4) :
    1056 / 10 < 4 * Real.pi / αs ∧ 4 * Real.pi / αs < 1076 / 10 := by
  have hpos : (0 : ℝ) < αs := lt_of_lt_of_le (by norm_num) h₁
  have hπ₁ := Real.pi_gt_d4
  have hπ₂ := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_lt_iff₀ hpos]
    linarith

/-- The windows of the two electroweak numbers at the mass of the Z, in the scheme of the running:
the inverse fine-structure constant `127.930(8)` and the square of the sine of the weak angle
`0.23129(4)`. -/
structure ElectroweakWindows (αinv s2 : ℝ) : Prop where
  /-- the inverse fine-structure constant at the mass of the Z, from below -/
  αinv_lo : 127922 / 10 ^ 3 ≤ αinv
  /-- the inverse fine-structure constant at the mass of the Z, from above -/
  αinv_hi : αinv ≤ 127938 / 10 ^ 3
  /-- the square of the sine of the weak angle, from below -/
  s2_lo : 23125 / 10 ^ 5 ≤ s2
  /-- the square of the sine of the weak angle, from above -/
  s2_hi : s2 ≤ 23133 / 10 ^ 5

/-- The dial of the hypercharge coupling at the reference rung, in the normalisation in which the
three dials are compared: `y₁ = 4π (3/5) (1 − ŝ²) α̂⁻¹`. -/
def hyperchargeDial (αinv s2 : ℝ) : ℝ := 4 * Real.pi * (3 / 5 * ((1 - s2) * αinv))

/-- The dial of the weak coupling at the reference rung: `y₂ = 4π ŝ² α̂⁻¹`. -/
def weakDial (αinv s2 : ℝ) : ℝ := 4 * Real.pi * (s2 * αinv)

/-- `MG7` (`electromagneticDial_eq`). The combination `(5/3) y₁ + y₂` of the two electroweak dials
is the electromagnetic dial `4π α̂⁻¹`. -/
theorem electromagneticDial_eq (αinv s2 : ℝ) :
    5 / 3 * hyperchargeDial αinv s2 + weakDial αinv s2 = 4 * Real.pi * αinv := by
  unfold hyperchargeDial weakDial
  ring

/-- `MG7` (`hyperchargeDial_window`). The hypercharge dial at the reference rung. -/
theorem hyperchargeDial_window {αinv s2 : ℝ} (he : ElectroweakWindows αinv s2) :
    7413 / 10 < hyperchargeDial αinv s2 ∧ hyperchargeDial αinv s2 < 7416 / 10 := by
  have hπ₁ := Real.pi_gt_d4
  have hπ₂ := Real.pi_lt_d4
  have ht₁ : (76867 / 10 ^ 5 : ℝ) ≤ 1 - s2 := by linarith [he.s2_hi]
  have ht₂ : 1 - s2 ≤ (76875 / 10 ^ 5 : ℝ) := by linarith [he.s2_lo]
  have ht0 : (0 : ℝ) ≤ 1 - s2 := le_trans (by norm_num) ht₁
  have ha0 : (0 : ℝ) ≤ αinv := le_trans (by norm_num) he.αinv_lo
  have hz₁ : (76867 / 10 ^ 5 * (127922 / 10 ^ 3) : ℝ) ≤ (1 - s2) * αinv :=
    mul_le_mul_of_nonneg' ht₁ he.αinv_lo (by norm_num) ht0
  have hz₂ : (1 - s2) * αinv ≤ (76875 / 10 ^ 5 * (127938 / 10 ^ 3) : ℝ) :=
    mul_le_mul_of_nonneg' ht₂ he.αinv_hi ha0 (by norm_num)
  have hzpos : (0 : ℝ) < (1 - s2) * αinv := lt_of_lt_of_le (by norm_num) hz₁
  have hlo : (3.1415 : ℝ) * (76867 / 10 ^ 5 * (127922 / 10 ^ 3))
      < Real.pi * ((1 - s2) * αinv) :=
    mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hπ₁ hz₁ (by norm_num) Real.pi_pos.le
  have hhi : Real.pi * ((1 - s2) * αinv)
      < 3.1416 * (76875 / 10 ^ 5 * (127938 / 10 ^ 3)) :=
    mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hπ₂ hz₂ hzpos (by norm_num)
  have e : hyperchargeDial αinv s2 = 12 / 5 * (Real.pi * ((1 - s2) * αinv)) := by
    unfold hyperchargeDial
    ring
  have hnum₁ : (7413 / 10 : ℝ) < 12 / 5 * (3.1415 * (76867 / 10 ^ 5 * (127922 / 10 ^ 3))) := by
    norm_num
  have hnum₂ : (12 / 5 * (3.1416 * (76875 / 10 ^ 5 * (127938 / 10 ^ 3))) : ℝ) < 7416 / 10 := by
    norm_num
  rw [e]
  constructor <;> linarith

/-- `MG7` (`weakDial_window`). The weak dial at the reference rung. -/
theorem weakDial_window {αinv s2 : ℝ} (he : ElectroweakWindows αinv s2) :
    3717 / 10 < weakDial αinv s2 ∧ weakDial αinv s2 < 37195 / 100 := by
  have hπ₁ := Real.pi_gt_d4
  have hπ₂ := Real.pi_lt_d4
  have hs0 : (0 : ℝ) ≤ s2 := le_trans (by norm_num) he.s2_lo
  have ha0 : (0 : ℝ) ≤ αinv := le_trans (by norm_num) he.αinv_lo
  have hz₁ : (23125 / 10 ^ 5 * (127922 / 10 ^ 3) : ℝ) ≤ s2 * αinv :=
    mul_le_mul_of_nonneg' he.s2_lo he.αinv_lo (by norm_num) hs0
  have hz₂ : s2 * αinv ≤ (23133 / 10 ^ 5 * (127938 / 10 ^ 3) : ℝ) :=
    mul_le_mul_of_nonneg' he.s2_hi he.αinv_hi ha0 (by norm_num)
  have hzpos : (0 : ℝ) < s2 * αinv := lt_of_lt_of_le (by norm_num) hz₁
  have hlo : (3.1415 : ℝ) * (23125 / 10 ^ 5 * (127922 / 10 ^ 3)) < Real.pi * (s2 * αinv) :=
    mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hπ₁ hz₁ (by norm_num) Real.pi_pos.le
  have hhi : Real.pi * (s2 * αinv) < 3.1416 * (23133 / 10 ^ 5 * (127938 / 10 ^ 3)) :=
    mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hπ₂ hz₂ hzpos (by norm_num)
  have e : weakDial αinv s2 = 4 * (Real.pi * (s2 * αinv)) := by
    unfold weakDial
    ring
  have hnum₁ : (3717 / 10 : ℝ) < 4 * (3.1415 * (23125 / 10 ^ 5 * (127922 / 10 ^ 3))) := by
    norm_num
  have hnum₂ : (4 * (3.1416 * (23133 / 10 ^ 5 * (127938 / 10 ^ 3))) : ℝ) < 37195 / 100 := by
    norm_num
  rw [e]
  constructor <;> linarith

/-! ### The signs of the gap at the rungs 74 to 77 -/

theorem gap_slope7_at_74_neg {y R : ℝ} (hy : y < 1076 / 10) (hR : 22524 * 10 ^ 31 < R) :
    meetingGap y 7 R 74 < 0 := by
  have he : (2.7182818286 : ℝ)⁻¹ ^ 74 ≤ Real.exp (-74) := by
    exact_mod_cast le_exp_neg_natCast 74
  have hnum : (1076 / 10 + 7 * 74 : ℝ) < 22524 * 10 ^ 31 * (2.7182818286 : ℝ)⁻¹ ^ 74 := by
    norm_num
  have hR0 : (0 : ℝ) ≤ R := le_trans (by norm_num) hR.le
  have hmul : 22524 * 10 ^ 31 * (2.7182818286 : ℝ)⁻¹ ^ 74 ≤ R * Real.exp (-74) :=
    mul_le_mul hR.le he (by positivity) hR0
  unfold meetingGap
  linarith

theorem gap_slope7_at_75_pos {y R : ℝ} (hy : 1056 / 10 < y) (hR : R < 22529 * 10 ^ 31) :
    0 < meetingGap y 7 R 75 := by
  have he : Real.exp (-75) ≤ (2.7182818283 : ℝ)⁻¹ ^ 75 := by
    exact_mod_cast exp_neg_natCast_le 75
  have hnum : 22529 * 10 ^ 31 * (2.7182818283 : ℝ)⁻¹ ^ 75 < (1056 / 10 + 7 * 75 : ℝ) := by
    norm_num
  have hmul : R * Real.exp (-75) ≤ 22529 * 10 ^ 31 * (2.7182818283 : ℝ)⁻¹ ^ 75 :=
    mul_le_mul hR.le he (Real.exp_pos _).le (by norm_num)
  unfold meetingGap
  linarith

theorem gap_slope3_at_75_neg {y R : ℝ} (hy : y < 1076 / 10) (hR : 22524 * 10 ^ 31 < R) :
    meetingGap y 3 R 75 < 0 := by
  have he : (2.7182818286 : ℝ)⁻¹ ^ 75 ≤ Real.exp (-75) := by
    exact_mod_cast le_exp_neg_natCast 75
  have hnum : (1076 / 10 + 3 * 75 : ℝ) < 22524 * 10 ^ 31 * (2.7182818286 : ℝ)⁻¹ ^ 75 := by
    norm_num
  have hR0 : (0 : ℝ) ≤ R := le_trans (by norm_num) hR.le
  have hmul : 22524 * 10 ^ 31 * (2.7182818286 : ℝ)⁻¹ ^ 75 ≤ R * Real.exp (-75) :=
    mul_le_mul hR.le he (by positivity) hR0
  unfold meetingGap
  linarith

theorem gap_slope3_at_76_pos {y R : ℝ} (hy : 1056 / 10 < y) (hR : R < 22529 * 10 ^ 31) :
    0 < meetingGap y 3 R 76 := by
  have he : Real.exp (-76) ≤ (2.7182818283 : ℝ)⁻¹ ^ 76 := by
    exact_mod_cast exp_neg_natCast_le 76
  have hnum : 22529 * 10 ^ 31 * (2.7182818283 : ℝ)⁻¹ ^ 76 < (1056 / 10 + 3 * 76 : ℝ) := by
    norm_num
  have hmul : R * Real.exp (-76) ≤ 22529 * 10 ^ 31 * (2.7182818283 : ℝ)⁻¹ ^ 76 :=
    mul_le_mul hR.le he (Real.exp_pos _).le (by norm_num)
  unfold meetingGap
  linarith

theorem gap_at_74_neg_of_slope_le {y c R : ℝ} (hc : c ≤ 11) (hy : y < 1076 / 10)
    (hR : 22524 * 10 ^ 31 < R) : meetingGap y c R 74 < 0 := by
  have he : (2.7182818286 : ℝ)⁻¹ ^ 74 ≤ Real.exp (-74) := by
    exact_mod_cast le_exp_neg_natCast 74
  have hnum : (1076 / 10 + 11 * 74 : ℝ) < 22524 * 10 ^ 31 * (2.7182818286 : ℝ)⁻¹ ^ 74 := by
    norm_num
  have hR0 : (0 : ℝ) ≤ R := le_trans (by norm_num) hR.le
  have hmul : 22524 * 10 ^ 31 * (2.7182818286 : ℝ)⁻¹ ^ 74 ≤ R * Real.exp (-74) :=
    mul_le_mul hR.le he (by positivity) hR0
  unfold meetingGap
  linarith

theorem gap_at_77_pos_of_slope_nonneg {y c R : ℝ} (hc : 0 ≤ c) (hy : 1056 / 10 < y)
    (hR : R < 22529 * 10 ^ 31) : 0 < meetingGap y c R 77 := by
  have he : Real.exp (-77) ≤ (2.7182818283 : ℝ)⁻¹ ^ 77 := by
    exact_mod_cast exp_neg_natCast_le 77
  have hnum : 22529 * 10 ^ 31 * (2.7182818283 : ℝ)⁻¹ ^ 77 < (1056 / 10 : ℝ) := by
    norm_num
  have hmul : R * Real.exp (-77) ≤ 22529 * 10 ^ 31 * (2.7182818283 : ℝ)⁻¹ ^ 77 :=
    mul_le_mul hR.le he (Real.exp_pos _).le (by norm_num)
  unfold meetingGap
  linarith

/-! ### The strong coupling and gravity -/

/-- `MG4` (`strong_meets_gravity_standardModel_slope`). THE STRONG COUPLING AND GRAVITY, with the
strong slope of the Standard Model: the meeting is between the rungs 74 and 75, and the inverse
strong coupling there is between `49.6` and `50.4`. -/
theorem strong_meets_gravity_standardModel_slope {αs G MZ σ : ℝ}
    (hw : MeasuredWindows αs G MZ)
    (hσ : 4 * Real.pi / αs + 7 * σ = gravityDialAtZ G MZ * Real.exp (-σ)) :
    74 < σ ∧ σ < 75 ∧ 496 / 10 < (4 * Real.pi / αs + 7 * σ) / (4 * Real.pi)
      ∧ (4 * Real.pi / αs + 7 * σ) / (4 * Real.pi) < 504 / 10 := by
  obtain ⟨hy₁, hy₂⟩ := strongDial_window hw.αs_lo hw.αs_hi
  obtain ⟨hR₁, hR₂⟩ := gravityDialAtZ_window hw.G_lo hw.G_hi hw.MZ_lo hw.MZ_hi
  have hRpos : 0 < gravityDialAtZ G MZ := lt_trans (by norm_num) hR₁
  obtain ⟨h74, h75⟩ := meeting_mem_Ioo (by norm_num) hRpos (gap_slope7_at_74_neg hy₂ hR₁)
    (gap_slope7_at_75_pos hy₁ hR₂) hσ
  have hπ₁ := Real.pi_gt_d4
  have hπ₂ := Real.pi_lt_d4
  have hπpos : (0 : ℝ) < 4 * Real.pi := by positivity
  refine ⟨h74, h75, ?_, ?_⟩
  · rw [lt_div_iff₀ hπpos]
    linarith
  · rw [div_lt_iff₀ hπpos]
    linarith

/-- `MG4` (`strong_meets_gravity_supersymmetric_slope`). The same with the strong slope of the
supersymmetric completion: the meeting is between the rungs 75 and 76, and the inverse strong
coupling there is between `26.3` and `26.8`. -/
theorem strong_meets_gravity_supersymmetric_slope {αs G MZ σ : ℝ}
    (hw : MeasuredWindows αs G MZ)
    (hσ : 4 * Real.pi / αs + 3 * σ = gravityDialAtZ G MZ * Real.exp (-σ)) :
    75 < σ ∧ σ < 76 ∧ 263 / 10 < (4 * Real.pi / αs + 3 * σ) / (4 * Real.pi)
      ∧ (4 * Real.pi / αs + 3 * σ) / (4 * Real.pi) < 268 / 10 := by
  obtain ⟨hy₁, hy₂⟩ := strongDial_window hw.αs_lo hw.αs_hi
  obtain ⟨hR₁, hR₂⟩ := gravityDialAtZ_window hw.G_lo hw.G_hi hw.MZ_lo hw.MZ_hi
  have hRpos : 0 < gravityDialAtZ G MZ := lt_trans (by norm_num) hR₁
  obtain ⟨h75, h76⟩ := meeting_mem_Ioo (by norm_num) hRpos (gap_slope3_at_75_neg hy₂ hR₁)
    (gap_slope3_at_76_pos hy₁ hR₂) hσ
  have hπ₁ := Real.pi_gt_d4
  have hπ₂ := Real.pi_lt_d4
  have hπpos : (0 : ℝ) < 4 * Real.pi := by positivity
  refine ⟨h75, h76, ?_, ?_⟩
  · rw [lt_div_iff₀ hπpos]
    linarith
  · rw [div_lt_iff₀ hπpos]
    linarith

/-- `MG6` (`strong_rungs_from_gapRung_to_gravity`). For the strong dial with the slope `7` the
meeting with gravity is between `89` and `90.4` rungs above the rung at which the dial
vanishes. -/
theorem strong_rungs_from_gapRung_to_gravity {αs G MZ σ : ℝ} (hw : MeasuredWindows αs G MZ)
    (hσ : 4 * Real.pi / αs + 7 * σ = gravityDialAtZ G MZ * Real.exp (-σ)) :
    89 < σ - gapRung (4 * Real.pi / αs) 7 ∧ σ - gapRung (4 * Real.pi / αs) 7 < 904 / 10 := by
  obtain ⟨h74, h75, -, -⟩ := strong_meets_gravity_standardModel_slope hw hσ
  obtain ⟨hy₁, hy₂⟩ := strongDial_window hw.αs_lo hw.αs_hi
  unfold gapRung
  constructor <;> linarith

/-! ### The three do not meet gravity at one rung with these slopes -/

/-- `MG5` (`no_common_meeting_standardModel_slopes`). If the three gauge dials met gravity at one
rung with the one-loop slopes of the Standard Model, the inverse fine-structure constant at the
mass of the Z would be above `153`. -/
theorem no_common_meeting_standardModel_slopes {αs G MZ y₁ y₂ σ : ℝ}
    (hw : MeasuredWindows αs G MZ)
    (h₃ : 4 * Real.pi / αs + 7 * σ = gravityDialAtZ G MZ * Real.exp (-σ))
    (h₁ : y₁ - 41 / 10 * σ = gravityDialAtZ G MZ * Real.exp (-σ))
    (h₂ : y₂ + 19 / 6 * σ = gravityDialAtZ G MZ * Real.exp (-σ)) :
    153 < (5 / 3 * y₁ + y₂) / (4 * Real.pi) := by
  obtain ⟨h74, -, -, -⟩ := strong_meets_gravity_standardModel_slope hw h₃
  obtain ⟨hy₁, -⟩ := strongDial_window hw.αs_lo hw.αs_hi
  have hπ₂ := Real.pi_lt_d4
  have hπpos : (0 : ℝ) < 4 * Real.pi := by positivity
  rw [lt_div_iff₀ hπpos]
  linarith

/-- `MG5` (`no_common_meeting_supersymmetric_slopes`). If the three gauge dials met gravity at one
rung with the one-loop slopes of the supersymmetric completion, the inverse fine-structure
constant at the mass of the Z would be above `141`. -/
theorem no_common_meeting_supersymmetric_slopes {αs G MZ y₁ y₂ σ : ℝ}
    (hw : MeasuredWindows αs G MZ)
    (h₃ : 4 * Real.pi / αs + 3 * σ = gravityDialAtZ G MZ * Real.exp (-σ))
    (h₁ : y₁ - 33 / 5 * σ = gravityDialAtZ G MZ * Real.exp (-σ))
    (h₂ : y₂ - σ = gravityDialAtZ G MZ * Real.exp (-σ)) :
    141 < (5 / 3 * y₁ + y₂) / (4 * Real.pi) := by
  obtain ⟨h75, -, -, -⟩ := strong_meets_gravity_supersymmetric_slope hw h₃
  obtain ⟨hy₁, -⟩ := strongDial_window hw.αs_lo hw.αs_hi
  have hπ₂ := Real.pi_lt_d4
  have hπpos : (0 : ℝ) < 4 * Real.pi := by positivity
  rw [lt_div_iff₀ hπpos]
  linarith

/-! ### What a common meeting asks of the slopes -/

/-- `MG7` (`slopes_of_common_meeting`). WHAT A COMMON MEETING ASKS OF THE SLOPES. If the three
gauge dials, at their measured values at the reference rung, meet gravity at one rung with
constant slopes `−b₁`, `−b₂` and `c = −b₃`, the strong slope `c` between `0` and `11`, then the
rung is between 74 and 77 and the two differences of slopes lie in fixed windows: `b₁ − b₃`
between `8.2` and `8.6`, `b₂ − b₃` between `3.4` and `3.6`. -/
theorem slopes_of_common_meeting {αs G MZ αinv s2 b₁ b₂ c σ : ℝ}
    (hw : MeasuredWindows αs G MZ) (he : ElectroweakWindows αinv s2)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 11)
    (h₃ : 4 * Real.pi / αs + c * σ = gravityDialAtZ G MZ * Real.exp (-σ))
    (h₁ : hyperchargeDial αinv s2 - b₁ * σ = gravityDialAtZ G MZ * Real.exp (-σ))
    (h₂ : weakDial αinv s2 - b₂ * σ = gravityDialAtZ G MZ * Real.exp (-σ)) :
    74 < σ ∧ σ < 77 ∧ 82 / 10 < b₁ + c ∧ b₁ + c < 86 / 10
      ∧ 34 / 10 < b₂ + c ∧ b₂ + c < 36 / 10 := by
  obtain ⟨hy₁, hy₂⟩ := strongDial_window hw.αs_lo hw.αs_hi
  obtain ⟨hR₁, hR₂⟩ := gravityDialAtZ_window hw.G_lo hw.G_hi hw.MZ_lo hw.MZ_hi
  obtain ⟨hu₁, hu₂⟩ := hyperchargeDial_window he
  obtain ⟨hv₁, hv₂⟩ := weakDial_window he
  have hRpos : 0 < gravityDialAtZ G MZ := lt_trans (by norm_num) hR₁
  obtain ⟨h74, h77⟩ := meeting_mem_Ioo hc₀ hRpos (gap_at_74_neg_of_slope_le hc₁ hy₂ hR₁)
    (gap_at_77_pos_of_slope_nonneg hc₀ hy₁ hR₂) h₃
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have e₁ : (b₁ + c) * σ = hyperchargeDial αinv s2 - 4 * Real.pi / αs := by
    have hring : (b₁ + c) * σ = b₁ * σ + c * σ := by ring
    linarith
  have e₂ : (b₂ + c) * σ = weakDial αinv s2 - 4 * Real.pi / αs := by
    have hring : (b₂ + c) * σ = b₂ * σ + c * σ := by ring
    linarith
  refine ⟨h74, h77, ?_, ?_, ?_, ?_⟩
  · by_contra h
    have h' : (b₁ + c) * σ ≤ 82 / 10 * σ := mul_le_mul_of_nonneg_right (not_lt.mp h) hσ0
    linarith
  · by_contra h
    have h' : 86 / 10 * σ ≤ (b₁ + c) * σ := mul_le_mul_of_nonneg_right (not_lt.mp h) hσ0
    linarith
  · by_contra h
    have h' : (b₂ + c) * σ ≤ 34 / 10 * σ := mul_le_mul_of_nonneg_right (not_lt.mp h) hσ0
    linarith
  · by_contra h
    have h' : 36 / 10 * σ ≤ (b₂ + c) * σ := mul_le_mul_of_nonneg_right (not_lt.mp h) hσ0
    linarith

/-- `MG7` (`standardModel_slopes_contradict_the_measured_dials`). With the one-loop slopes of the
Standard Model the measured dials contradict a common meeting with gravity: the differences of
slopes are `111/10` and `23/6`, outside the two windows. -/
theorem standardModel_slopes_contradict_the_measured_dials {αs G MZ αinv s2 σ : ℝ}
    (hw : MeasuredWindows αs G MZ) (he : ElectroweakWindows αinv s2)
    (h₃ : 4 * Real.pi / αs + 7 * σ = gravityDialAtZ G MZ * Real.exp (-σ))
    (h₁ : hyperchargeDial αinv s2 - 41 / 10 * σ = gravityDialAtZ G MZ * Real.exp (-σ))
    (h₂ : weakDial αinv s2 + 19 / 6 * σ = gravityDialAtZ G MZ * Real.exp (-σ)) : False := by
  have h₂' : weakDial αinv s2 - -(19 / 6) * σ = gravityDialAtZ G MZ * Real.exp (-σ) := by
    linarith
  obtain ⟨-, -, -, h, -, -⟩ :=
    slopes_of_common_meeting hw he (by norm_num) (by norm_num) h₃ h₁ h₂'
  norm_num at h

/-- `MG7` (`supersymmetric_slopes_contradict_the_measured_dials`). With the one-loop slopes of the
supersymmetric completion the measured dials contradict a common meeting with gravity: the
differences of slopes are `48/5` and `4`, outside the two windows. -/
theorem supersymmetric_slopes_contradict_the_measured_dials {αs G MZ αinv s2 σ : ℝ}
    (hw : MeasuredWindows αs G MZ) (he : ElectroweakWindows αinv s2)
    (h₃ : 4 * Real.pi / αs + 3 * σ = gravityDialAtZ G MZ * Real.exp (-σ))
    (h₁ : hyperchargeDial αinv s2 - 33 / 5 * σ = gravityDialAtZ G MZ * Real.exp (-σ))
    (h₂ : weakDial αinv s2 - σ = gravityDialAtZ G MZ * Real.exp (-σ)) : False := by
  have h₂' : weakDial αinv s2 - 1 * σ = gravityDialAtZ G MZ * Real.exp (-σ) := by
    linarith
  obtain ⟨-, -, -, h, -, -⟩ :=
    slopes_of_common_meeting hw he (by norm_num) (by norm_num) h₃ h₁ h₂'
  norm_num at h

end

end Aperanton.MeetingOfTheGaugeCouplingsWithGravityOnTheLadder
