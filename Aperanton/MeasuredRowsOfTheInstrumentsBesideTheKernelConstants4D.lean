/-
  Aperanton.MeasuredRowsOfTheInstrumentsBesideTheKernelConstants4D
  The measured rows the paper cites, held in the library digit for digit, and set beside the
  constants and the exact values of the kernel: the readings of the one-loop instrument at
  fourteen sides; the published rows of the bare coupling at a fixed finite-volume coupling,
  of its step scaling function and of its pairs at one bare coupling; the rows of the sampler
  of the same scheme; the published rows of the string tension; the largest slopes of the swap
  defect and the couplings at which it reaches its levels.
-/
import Aperanton.AnalyticHalfOfTheLawOfTheLogarithmOfTheOneLoopChargedPart4D

set_option linter.style.header false

/-!
# The measured rows of the instruments beside the kernel's constants

## What it binds
Nine records of III, each named in `sourceRecords` with the identifier `git hash-object`
gives its bytes: the three records of the one-loop instrument (`unb_oneloop`), the tables
`s4_table.txt`, `s5_table.txt` and `s5_more.txt` of the scan of the logarithmic slope
(`logslope`), the tables `peaks.tab.txt` and `levels.tab.txt` of the swap defect (`a1_diag`),
and the record of the sampler of the boundary-field coupling. Every number of a record is a
value of a table of this module, digit for digit. The kernel's objects it is set beside: the
one-loop step `su2OneLoopStep` of root 121, the exact reading `oneLoopBackgroundShift 4` and
the neutral part `oneLoopNeutralPart` of root 1247.

## What it proves
* `MR1` (`su2OneLoopStep_lt`, `su2OneLoopStep_gt`): `128755/10⁶ < su2OneLoopStep <
  128757/10⁶`, from Mathlib's bounds of `π` and of `log 2`.
* `MR2` (the tables `ol…`, `oneLoopReading`): the sixteen records of the one-loop instrument.
  In every record the neutral part is `−1/4`, the reading is the sum of its three parts within
  `10⁻⁶`, the extrapolated value is within `10⁻⁶` of the reading, and the residual of the
  Feynman identity is at most `10⁻¹⁸`. The reading at side 4 is within `10⁻⁶` of the kernel's
  exact value `−30353/25088`, and the extrapolated value within `10⁻⁸`. The neutral part is
  the kernel's at every even side. The differences of the reading between a side and its
  double, at eleven sides, each with its distance to `−2 · su2OneLoopStep`.
* `MR3` (the tables `s5…`, `sig…`, `pair…`): the published rows of the bare coupling at five
  levels of a finite-volume coupling. The six gains between a side and its double, each above
  `2 · su2OneLoopStep`. The nineteen slopes of `4/ḡ²` in the bare coupling at one side between
  neighbouring levels: each in `[106/100, 134/100]`, and at one pair of levels the largest over
  the sides is at most `1103/1000` of the smallest. The four published values of the step
  scaling function, each within two of its errors of the published two-loop value; the values
  the record of the scan printed from the library's two constants, each within `1/100` of the
  published two-loop value. The twenty drops of `4/ḡ²` under a doubling at one bare coupling,
  each in `[2869/10⁴, 3937/10⁴]`, hence above `2 · su2OneLoopStep`.
* `MR4` (the tables `own…`, `uOne…`, `five…`, `mixed…`): the rows of the sampler. For the
  circle group the couplings at the sides 4 and 8 agree within the sum of their errors. For
  `SU(2)` at the four couplings from 2.50 the drop from side 4 to side 8 exceeds four times the
  sum of its errors and exceeds `2 · su2OneLoopStep`. At the four cells the published table
  reaches, the sampler is within three of its errors of the table. In five dimensions the side
  times the coupling grows. The record's first known answer missed its tolerance.
* `MR5` (the tables `s4…`): the seven published rows of the string tension; the scale falls
  as the coupling rises.
* `MR6` (the tables `pk…`, `lv…`, `lvTwo…`): the largest slopes of the swap defect at the
  sides 2, 3, 4 for `SU(2)` and for the circle group, and the couplings at which the defect
  reaches seven levels. For `SU(2)` the largest slopes at the sides 3 and 4 agree within the
  sum of their errors; for the circle group each step of the side raises the largest slope by
  more than five times the sum of the errors. At every level the defect crosses once on the
  grid, and the coupling of the crossing rises with the side.

## From which hypotheses
None. Every statement is arithmetic on the recorded rows, or a comparison of recorded rows
with a constant or an exact value of the kernel.

## What it does not state
No statement of this module is a statement about Wilson's measure. The rows are measurements
and published values; they corroborate, and no theorem of the library takes one as a premise.

## The domain of the theorems
The rows the records hold; a table returns `0` outside them.
-/

set_option autoImplicit false

open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.Klitys

namespace Aperanton.MeasuredRowsOfTheInstrumentsBesideTheKernelConstants4D

/-! ### The records -/

/-- The records this module holds, each with the identifier `git hash-object` gives its
bytes. -/
def sourceRecords : List (String × String) :=
  [("STDLIB/build/aperanton/unb_oneloop/known_answers.2026-11-21a.out",
    "0688a100f1bb35c28383b426d58d641c6e35d8f7"),
   ("STDLIB/build/aperanton/unb_oneloop/sides.2026-11-21a.out",
    "4d55197acde1c49c491a8b8e8eb98f2cea520bad"),
   ("STDLIB/build/aperanton/unb_oneloop/sides.2026-11-21b.out",
    "4a6ae40e85a71c36827e86ad017bc76fe6a251a1"),
   ("STDLIB/build/aperanton/logslope/s4_table.txt",
    "2235123a0c0bf1b436cbc24786a84c4b0ddd3c71"),
   ("STDLIB/build/aperanton/logslope/s5_table.txt",
    "4dc979783bde943a0754c855b74198ca191a9fc5"),
   ("STDLIB/build/aperanton/logslope/s5_more.txt",
    "fde1541a02a4700c291f600c5be7f7a8eb727204"),
   ("STDLIB/build/aperanton/a1_diag/peaks.tab.txt",
    "6679ff799294b84b588098971a6a698838fc133c"),
   ("STDLIB/build/aperanton/a1_diag/levels.tab.txt",
    "c9116c029ef267714f081dec13c9236c515a2a2d"),
   ("STDLIB/build/aperanton/brain_2026-11-25/7f0905c5-3870/scratch/test_pass77a.out.txt",
    "6afcfc143f21aebe7e0af816ceda28e3670949f3")]

/-- Nine records. -/
theorem sourceRecords_length : sourceRecords.length = 9 := rfl

/-! ### MR1. The one-loop step between two rationals -/

/-- `MR1` (`su2OneLoopStep_lt`). -/
theorem su2OneLoopStep_lt : su2OneLoopStep < 128757 / 1000000 := by
  rw [su2OneLoopStep_eq, div_lt_iff₀ (by positivity)]
  have hpi := Real.pi_gt_d6
  have hlog := Real.log_two_lt_d9
  have hpi2 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [hpi, Real.pi_pos]
  norm_num at hpi2 hlog ⊢
  linarith

/-- `MR1` (`su2OneLoopStep_gt`). -/
theorem su2OneLoopStep_gt : (128755 : ℝ) / 1000000 < su2OneLoopStep := by
  rw [su2OneLoopStep_eq, lt_div_iff₀ (by positivity)]
  have hpi := Real.pi_lt_d6
  have hlog := Real.log_two_gt_d9
  have hpi2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith [hpi, Real.pi_pos]
  norm_num at hpi2 hlog ⊢
  linarith

/-! ### MR2. The one-loop instrument -/

/-- The side of the record `i` of the one-loop instrument. -/
def olSide : ℕ → ℕ
  | 0 => 4
  | 1 => 6
  | 2 => 8
  | 3 => 10
  | 4 => 12
  | 5 => 16
  | 6 => 20
  | 7 => 16
  | 8 => 20
  | 9 => 24
  | 10 => 32
  | 11 => 40
  | 12 => 48
  | 13 => 64
  | 14 => 96
  | 15 => 128
  | _ => 0

/-- Its amplitude of the background. -/
def olEps : ℕ → ℚ
  | 0 => 1 / 100
  | 1 => 1 / 100
  | 2 => 1 / 100
  | 3 => 1 / 100
  | 4 => 1 / 100
  | 5 => 1 / 100
  | 6 => 1 / 100
  | 7 => 5 / 1000
  | 8 => 4 / 1000
  | 9 => 333333 / 100000000
  | 10 => 25 / 10000
  | 11 => 2 / 1000
  | 12 => 166667 / 100000000
  | 13 => 125 / 100000
  | 14 => 833333 / 1000000000
  | 15 => 625 / 1000000
  | _ => 0

/-- Its part of the charged vector. -/
def olVec : ℕ → ℚ
  | 0 => -977878 / 1000000
  | 1 => -1106268 / 1000000
  | 2 => -1204884 / 1000000
  | 3 => -1282389 / 1000000
  | 4 => -1345682 / 1000000
  | 5 => -1445118 / 1000000
  | 6 => -1521828 / 1000000
  | 7 => -1445118 / 1000000
  | 8 => -1521828 / 1000000
  | 9 => -1584260 / 1000000
  | 10 => -1682405 / 1000000
  | 11 => -1758295 / 1000000
  | 12 => -1820188 / 1000000
  | 13 => -1917697 / 1000000
  | 14 => -2054921 / 1000000
  | 15 => -2152194 / 1000000
  | _ => 0

/-- Its part of the ghost. -/
def olGh : ℕ → ℚ
  | 0 => 18017 / 1000000
  | 1 => -7349 / 1000000
  | 2 => -19129 / 1000000
  | 3 => -27149 / 1000000
  | 4 => -33433 / 1000000
  | 5 => -43153 / 1000000
  | 6 => -50635 / 1000000
  | 7 => -43153 / 1000000
  | 8 => -50635 / 1000000
  | 9 => -56740 / 1000000
  | 10 => -66380 / 1000000
  | 11 => -73869 / 1000000
  | 12 => -79995 / 1000000
  | 13 => -89674 / 1000000
  | 14 => -103336 / 1000000
  | 15 => -113039 / 1000000
  | _ => 0

/-- Its neutral part. -/
def olNeu : ℕ → ℚ
  | 0 => -250000 / 1000000
  | 1 => -250000 / 1000000
  | 2 => -250000 / 1000000
  | 3 => -250000 / 1000000
  | 4 => -250000 / 1000000
  | 5 => -250000 / 1000000
  | 6 => -250000 / 1000000
  | 7 => -250000 / 1000000
  | 8 => -250000 / 1000000
  | 9 => -250000 / 1000000
  | 10 => -250000 / 1000000
  | 11 => -250000 / 1000000
  | 12 => -250000 / 1000000
  | 13 => -250000 / 1000000
  | 14 => -250000 / 1000000
  | 15 => -250000 / 1000000
  | _ => 0

/-- Its reading. -/
def olTotal : ℕ → ℚ
  | 0 => -1209861 / 1000000
  | 1 => -1363617 / 1000000
  | 2 => -1474013 / 1000000
  | 3 => -1559539 / 1000000
  | 4 => -1629115 / 1000000
  | 5 => -1738271 / 1000000
  | 6 => -1822463 / 1000000
  | 7 => -1738271 / 1000000
  | 8 => -1822463 / 1000000
  | 9 => -1891000 / 1000000
  | 10 => -1998785 / 1000000
  | 11 => -2082164 / 1000000
  | 12 => -2150183 / 1000000
  | 13 => -2257371 / 1000000
  | 14 => -2408257 / 1000000
  | 15 => -2515232 / 1000000
  | _ => 0

/-- Its spin part. -/
def olSpin : ℕ → ℚ
  | 0 => -941845 / 1000000
  | 1 => -1120966 / 1000000
  | 2 => -1243142 / 1000000
  | 3 => -1336688 / 1000000
  | 4 => -1412548 / 1000000
  | 5 => -1531425 / 1000000
  | 6 => -1623098 / 1000000
  | 7 => -1531425 / 1000000
  | 8 => -1623098 / 1000000
  | 9 => -1697740 / 1000000
  | 10 => -1815165 / 1000000
  | 11 => -1906033 / 1000000
  | 12 => -1980179 / 1000000
  | 13 => -2097046 / 1000000
  | 14 => -2261593 / 1000000
  | 15 => -2378271 / 1000000
  | _ => 0

/-- Its orbital part. -/
def olOrb : ℕ → ℚ
  | 0 => -18017 / 1000000
  | 1 => 7349 / 1000000
  | 2 => 19129 / 1000000
  | 3 => 27149 / 1000000
  | 4 => 33433 / 1000000
  | 5 => 43153 / 1000000
  | 6 => 50635 / 1000000
  | 7 => 43153 / 1000000
  | 8 => 50635 / 1000000
  | 9 => 56740 / 1000000
  | 10 => 66380 / 1000000
  | 11 => 73869 / 1000000
  | 12 => 79995 / 1000000
  | 13 => 89674 / 1000000
  | 14 => 103336 / 1000000
  | 15 => 113039 / 1000000
  | _ => 0

/-- Its half commutator. -/
def olCommHalf : ℕ → ℚ
  | 0 => -714445 / 1000000
  | 1 => -757750 / 1000000
  | 2 => -787363 / 1000000
  | 3 => -810154 / 1000000
  | 4 => -828722 / 1000000
  | 5 => -857964 / 1000000
  | 6 => -880616 / 1000000
  | 7 => -857964 / 1000000
  | 8 => -880616 / 1000000
  | 9 => -899113 / 1000000
  | 10 => -928286 / 1000000
  | 11 => -950906 / 1000000
  | 12 => -969385 / 1000000
  | 13 => -998539 / 1000000
  | 14 => -1039626 / 1000000
  | 15 => -1068776 / 1000000
  | _ => 0

/-- Its free value `F0`. -/
def olF0 : ℕ → ℚ
  | 0 => 20508026826124 / 10000000000
  | 1 => 103687723953485 / 10000000000
  | 2 => 327652773762156 / 10000000000
  | 3 => 799902877645834 / 10000000000
  | 4 => 1658656899675269 / 10000000000
  | 5 => 5242132591444193 / 10000000000
  | 6 => 12798147725888276 / 10000000000
  | 7 => 5242132591444193 / 10000000000
  | 8 => 12798147725888276 / 10000000000
  | 9 => 26538218841745383 / 10000000000
  | 10 => 83873836328902852 / 10000000000
  | 11 => 204770081360846453 / 10000000000
  | 12 => 424611220757391344 / 10000000000
  | 13 => 1341981102071186118 / 10000000000
  | 14 => 6793779254003413786 / 10000000000
  | 15 => 21471697355399177930 / 10000000000
  | _ => 0

/-- Its raw value at the amplitude. -/
def olRawEps : ℕ → ℚ
  | 0 => -120986927 / 100000000
  | 1 => -136363429 / 100000000
  | 2 => -147404186 / 100000000
  | 3 => -155958234 / 100000000
  | 4 => -162917668 / 100000000
  | 5 => -173837886 / 100000000
  | 6 => -182262939 / 100000000
  | 7 => -173829827 / 100000000
  | 8 => -182248987 / 100000000
  | 9 => -189102648 / 100000000
  | 10 => -199881124 / 100000000
  | 11 => -208219014 / 100000000
  | 12 => -215020956 / 100000000
  | 13 => -225739732 / 100000000
  | 14 => -240828268 / 100000000
  | 15 => -251525829 / 100000000
  | _ => 0

/-- Its raw value at twice the amplitude. -/
def olRawTwoEps : ℕ → ℚ
  | 0 => -120989323 / 100000000
  | 1 => -136368535 / 100000000
  | 2 => -147412853 / 100000000
  | 3 => -155971370 / 100000000
  | 4 => -162936221 / 100000000
  | 5 => -173870184 / 100000000
  | 6 => -182312915 / 100000000
  | 7 => -173837886 / 100000000
  | 8 => -182256957 / 100000000
  | 9 => -189110568 / 100000000
  | 10 => -199888994 / 100000000
  | 11 => -208226860 / 100000000
  | 12 => -215028789 / 100000000
  | 13 => -225747552 / 100000000
  | 14 => -240836079 / 100000000
  | 15 => -251533636 / 100000000
  | _ => 0

/-- Its extrapolated value. -/
def olRichardson : ℕ → ℚ
  | 0 => -120986129 / 100000000
  | 1 => -136361727 / 100000000
  | 2 => -147401298 / 100000000
  | 3 => -155953855 / 100000000
  | 4 => -162911484 / 100000000
  | 5 => -173827121 / 100000000
  | 6 => -182246280 / 100000000
  | 7 => -173827140 / 100000000
  | 8 => -182246330 / 100000000
  | 9 => -189100007 / 100000000
  | 10 => -199878501 / 100000000
  | 11 => -208216399 / 100000000
  | 12 => -215018345 / 100000000
  | 13 => -225737125 / 100000000
  | 14 => -240825665 / 100000000
  | 15 => -251523227 / 100000000
  | _ => 0

/-- Its residual of the Feynman identity. -/
def olFeynman : ℕ → ℚ
  | 0 => 8674 / 10000000000000000000000
  | 1 => 0 / 1000
  | 2 => 4337 / 10000000000000000000000
  | 3 => 0 / 1000
  | 4 => 0 / 1000
  | 5 => 2168 / 10000000000000000000000
  | 6 => 2168 / 10000000000000000000000
  | 7 => 2168 / 10000000000000000000000
  | 8 => 2168 / 10000000000000000000000
  | 9 => 2168 / 10000000000000000000000
  | 10 => 0 / 1000
  | 11 => 0 / 1000
  | 12 => 2168 / 10000000000000000000000
  | 13 => 0 / 1000
  | 14 => 0 / 1000
  | 15 => 2168 / 10000000000000000000000
  | _ => 0

/-- The reading of the one-loop instrument at a side. -/
def oneLoopReading : ℕ → ℚ
  | 4 => -1209861 / 1000000
  | 6 => -1363617 / 1000000
  | 8 => -1474013 / 1000000
  | 10 => -1559539 / 1000000
  | 12 => -1629115 / 1000000
  | 16 => -1738271 / 1000000
  | 20 => -1822463 / 1000000
  | 24 => -1891000 / 1000000
  | 32 => -1998785 / 1000000
  | 40 => -2082164 / 1000000
  | 48 => -2150183 / 1000000
  | 64 => -2257371 / 1000000
  | 96 => -2408257 / 1000000
  | 128 => -2515232 / 1000000
  | _ => 0

/-- `MR2`. The neutral part is `−1/4` in every record. -/
theorem olNeu_eq :
    ∀ i < 16, olNeu i = -1 / 4 := by
  intro i hi
  interval_cases i <;> norm_num [olNeu]

/-- `MR2`. The reading is the sum of its three parts within `10⁻⁶`. -/
theorem olTotal_sum :
    ∀ i < 16, |olTotal i - (olVec i + olGh i + olNeu i)| ≤ 1 / 1000000 := by
  intro i hi
  interval_cases i <;> norm_num [abs_le, olTotal, olVec, olGh, olNeu]

/-- `MR2`. The reading is the sum of the spin, orbital and neutral parts within `2 · 10⁻⁶`. -/
theorem olTotal_split :
    ∀ i < 16, |olTotal i - (olSpin i + olOrb i + olNeu i)| ≤ 2 / 1000000 := by
  intro i hi
  interval_cases i <;> norm_num [abs_le, olTotal, olSpin, olOrb, olNeu]

/-- `MR2`. The extrapolated value is within `10⁻⁶` of the reading. -/
theorem olRichardson_near :
    ∀ i < 16, |olRichardson i - olTotal i| ≤ 1 / 1000000 := by
  intro i hi
  interval_cases i <;> norm_num [abs_le, olRichardson, olTotal]

/-- `MR2`. The residual of the Feynman identity is at most `10⁻¹⁸`. -/
theorem olFeynman_le :
    ∀ i < 16, 0 ≤ olFeynman i ∧ olFeynman i ≤ 1 / 1000000000000000000 := by
  intro i hi
  interval_cases i <;> norm_num [olFeynman]

/-- `MR2`. Every side is even and at least 4. -/
theorem olSide_even :
    ∀ i < 16, 2 ∣ olSide i ∧ 4 ≤ olSide i := by
  decide

/-- `MR2`. The table by side holds the reading of every record. -/
theorem oneLoopReading_olSide :
    ∀ i < 16, oneLoopReading (olSide i) = olTotal i := by
  intro i hi
  interval_cases i <;> norm_num [oneLoopReading, olSide, olTotal]

/-- `MR2`. The reading at side 4 is within `10⁻⁶` of the kernel's exact value. -/
theorem abs_oneLoopReading_four_sub_kernel_le :
    |((oneLoopReading 4 : ℚ) : ℝ) - oneLoopBackgroundShift 4| ≤ 1 / 1000000 := by
  rw [oneLoopBackgroundShift_four]
  norm_num [oneLoopReading, abs_le]

/-- `MR2`. The extrapolated value at side 4 is within `10⁻⁸` of the kernel's exact value. -/
theorem abs_olRichardson_four_sub_kernel_le :
    |((olRichardson 0 : ℚ) : ℝ) - oneLoopBackgroundShift 4| ≤ 1 / 100000000 := by
  rw [oneLoopBackgroundShift_four]
  norm_num [olRichardson, abs_le]

/-- `MR2`. The neutral part the records print is the kernel's at every even side from 4. -/
theorem neutral_reading_eq_kernel :
    ∀ M : ℕ, 2 ≤ M → ((-1 / 4 : ℚ) : ℝ) = oneLoopNeutralPart (2 * M) := by
  intro M hM
  rw [oneLoopNeutralPart_even M hM]
  norm_num

/-- `MR2`. The difference of the reading between the sides 4 and 8. -/
theorem oneLoopReading_double_4 :
    oneLoopReading 8 - oneLoopReading 4 = -33019 / 125000 := by
  norm_num [oneLoopReading]

/-- `MR2`. Its distance to `−2 · su2OneLoopStep`. -/
theorem abs_oneLoopReading_double_4_add_step_le :
    |((oneLoopReading 8 - oneLoopReading 4 : ℚ) : ℝ) + 2 * su2OneLoopStep|
      ≤ 333 / 50000 := by
  rw [oneLoopReading_double_4]
  have h1 := su2OneLoopStep_lt
  have h2 := su2OneLoopStep_gt
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- `MR2`. The difference of the reading between the sides 6 and 12. -/
theorem oneLoopReading_double_6 :
    oneLoopReading 12 - oneLoopReading 6 = -132749 / 500000 := by
  norm_num [oneLoopReading]

/-- `MR2`. Its distance to `−2 · su2OneLoopStep`. -/
theorem abs_oneLoopReading_double_6_add_step_le :
    |((oneLoopReading 12 - oneLoopReading 6 : ℚ) : ℝ) + 2 * su2OneLoopStep|
      ≤ 1 / 125 := by
  rw [oneLoopReading_double_6]
  have h1 := su2OneLoopStep_lt
  have h2 := su2OneLoopStep_gt
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- `MR2`. The difference of the reading between the sides 8 and 16. -/
theorem oneLoopReading_double_8 :
    oneLoopReading 16 - oneLoopReading 8 = -132129 / 500000 := by
  norm_num [oneLoopReading]

/-- `MR2`. Its distance to `−2 · su2OneLoopStep`. -/
theorem abs_oneLoopReading_double_8_add_step_le :
    |((oneLoopReading 16 - oneLoopReading 8 : ℚ) : ℝ) + 2 * su2OneLoopStep|
      ≤ 169 / 25000 := by
  rw [oneLoopReading_double_8]
  have h1 := su2OneLoopStep_lt
  have h2 := su2OneLoopStep_gt
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- `MR2`. The difference of the reading between the sides 10 and 20. -/
theorem oneLoopReading_double_10 :
    oneLoopReading 20 - oneLoopReading 10 = -65731 / 250000 := by
  norm_num [oneLoopReading]

/-- `MR2`. Its distance to `−2 · su2OneLoopStep`. -/
theorem abs_oneLoopReading_double_10_add_step_le :
    |((oneLoopReading 20 - oneLoopReading 10 : ℚ) : ℝ) + 2 * su2OneLoopStep|
      ≤ 543 / 100000 := by
  rw [oneLoopReading_double_10]
  have h1 := su2OneLoopStep_lt
  have h2 := su2OneLoopStep_gt
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- `MR2`. The difference of the reading between the sides 12 and 24. -/
theorem oneLoopReading_double_12 :
    oneLoopReading 24 - oneLoopReading 12 = -52377 / 200000 := by
  norm_num [oneLoopReading]

/-- `MR2`. Its distance to `−2 · su2OneLoopStep`. -/
theorem abs_oneLoopReading_double_12_add_step_le :
    |((oneLoopReading 24 - oneLoopReading 12 : ℚ) : ℝ) + 2 * su2OneLoopStep|
      ≤ 439 / 100000 := by
  rw [oneLoopReading_double_12]
  have h1 := su2OneLoopStep_lt
  have h2 := su2OneLoopStep_gt
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- `MR2`. The difference of the reading between the sides 16 and 32. -/
theorem oneLoopReading_double_16 :
    oneLoopReading 32 - oneLoopReading 16 = -130257 / 500000 := by
  norm_num [oneLoopReading]

/-- `MR2`. Its distance to `−2 · su2OneLoopStep`. -/
theorem abs_oneLoopReading_double_16_add_step_le :
    |((oneLoopReading 32 - oneLoopReading 16 : ℚ) : ℝ) + 2 * su2OneLoopStep|
      ≤ 151 / 50000 := by
  rw [oneLoopReading_double_16]
  have h1 := su2OneLoopStep_lt
  have h2 := su2OneLoopStep_gt
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- `MR2`. The difference of the reading between the sides 20 and 40. -/
theorem oneLoopReading_double_20 :
    oneLoopReading 40 - oneLoopReading 20 = -259701 / 1000000 := by
  norm_num [oneLoopReading]

/-- `MR2`. Its distance to `−2 · su2OneLoopStep`. -/
theorem abs_oneLoopReading_double_20_add_step_le :
    |((oneLoopReading 40 - oneLoopReading 20 : ℚ) : ℝ) + 2 * su2OneLoopStep|
      ≤ 221 / 100000 := by
  rw [oneLoopReading_double_20]
  have h1 := su2OneLoopStep_lt
  have h2 := su2OneLoopStep_gt
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- `MR2`. The difference of the reading between the sides 24 and 48. -/
theorem oneLoopReading_double_24 :
    oneLoopReading 48 - oneLoopReading 24 = -259183 / 1000000 := by
  norm_num [oneLoopReading]

/-- `MR2`. Its distance to `−2 · su2OneLoopStep`. -/
theorem abs_oneLoopReading_double_24_add_step_le :
    |((oneLoopReading 48 - oneLoopReading 24 : ℚ) : ℝ) + 2 * su2OneLoopStep|
      ≤ 169 / 100000 := by
  rw [oneLoopReading_double_24]
  have h1 := su2OneLoopStep_lt
  have h2 := su2OneLoopStep_gt
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- `MR2`. The difference of the reading between the sides 32 and 64. -/
theorem oneLoopReading_double_32 :
    oneLoopReading 64 - oneLoopReading 32 = -129293 / 500000 := by
  norm_num [oneLoopReading]

/-- `MR2`. Its distance to `−2 · su2OneLoopStep`. -/
theorem abs_oneLoopReading_double_32_add_step_le :
    |((oneLoopReading 64 - oneLoopReading 32 : ℚ) : ℝ) + 2 * su2OneLoopStep|
      ≤ 109 / 100000 := by
  rw [oneLoopReading_double_32]
  have h1 := su2OneLoopStep_lt
  have h2 := su2OneLoopStep_gt
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- `MR2`. The difference of the reading between the sides 48 and 96. -/
theorem oneLoopReading_double_48 :
    oneLoopReading 96 - oneLoopReading 48 = -129037 / 500000 := by
  norm_num [oneLoopReading]

/-- `MR2`. Its distance to `−2 · su2OneLoopStep`. -/
theorem abs_oneLoopReading_double_48_add_step_le :
    |((oneLoopReading 96 - oneLoopReading 48 : ℚ) : ℝ) + 2 * su2OneLoopStep|
      ≤ 29 / 50000 := by
  rw [oneLoopReading_double_48]
  have h1 := su2OneLoopStep_lt
  have h2 := su2OneLoopStep_gt
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- `MR2`. The difference of the reading between the sides 64 and 128. -/
theorem oneLoopReading_double_64 :
    oneLoopReading 128 - oneLoopReading 64 = -257861 / 1000000 := by
  norm_num [oneLoopReading]

/-- `MR2`. Its distance to `−2 · su2OneLoopStep`. -/
theorem abs_oneLoopReading_double_64_add_step_le :
    |((oneLoopReading 128 - oneLoopReading 64 : ℚ) : ℝ) + 2 * su2OneLoopStep|
      ≤ 37 / 100000 := by
  rw [oneLoopReading_double_64]
  have h1 := su2OneLoopStep_lt
  have h2 := su2OneLoopStep_gt
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-! ### MR3. The bare coupling at a fixed finite-volume coupling -/

/-- The level `k` of the finite-volume coupling: `4.765, 3.550, 2.840, 2.380, 2.037`. -/
def s5Level : ℕ → ℚ
  | 0 => 4765 / 1000
  | 1 => 3550 / 1000
  | 2 => 2840 / 1000
  | 3 => 2380 / 1000
  | 4 => 2037 / 1000
  | _ => 0

/-- The bare coupling at which the box of side `L` has the level `k` (Wilson's coupling). -/
def s5Beta : ℕ → ℕ → ℚ
  | 0, 6 => 25752 / 10000
  | 0, 7 => 26376 / 10000
  | 0, 8 => 26957 / 10000
  | 0, 10 => 27824 / 10000
  | 0, 12 => 28485 / 10000
  | 0, 14 => 29102 / 10000
  | 1, 5 => 27124 / 10000
  | 1, 6 => 27938 / 10000
  | 1, 7 => 28598 / 10000
  | 1, 8 => 29115 / 10000
  | 1, 10 => 30071 / 10000
  | 2, 5 => 29568 / 10000
  | 2, 6 => 30379 / 10000
  | 2, 7 => 30961 / 10000
  | 2, 8 => 31564 / 10000
  | 2, 10 => 32433 / 10000
  | 3, 5 => 31898 / 10000
  | 3, 6 => 32751 / 10000
  | 3, 7 => 33428 / 10000
  | 3, 8 => 34009 / 10000
  | 3, 10 => 35000 / 10000
  | 4, 5 => 34564 / 10000
  | 4, 6 => 35408 / 10000
  | 4, 7 => 36045 / 10000
  | 4, 8 => 36566 / 10000
  | 4, 10 => 37425 / 10000
  | _, _ => 0

/-- Its error. -/
def s5Err : ℕ → ℕ → ℚ
  | 0, 6 => 28 / 10000
  | 0, 7 => 20 / 10000
  | 0, 8 => 21 / 10000
  | 0, 10 => 22 / 10000
  | 0, 12 => 32 / 10000
  | 0, 14 => 62 / 10000
  | 1, 5 => 32 / 10000
  | 1, 6 => 44 / 10000
  | 1, 7 => 48 / 10000
  | 1, 8 => 51 / 10000
  | 1, 10 => 73 / 10000
  | 2, 5 => 28 / 10000
  | 2, 6 => 45 / 10000
  | 2, 7 => 50 / 10000
  | 2, 8 => 55 / 10000
  | 2, 10 => 79 / 10000
  | 3, 5 => 30 / 10000
  | 3, 6 => 47 / 10000
  | 3, 7 => 47 / 10000
  | 3, 8 => 56 / 10000
  | 3, 10 => 78 / 10000
  | 4, 5 => 31 / 10000
  | 4, 6 => 50 / 10000
  | 4, 7 => 53 / 10000
  | 4, 8 => 61 / 10000
  | 4, 10 => 80 / 10000
  | _, _ => 0

/-- The table of the source that holds the cell: 2 or 3. -/
def s5Table : ℕ → ℕ → ℕ
  | 0, 6 => 3
  | 0, 7 => 3
  | 0, 8 => 3
  | 0, 10 => 3
  | 0, 12 => 3
  | 0, 14 => 3
  | 1, 5 => 2
  | 1, 6 => 2
  | 1, 7 => 2
  | 1, 8 => 2
  | 1, 10 => 2
  | 2, 5 => 2
  | 2, 6 => 2
  | 2, 7 => 2
  | 2, 8 => 2
  | 2, 10 => 2
  | 3, 5 => 2
  | 3, 6 => 2
  | 3, 7 => 2
  | 3, 8 => 2
  | 3, 10 => 2
  | 4, 5 => 2
  | 4, 6 => 2
  | 4, 7 => 2
  | 4, 8 => 2
  | 4, 10 => 2
  | _, _ => 0

/-- The cells the source holds: the level and the side. -/
def s5Cells : List (ℕ × ℕ) :=
  [(0, 6), (0, 7), (0, 8), (0, 10), (0, 12), (0, 14), (1, 5), (1, 6), (1, 7), (1, 8), (1, 10),
   (2, 5), (2, 6), (2, 7), (2, 8), (2, 10), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (4, 5),
   (4, 6), (4, 7), (4, 8), (4, 10)]

/-- `MR3`. Twenty-six cells. -/
theorem s5Cells_length :
    s5Cells.length = 26 := by
  rfl

/-- `MR3`. The gain of the bare coupling between the sides 6 and 12 at the level 0. -/
theorem s5Gain_0_6 :
    s5Beta 0 12 - s5Beta 0 6 = 2733 / 10000 := by
  norm_num [s5Beta]

/-- `MR3`. It is above `2 · su2OneLoopStep`. -/
theorem two_step_lt_s5Gain_0_6 :
    2 * su2OneLoopStep < ((s5Beta 0 12 - s5Beta 0 6 : ℚ) : ℝ) := by
  rw [s5Gain_0_6]
  have h1 := su2OneLoopStep_lt
  push_cast
  linarith

/-- `MR3`. The gain of the bare coupling between the sides 7 and 14 at the level 0. -/
theorem s5Gain_0_7 :
    s5Beta 0 14 - s5Beta 0 7 = 1363 / 5000 := by
  norm_num [s5Beta]

/-- `MR3`. It is above `2 · su2OneLoopStep`. -/
theorem two_step_lt_s5Gain_0_7 :
    2 * su2OneLoopStep < ((s5Beta 0 14 - s5Beta 0 7 : ℚ) : ℝ) := by
  rw [s5Gain_0_7]
  have h1 := su2OneLoopStep_lt
  push_cast
  linarith

/-- `MR3`. The gain of the bare coupling between the sides 5 and 10 at the level 1. -/
theorem s5Gain_1_5 :
    s5Beta 1 10 - s5Beta 1 5 = 2947 / 10000 := by
  norm_num [s5Beta]

/-- `MR3`. It is above `2 · su2OneLoopStep`. -/
theorem two_step_lt_s5Gain_1_5 :
    2 * su2OneLoopStep < ((s5Beta 1 10 - s5Beta 1 5 : ℚ) : ℝ) := by
  rw [s5Gain_1_5]
  have h1 := su2OneLoopStep_lt
  push_cast
  linarith

/-- `MR3`. The gain of the bare coupling between the sides 5 and 10 at the level 2. -/
theorem s5Gain_2_5 :
    s5Beta 2 10 - s5Beta 2 5 = 573 / 2000 := by
  norm_num [s5Beta]

/-- `MR3`. It is above `2 · su2OneLoopStep`. -/
theorem two_step_lt_s5Gain_2_5 :
    2 * su2OneLoopStep < ((s5Beta 2 10 - s5Beta 2 5 : ℚ) : ℝ) := by
  rw [s5Gain_2_5]
  have h1 := su2OneLoopStep_lt
  push_cast
  linarith

/-- `MR3`. The gain of the bare coupling between the sides 5 and 10 at the level 3. -/
theorem s5Gain_3_5 :
    s5Beta 3 10 - s5Beta 3 5 = 1551 / 5000 := by
  norm_num [s5Beta]

/-- `MR3`. It is above `2 · su2OneLoopStep`. -/
theorem two_step_lt_s5Gain_3_5 :
    2 * su2OneLoopStep < ((s5Beta 3 10 - s5Beta 3 5 : ℚ) : ℝ) := by
  rw [s5Gain_3_5]
  have h1 := su2OneLoopStep_lt
  push_cast
  linarith

/-- `MR3`. The gain of the bare coupling between the sides 5 and 10 at the level 4. -/
theorem s5Gain_4_5 :
    s5Beta 4 10 - s5Beta 4 5 = 2861 / 10000 := by
  norm_num [s5Beta]

/-- `MR3`. It is above `2 · su2OneLoopStep`. -/
theorem two_step_lt_s5Gain_4_5 :
    2 * su2OneLoopStep < ((s5Beta 4 10 - s5Beta 4 5 : ℚ) : ℝ) := by
  rw [s5Gain_4_5]
  have h1 := su2OneLoopStep_lt
  push_cast
  linarith

/-- The slope of `4/ḡ²` in the bare coupling at the side `L` between the levels `k` and
`k + 1`. -/
def s5Slope (k L : ℕ) : ℚ :=
  (4 / s5Level (k + 1) - 4 / s5Level k) / (s5Beta (k + 1) L - s5Beta k L)

/-- `MR3`. The slope at the side 6 between the levels 0 and 1. -/
theorem s5Slope_0_6 :
    106 / 100 ≤ s5Slope 0 6 ∧ s5Slope 0 6 ≤ 134 / 100 ∧
      s5Slope 0 10 ≤ s5Slope 0 6 ∧ s5Slope 0 6 ≤ s5Slope 0 8 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 7 between the levels 0 and 1. -/
theorem s5Slope_0_7 :
    106 / 100 ≤ s5Slope 0 7 ∧ s5Slope 0 7 ≤ 134 / 100 ∧
      s5Slope 0 10 ≤ s5Slope 0 7 ∧ s5Slope 0 7 ≤ s5Slope 0 8 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 8 between the levels 0 and 1. -/
theorem s5Slope_0_8 :
    106 / 100 ≤ s5Slope 0 8 ∧ s5Slope 0 8 ≤ 134 / 100 ∧
      s5Slope 0 10 ≤ s5Slope 0 8 ∧ s5Slope 0 8 ≤ s5Slope 0 8 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 10 between the levels 0 and 1. -/
theorem s5Slope_0_10 :
    106 / 100 ≤ s5Slope 0 10 ∧ s5Slope 0 10 ≤ 134 / 100 ∧
      s5Slope 0 10 ≤ s5Slope 0 10 ∧ s5Slope 0 10 ≤ s5Slope 0 8 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. Between the levels 0 and 1 the largest slope over the sides is at most `1103/1000`
of the smallest. -/
theorem s5Slope_ratio_0 :
    s5Slope 0 8 ≤ 1103 / 1000 * s5Slope 0 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 5 between the levels 1 and 2. -/
theorem s5Slope_1_5 :
    106 / 100 ≤ s5Slope 1 5 ∧ s5Slope 1 5 ≤ 134 / 100 ∧
      s5Slope 1 8 ≤ s5Slope 1 5 ∧ s5Slope 1 5 ≤ s5Slope 1 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 6 between the levels 1 and 2. -/
theorem s5Slope_1_6 :
    106 / 100 ≤ s5Slope 1 6 ∧ s5Slope 1 6 ≤ 134 / 100 ∧
      s5Slope 1 8 ≤ s5Slope 1 6 ∧ s5Slope 1 6 ≤ s5Slope 1 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 7 between the levels 1 and 2. -/
theorem s5Slope_1_7 :
    106 / 100 ≤ s5Slope 1 7 ∧ s5Slope 1 7 ≤ 134 / 100 ∧
      s5Slope 1 8 ≤ s5Slope 1 7 ∧ s5Slope 1 7 ≤ s5Slope 1 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 8 between the levels 1 and 2. -/
theorem s5Slope_1_8 :
    106 / 100 ≤ s5Slope 1 8 ∧ s5Slope 1 8 ≤ 134 / 100 ∧
      s5Slope 1 8 ≤ s5Slope 1 8 ∧ s5Slope 1 8 ≤ s5Slope 1 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 10 between the levels 1 and 2. -/
theorem s5Slope_1_10 :
    106 / 100 ≤ s5Slope 1 10 ∧ s5Slope 1 10 ≤ 134 / 100 ∧
      s5Slope 1 8 ≤ s5Slope 1 10 ∧ s5Slope 1 10 ≤ s5Slope 1 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. Between the levels 1 and 2 the largest slope over the sides is at most `1103/1000`
of the smallest. -/
theorem s5Slope_ratio_1 :
    s5Slope 1 10 ≤ 1103 / 1000 * s5Slope 1 8 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 5 between the levels 2 and 3. -/
theorem s5Slope_2_5 :
    106 / 100 ≤ s5Slope 2 5 ∧ s5Slope 2 5 ≤ 134 / 100 ∧
      s5Slope 2 10 ≤ s5Slope 2 5 ∧ s5Slope 2 5 ≤ s5Slope 2 5 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 6 between the levels 2 and 3. -/
theorem s5Slope_2_6 :
    106 / 100 ≤ s5Slope 2 6 ∧ s5Slope 2 6 ≤ 134 / 100 ∧
      s5Slope 2 10 ≤ s5Slope 2 6 ∧ s5Slope 2 6 ≤ s5Slope 2 5 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 7 between the levels 2 and 3. -/
theorem s5Slope_2_7 :
    106 / 100 ≤ s5Slope 2 7 ∧ s5Slope 2 7 ≤ 134 / 100 ∧
      s5Slope 2 10 ≤ s5Slope 2 7 ∧ s5Slope 2 7 ≤ s5Slope 2 5 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 8 between the levels 2 and 3. -/
theorem s5Slope_2_8 :
    106 / 100 ≤ s5Slope 2 8 ∧ s5Slope 2 8 ≤ 134 / 100 ∧
      s5Slope 2 10 ≤ s5Slope 2 8 ∧ s5Slope 2 8 ≤ s5Slope 2 5 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 10 between the levels 2 and 3. -/
theorem s5Slope_2_10 :
    106 / 100 ≤ s5Slope 2 10 ∧ s5Slope 2 10 ≤ 134 / 100 ∧
      s5Slope 2 10 ≤ s5Slope 2 10 ∧ s5Slope 2 10 ≤ s5Slope 2 5 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. Between the levels 2 and 3 the largest slope over the sides is at most `1103/1000`
of the smallest. -/
theorem s5Slope_ratio_2 :
    s5Slope 2 5 ≤ 1103 / 1000 * s5Slope 2 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 5 between the levels 3 and 4. -/
theorem s5Slope_3_5 :
    106 / 100 ≤ s5Slope 3 5 ∧ s5Slope 3 5 ≤ 134 / 100 ∧
      s5Slope 3 5 ≤ s5Slope 3 5 ∧ s5Slope 3 5 ≤ s5Slope 3 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 6 between the levels 3 and 4. -/
theorem s5Slope_3_6 :
    106 / 100 ≤ s5Slope 3 6 ∧ s5Slope 3 6 ≤ 134 / 100 ∧
      s5Slope 3 5 ≤ s5Slope 3 6 ∧ s5Slope 3 6 ≤ s5Slope 3 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 7 between the levels 3 and 4. -/
theorem s5Slope_3_7 :
    106 / 100 ≤ s5Slope 3 7 ∧ s5Slope 3 7 ≤ 134 / 100 ∧
      s5Slope 3 5 ≤ s5Slope 3 7 ∧ s5Slope 3 7 ≤ s5Slope 3 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 8 between the levels 3 and 4. -/
theorem s5Slope_3_8 :
    106 / 100 ≤ s5Slope 3 8 ∧ s5Slope 3 8 ≤ 134 / 100 ∧
      s5Slope 3 5 ≤ s5Slope 3 8 ∧ s5Slope 3 8 ≤ s5Slope 3 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. The slope at the side 10 between the levels 3 and 4. -/
theorem s5Slope_3_10 :
    106 / 100 ≤ s5Slope 3 10 ∧ s5Slope 3 10 ≤ 134 / 100 ∧
      s5Slope 3 5 ≤ s5Slope 3 10 ∧ s5Slope 3 10 ≤ s5Slope 3 10 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- `MR3`. Between the levels 3 and 4 the largest slope over the sides is at most `1103/1000`
of the smallest. -/
theorem s5Slope_ratio_3 :
    s5Slope 3 10 ≤ 1103 / 1000 * s5Slope 3 5 := by
  norm_num [s5Slope, s5Level, s5Beta]

/-- The level of the row `i` of the published step scaling function. -/
def sigLevel : ℕ → ℚ
  | 0 => 2037 / 1000
  | 1 => 2380 / 1000
  | 2 => 2840 / 1000
  | 3 => 3550 / 1000
  | _ => 0

/-- Its published value. -/
def sigMeasured : ℕ → ℚ
  | 0 => 245 / 100
  | 1 => 284 / 100
  | 2 => 354 / 100
  | 3 => 476 / 100
  | _ => 0

/-- Its error. -/
def sigErr : ℕ → ℚ
  | 0 => 4 / 100
  | 1 => 6 / 100
  | 2 => 8 / 100
  | 3 => 12 / 100
  | _ => 0

/-- The published two-loop value. -/
def sigTwoLoop : ℕ → ℚ
  | 0 => 238 / 100
  | 1 => 286 / 100
  | 2 => 358 / 100
  | 3 => 483 / 100
  | _ => 0

/-- The value the record of the scan printed from the library's two constants. -/
def sigScan : ℕ → ℚ
  | 0 => 23753 / 10000
  | 1 => 28635 / 10000
  | 2 => 35749 / 10000
  | 3 => 48326 / 10000
  | _ => 0

/-- `MR3`. Each published value is within two of its errors of the published two-loop value. -/
theorem sigMeasured_near_twoLoop :
    ∀ i < 4, |sigMeasured i - sigTwoLoop i| ≤ 2 * sigErr i := by
  intro i hi
  interval_cases i <;> norm_num [abs_le, sigMeasured, sigTwoLoop, sigErr]

/-- `MR3`. Each value the scan printed is within `1/100` of the published two-loop value. -/
theorem sigScan_near_twoLoop :
    ∀ i < 4, |sigScan i - sigTwoLoop i| ≤ 1 / 100 := by
  intro i hi
  interval_cases i <;> norm_num [abs_le, sigScan, sigTwoLoop]

/-- The bare coupling of the pair `i`. -/
def pairBeta : ℕ → ℚ
  | 0 => 34564 / 10000
  | 1 => 35408 / 10000
  | 2 => 36045 / 10000
  | 3 => 36566 / 10000
  | 4 => 37425 / 10000
  | 5 => 31898 / 10000
  | 6 => 32751 / 10000
  | 7 => 33428 / 10000
  | 8 => 34009 / 10000
  | 9 => 35000 / 10000
  | 10 => 29568 / 10000
  | 11 => 30379 / 10000
  | 12 => 30961 / 10000
  | 13 => 31564 / 10000
  | 14 => 32433 / 10000
  | 15 => 27124 / 10000
  | 16 => 27938 / 10000
  | 17 => 28598 / 10000
  | 18 => 29115 / 10000
  | 19 => 30071 / 10000
  | _ => 0

/-- Its smaller side. -/
def pairSide : ℕ → ℕ
  | 0 => 5
  | 1 => 6
  | 2 => 7
  | 3 => 8
  | 4 => 10
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 10
  | 10 => 5
  | 11 => 6
  | 12 => 7
  | 13 => 8
  | 14 => 10
  | 15 => 5
  | 16 => 6
  | 17 => 7
  | 18 => 8
  | 19 => 10
  | _ => 0

/-- The coupling of the smaller box. -/
def pairU : ℕ → ℚ
  | 0 => 20371 / 10000
  | 1 => 20369 / 10000
  | 2 => 20370 / 10000
  | 3 => 20370 / 10000
  | 4 => 20369 / 10000
  | 5 => 23800 / 10000
  | 6 => 23801 / 10000
  | 7 => 23799 / 10000
  | 8 => 23801 / 10000
  | 9 => 2380 / 1000
  | 10 => 28401 / 10000
  | 11 => 28401 / 10000
  | 12 => 2840 / 1000
  | 13 => 2840 / 1000
  | 14 => 2841 / 1000
  | 15 => 3550 / 1000
  | 16 => 3550 / 1000
  | 17 => 3550 / 1000
  | 18 => 3550 / 1000
  | 19 => 3550 / 1000
  | _ => 0

/-- Its error. -/
def pairUErr : ℕ → ℚ
  | 0 => 32 / 10000
  | 1 => 52 / 10000
  | 2 => 55 / 10000
  | 3 => 63 / 10000
  | 4 => 83 / 10000
  | 5 => 43 / 10000
  | 6 => 67 / 10000
  | 7 => 67 / 10000
  | 8 => 79 / 10000
  | 9 => 11 / 1000
  | 10 => 56 / 10000
  | 11 => 91 / 10000
  | 12 => 10 / 1000
  | 13 => 11 / 1000
  | 14 => 16 / 1000
  | 15 => 10 / 1000
  | 16 => 14 / 1000
  | 17 => 15 / 1000
  | 18 => 16 / 1000
  | 19 => 23 / 1000
  | _ => 0

/-- The coupling of the doubled box. -/
def pairUTwo : ℕ → ℚ
  | 0 => 2413 / 1000
  | 1 => 2418 / 1000
  | 2 => 2397 / 1000
  | 3 => 2447 / 1000
  | 4 => 2426 / 1000
  | 5 => 2981 / 1000
  | 6 => 2942 / 1000
  | 7 => 2968 / 1000
  | 8 => 2954 / 1000
  | 9 => 2870 / 1000
  | 10 => 3783 / 1000
  | 11 => 3731 / 1000
  | 12 => 3709 / 1000
  | 13 => 3663 / 1000
  | 14 => 3695 / 1000
  | 15 => 5456 / 1000
  | 16 => 5287 / 1000
  | 17 => 5310 / 1000
  | 18 => 5168 / 1000
  | 19 => 5122 / 1000
  | _ => 0

/-- Its error. -/
def pairUTwoErr : ℕ → ℚ
  | 0 => 15 / 1000
  | 1 => 16 / 1000
  | 2 => 19 / 1000
  | 3 => 17 / 1000
  | 4 => 22 / 1000
  | 5 => 23 / 1000
  | 6 => 21 / 1000
  | 7 => 26 / 1000
  | 8 => 23 / 1000
  | 9 => 30 / 1000
  | 10 => 33 / 1000
  | 11 => 35 / 1000
  | 12 => 31 / 1000
  | 13 => 34 / 1000
  | 14 => 43 / 1000
  | 15 => 40 / 1000
  | 16 => 43 / 1000
  | 17 => 58 / 1000
  | 18 => 38 / 1000
  | 19 => 58 / 1000
  | _ => 0

/-- The drop of `4/ḡ²` under the doubling of the side at the bare coupling of the pair. -/
def pairDrop (i : ℕ) : ℚ := 4 / pairU i - 4 / pairUTwo i

/-- `MR3`. Every drop lies in `[2869/10⁴, 3937/10⁴]`. -/
theorem pairDrop_bounds :
    ∀ i < 20, 2869 / 10000 ≤ pairDrop i ∧ pairDrop i ≤ 3937 / 10000 := by
  intro i hi
  interval_cases i <;> norm_num [pairDrop, pairU, pairUTwo]

/-- `MR3`. Every drop is above `2 · su2OneLoopStep`. -/
theorem two_step_lt_pairDrop :
    ∀ i < 20, 2 * su2OneLoopStep < ((pairDrop i : ℚ) : ℝ) := by
  intro i hi
  have h := (pairDrop_bounds i hi).1
  have h' : ((2869 / 10000 : ℚ) : ℝ) ≤ ((pairDrop i : ℚ) : ℝ) := Rat.cast_le.mpr h
  have h1 := su2OneLoopStep_lt
  push_cast at h'
  linarith

/-! ### MR4. The sampler of the boundary-field coupling -/

/-- The bare coupling of the row `i` of the sampler, `SU(2)`. -/
def ownBeta : ℕ → ℚ
  | 0 => 200 / 100
  | 1 => 200 / 100
  | 2 => 200 / 100
  | 3 => 225 / 100
  | 4 => 225 / 100
  | 5 => 225 / 100
  | 6 => 250 / 100
  | 7 => 250 / 100
  | 8 => 250 / 100
  | 9 => 300 / 100
  | 10 => 300 / 100
  | 11 => 300 / 100
  | 12 => 400 / 100
  | 13 => 400 / 100
  | 14 => 400 / 100
  | 15 => 600 / 100
  | 16 => 600 / 100
  | 17 => 600 / 100
  | _ => 0

/-- Its side. -/
def ownSide : ℕ → ℕ
  | 0 => 4
  | 1 => 6
  | 2 => 8
  | 3 => 4
  | 4 => 6
  | 5 => 8
  | 6 => 4
  | 7 => 6
  | 8 => 8
  | 9 => 4
  | 10 => 6
  | 11 => 8
  | 12 => 4
  | 13 => 6
  | 14 => 8
  | 15 => 4
  | 16 => 6
  | 17 => 8
  | _ => 0

/-- Its coupling `4/ḡ²`. -/
def ownB : ℕ → ℚ
  | 0 => 67 / 1000
  | 1 => -25 / 1000
  | 2 => -48 / 1000
  | 3 => 550 / 1000
  | 4 => 84 / 1000
  | 5 => -88 / 1000
  | 6 => 965 / 1000
  | 7 => 742 / 1000
  | 8 => 575 / 1000
  | 9 => 1565 / 1000
  | 10 => 1350 / 1000
  | 11 => 1200 / 1000
  | 12 => 2632 / 1000
  | 13 => 2457 / 1000
  | 14 => 2283 / 1000
  | 15 => 4699 / 1000
  | 16 => 4508 / 1000
  | 17 => 4277 / 1000
  | _ => 0

/-- Its error. -/
def ownErr : ℕ → ℚ
  | 0 => 17 / 1000
  | 1 => 27 / 1000
  | 2 => 46 / 1000
  | 3 => 16 / 1000
  | 4 => 34 / 1000
  | 5 => 69 / 1000
  | 6 => 14 / 1000
  | 7 => 30 / 1000
  | 8 => 61 / 1000
  | 9 => 13 / 1000
  | 10 => 30 / 1000
  | 11 => 51 / 1000
  | 12 => 16 / 1000
  | 13 => 36 / 1000
  | 14 => 48 / 1000
  | 15 => 21 / 1000
  | 16 => 43 / 1000
  | 17 => 66 / 1000
  | _ => 0

/-- The bare coupling of the row `j` of the differences the record prints. -/
def ownSigmaBeta : ℕ → ℚ
  | 0 => 200 / 100
  | 1 => 225 / 100
  | 2 => 250 / 100
  | 3 => 300 / 100
  | 4 => 400 / 100
  | 5 => 600 / 100
  | _ => 0

/-- The difference of the couplings of the sides 4 and 8 the record prints. -/
def ownSigma : ℕ → ℚ
  | 0 => 115 / 1000
  | 1 => 637 / 1000
  | 2 => 390 / 1000
  | 3 => 365 / 1000
  | 4 => 349 / 1000
  | 5 => 422 / 1000
  | _ => 0

/-- Its error. -/
def ownSigmaErr : ℕ → ℚ
  | 0 => 49 / 1000
  | 1 => 71 / 1000
  | 2 => 63 / 1000
  | 3 => 53 / 1000
  | 4 => 50 / 1000
  | 5 => 69 / 1000
  | _ => 0

/-- `MR4`. The printed difference is the difference of the two rows within `10⁻³`. -/
theorem ownSigma_eq :
    ∀ j < 6, |ownSigma j - (ownB (3 * j) - ownB (3 * j + 2))| ≤ 1 / 1000 := by
  intro j hj
  interval_cases j <;> norm_num [abs_le, ownSigma, ownB]

/-- The bare coupling of the row `i` of the sampler, the circle group. -/
def uOneBeta : ℕ → ℚ
  | 0 => 150 / 100
  | 1 => 150 / 100
  | 2 => 200 / 100
  | 3 => 200 / 100
  | _ => 0

/-- Its side. -/
def uOneSide : ℕ → ℕ
  | 0 => 4
  | 1 => 8
  | 2 => 4
  | 3 => 8
  | _ => 0

/-- Its coupling. -/
def uOneB : ℕ → ℚ
  | 0 => 11997 / 10000
  | 1 => 11730 / 10000
  | 2 => 17430 / 10000
  | 3 => 18398 / 10000
  | _ => 0

/-- Its error. -/
def uOneErr : ℕ → ℚ
  | 0 => 157 / 10000
  | 1 => 614 / 10000
  | 2 => 203 / 10000
  | 3 => 1193 / 10000
  | _ => 0

/-- The side of the row `i` of the sampler in five dimensions. -/
def fiveSide : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | _ => 0

/-- Its coupling. -/
def fiveB : ℕ → ℚ
  | 0 => 1088 / 1000
  | 1 => 1057 / 1000
  | _ => 0

/-- Its error. -/
def fiveErr : ℕ → ℚ
  | 0 => 13 / 1000
  | 1 => 11 / 1000
  | _ => 0

/-- The side of the row `i` of the sampler for the mixed action. -/
def mixedSide : ℕ → ℕ
  | 0 => 4
  | 1 => 6
  | _ => 0

/-- Its coupling. -/
def mixedB : ℕ → ℚ
  | 0 => 399 / 1000
  | 1 => 388 / 1000
  | _ => 0

/-- Its error. -/
def mixedErr : ℕ → ℚ
  | 0 => 22 / 1000
  | 1 => 51 / 1000
  | _ => 0

/-- The error the record prints at its first known answer, Wilson's action. -/
def samplerKatZero : ℚ := 539 / 10000000000

/-- The same for the mixed action. -/
def samplerKatZeroMixed : ℚ := 237 / 1000000000

/-- The value the record prints at its second known answer, with its exact value and its
error. -/
def samplerKatOne : ℚ × ℚ × ℚ := (94096454716 / 10000000000, 94096454716 / 10000000000,
  426 / 10000000000000000)

/-- `MR4`. The first known answer of the record is above its tolerance `10⁻⁹`. -/
theorem samplerKatZero_missed :
    (1 : ℚ) / 1000000000 < samplerKatZero := by
  norm_num [samplerKatZero]

/-- `MR4`. For the circle group at the coupling of the rows 0 and 1 the sides 4 and 8 agree
within the sum of their errors. -/
theorem uOne_flat_0 :
    |uOneB 0 - uOneB 1| ≤ uOneErr 0 + uOneErr 1 := by
  norm_num [abs_le, uOneB, uOneErr]

/-- `MR4`. For the circle group at the coupling of the rows 2 and 3 the sides 4 and 8 agree
within the sum of their errors. -/
theorem uOne_flat_2 :
    |uOneB 2 - uOneB 3| ≤ uOneErr 2 + uOneErr 3 := by
  norm_num [abs_le, uOneB, uOneErr]

/-- `MR4`. For `SU(2)` at the coupling of the row 6 the drop from side 4 to side 8 is at least
four times the sum of its errors. -/
theorem ownDrop_6 :
    4 * (ownErr 6 + ownErr 8) ≤ ownB 6 - ownB 8 := by
  norm_num [ownB, ownErr]

/-- `MR4`. Its value. -/
theorem ownDrop_6_value :
    ownB 6 - ownB 8 = 39 / 100 := by
  norm_num [ownB]

/-- `MR4`. It is above `2 · su2OneLoopStep`. -/
theorem two_step_lt_ownDrop_6 :
    2 * su2OneLoopStep < ((ownB 6 - ownB 8 : ℚ) : ℝ) := by
  rw [ownDrop_6_value]
  have h1 := su2OneLoopStep_lt
  push_cast
  linarith

/-- `MR4`. For `SU(2)` at the coupling of the row 9 the drop from side 4 to side 8 is at least
four times the sum of its errors. -/
theorem ownDrop_9 :
    4 * (ownErr 9 + ownErr 11) ≤ ownB 9 - ownB 11 := by
  norm_num [ownB, ownErr]

/-- `MR4`. Its value. -/
theorem ownDrop_9_value :
    ownB 9 - ownB 11 = 73 / 200 := by
  norm_num [ownB]

/-- `MR4`. It is above `2 · su2OneLoopStep`. -/
theorem two_step_lt_ownDrop_9 :
    2 * su2OneLoopStep < ((ownB 9 - ownB 11 : ℚ) : ℝ) := by
  rw [ownDrop_9_value]
  have h1 := su2OneLoopStep_lt
  push_cast
  linarith

/-- `MR4`. For `SU(2)` at the coupling of the row 12 the drop from side 4 to side 8 is at
least four times the sum of its errors. -/
theorem ownDrop_12 :
    4 * (ownErr 12 + ownErr 14) ≤ ownB 12 - ownB 14 := by
  norm_num [ownB, ownErr]

/-- `MR4`. Its value. -/
theorem ownDrop_12_value :
    ownB 12 - ownB 14 = 349 / 1000 := by
  norm_num [ownB]

/-- `MR4`. It is above `2 · su2OneLoopStep`. -/
theorem two_step_lt_ownDrop_12 :
    2 * su2OneLoopStep < ((ownB 12 - ownB 14 : ℚ) : ℝ) := by
  rw [ownDrop_12_value]
  have h1 := su2OneLoopStep_lt
  push_cast
  linarith

/-- `MR4`. For `SU(2)` at the coupling of the row 15 the drop from side 4 to side 8 is at
least four times the sum of its errors. -/
theorem ownDrop_15 :
    4 * (ownErr 15 + ownErr 17) ≤ ownB 15 - ownB 17 := by
  norm_num [ownB, ownErr]

/-- `MR4`. Its value. -/
theorem ownDrop_15_value :
    ownB 15 - ownB 17 = 211 / 500 := by
  norm_num [ownB]

/-- `MR4`. It is above `2 · su2OneLoopStep`. -/
theorem two_step_lt_ownDrop_15 :
    2 * su2OneLoopStep < ((ownB 15 - ownB 17 : ℚ) : ℝ) := by
  rw [ownDrop_15_value]
  have h1 := su2OneLoopStep_lt
  push_cast
  linarith

/-- `MR4`. The sampler at the row 7 against the published table at its side, read between the
levels 0 and 1: within three of its errors. -/
theorem abs_ownB_7_sub_table_le :
    |ownB 7 - (4 / s5Level 0 + (ownBeta 7 - s5Beta 0 6)
        * (4 / s5Level 1 - 4 / s5Level 0) / (s5Beta 1 6 - s5Beta 0 6))|
      ≤ 3 * ownErr 7 := by
  norm_num [abs_le, ownB, ownBeta, ownErr, s5Level, s5Beta]

/-- `MR4`. The sampler at the row 8 against the published table at its side, read between the
levels 0 and 1: within three of its errors. -/
theorem abs_ownB_8_sub_table_le :
    |ownB 8 - (4 / s5Level 0 + (ownBeta 8 - s5Beta 0 8)
        * (4 / s5Level 1 - 4 / s5Level 0) / (s5Beta 1 8 - s5Beta 0 8))|
      ≤ 3 * ownErr 8 := by
  norm_num [abs_le, ownB, ownBeta, ownErr, s5Level, s5Beta]

/-- `MR4`. The sampler at the row 10 against the published table at its side, read between the
levels 1 and 2: within three of its errors. -/
theorem abs_ownB_10_sub_table_le :
    |ownB 10 - (4 / s5Level 1 + (ownBeta 10 - s5Beta 1 6)
        * (4 / s5Level 2 - 4 / s5Level 1) / (s5Beta 2 6 - s5Beta 1 6))|
      ≤ 3 * ownErr 10 := by
  norm_num [abs_le, ownB, ownBeta, ownErr, s5Level, s5Beta]

/-- `MR4`. The sampler at the row 11 against the published table at its side, read between the
levels 1 and 2: within three of its errors. -/
theorem abs_ownB_11_sub_table_le :
    |ownB 11 - (4 / s5Level 1 + (ownBeta 11 - s5Beta 1 8)
        * (4 / s5Level 2 - 4 / s5Level 1) / (s5Beta 2 8 - s5Beta 1 8))|
      ≤ 3 * ownErr 11 := by
  norm_num [abs_le, ownB, ownBeta, ownErr, s5Level, s5Beta]

/-- `MR4`. In five dimensions the side times the coupling grows from side 3 to side 4. -/
theorem five_grows :
    (fiveSide 0 : ℚ) * fiveB 0 < (fiveSide 1 : ℚ) * fiveB 1 := by
  norm_num [fiveSide, fiveB]

/-! ### MR5. The string tension -/

/-- The spatial side of the row `i` of the published string tension. -/
def s4SpaceSide : ℕ → ℕ
  | 0 => 8
  | 1 => 10
  | 2 => 16
  | 3 => 32
  | 4 => 20
  | 5 => 32
  | 6 => 48
  | _ => 0

/-- Its time side. -/
def s4TimeSide : ℕ → ℕ
  | 0 => 10
  | 1 => 10
  | 2 => 16
  | 3 => 32
  | 4 => 20
  | 5 => 32
  | 6 => 56
  | _ => 0

/-- Its coupling (Wilson's). -/
def s4Beta : ℕ → ℚ
  | 0 => 220 / 100
  | 1 => 230 / 100
  | 2 => 240 / 100
  | 3 => 250 / 100
  | 4 => 260 / 100
  | 5 => 270 / 100
  | 6 => 285 / 100
  | _ => 0

/-- The root of the string tension in lattice units. -/
def s4Root : ℕ → ℚ
  | 0 => 4690 / 10000
  | 1 => 3690 / 10000
  | 2 => 2660 / 10000
  | 3 => 1905 / 10000
  | 4 => 1360 / 10000
  | 5 => 1015 / 10000
  | 6 => 630 / 10000
  | _ => 0

/-- Its error. -/
def s4Err : ℕ → ℚ
  | 0 => 100 / 10000
  | 1 => 30 / 10000
  | 2 => 20 / 10000
  | 3 => 8 / 10000
  | 4 => 40 / 10000
  | 5 => 10 / 10000
  | 6 => 30 / 10000
  | _ => 0

/-- `MR5`. The coupling rises and the root of the string tension falls from each row to the
next. -/
theorem s4_scale_falls :
    ∀ i < 6, s4Beta i < s4Beta (i + 1) ∧ s4Root (i + 1) < s4Root i := by
  intro i hi
  interval_cases i <;> norm_num [s4Beta, s4Root]

/-! ### MR6. The largest slopes and the levels of the swap defect -/

/-- The group of the row `i` of the largest slopes: `0` for `SU(2)`, `1` for the circle group. -/
def pkGroup : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0

/-- Its side. -/
def pkSide : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 4
  | _ => 0

/-- Whether the row is the run from a hot start. -/
def pkHot : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | _ => 0

/-- The number of couplings of its grid. -/
def pkRows : ℕ → ℕ
  | 0 => 54
  | 1 => 43
  | 2 => 26
  | 3 => 54
  | 4 => 43
  | 5 => 21
  | 6 => 11
  | _ => 0

/-- The largest slope of the defect in the coupling. -/
def pkLargest : ℕ → ℚ
  | 0 => 809737 / 10000
  | 1 => 1040668 / 10000
  | 2 => 1010622 / 10000
  | 3 => 1005366 / 10000
  | 4 => 2504373 / 10000
  | 5 => 4542937 / 10000
  | 6 => 4457683 / 10000
  | _ => 0

/-- Its error. -/
def pkLargestErr : ℕ → ℚ
  | 0 => 1676 / 10000
  | 1 => 11344 / 10000
  | 2 => 35990 / 10000
  | 3 => 2433 / 10000
  | 4 => 71784 / 10000
  | 5 => 256043 / 10000
  | 6 => 237671 / 10000
  | _ => 0

/-- The coupling at which it is read. -/
def pkLargestAt : ℕ → ℚ
  | 0 => 104 / 100
  | 1 => 112 / 100
  | 2 => 118 / 100
  | 3 => 94 / 100
  | 4 => 100 / 100
  | 5 => 100 / 100
  | 6 => 100 / 100
  | _ => 0

/-- Whether the row prints a least slope. -/
def pkHasLeast : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 0
  | _ => 0

/-- The least slope. -/
def pkLeast : ℕ → ℚ
  | 0 => -101 / 10000
  | 1 => -3818 / 10000
  | 2 => -24997 / 10000
  | 3 => -120183 / 10000
  | 4 => -165608 / 10000
  | 5 => -185405 / 10000
  | 6 => 0
  | _ => 0

/-- Its error. -/
def pkLeastErr : ℕ → ℚ
  | 0 => 162 / 10000
  | 1 => 2697 / 10000
  | 2 => 30311 / 10000
  | 3 => 1933 / 10000
  | 4 => 12341 / 10000
  | 5 => 49573 / 10000
  | 6 => 0
  | _ => 0

/-- The coupling at which it is read. -/
def pkLeastAt : ℕ → ℚ
  | 0 => 30 / 100
  | 1 => 74 / 100
  | 2 => 106 / 100
  | 3 => 102 / 100
  | 4 => 102 / 100
  | 5 => 102 / 100
  | 6 => 0
  | _ => 0

/-- `MR6`. For `SU(2)` the largest slopes at the sides 3 and 4 agree within the sum of their
errors. -/
theorem pkLargest_suTwo_flat :
    |pkLargest 1 - pkLargest 2| ≤ pkLargestErr 1 + pkLargestErr 2 := by
  norm_num [abs_le, pkLargest, pkLargestErr]

/-- `MR6`. For the circle group each step of the side raises the largest slope by at least
five times the sum of the errors. -/
theorem pkLargest_circle_grows :
    5 * (pkLargestErr 3 + pkLargestErr 4) ≤ pkLargest 4 - pkLargest 3 ∧
      5 * (pkLargestErr 4 + pkLargestErr 5) ≤ pkLargest 5 - pkLargest 4 := by
  norm_num [pkLargest, pkLargestErr]

/-- The group of the row `i` of the levels: `0` for `SU(2)`, `1` for the circle group. -/
def lvGroup : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | _ => 0

/-- Its side. -/
def lvSide : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | 8 => 3
  | 9 => 3
  | 10 => 3
  | 11 => 3
  | 12 => 3
  | 13 => 3
  | 14 => 4
  | 15 => 4
  | 16 => 4
  | 17 => 4
  | 18 => 4
  | 19 => 4
  | 20 => 4
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 3
  | 29 => 3
  | 30 => 3
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 3
  | 35 => 4
  | 36 => 4
  | 37 => 4
  | 38 => 4
  | 39 => 4
  | 40 => 4
  | 41 => 4
  | _ => 0

/-- Its level of the defect. -/
def lvLevel : ℕ → ℚ
  | 0 => 125 / 10000
  | 1 => 133333 / 10000000
  | 2 => 1 / 10
  | 3 => 5 / 10
  | 4 => 1
  | 5 => 2
  | 6 => 4
  | 7 => 125 / 10000
  | 8 => 133333 / 10000000
  | 9 => 1 / 10
  | 10 => 5 / 10
  | 11 => 1
  | 12 => 2
  | 13 => 4
  | 14 => 125 / 10000
  | 15 => 133333 / 10000000
  | 16 => 1 / 10
  | 17 => 5 / 10
  | 18 => 1
  | 19 => 2
  | 20 => 4
  | 21 => 125 / 10000
  | 22 => 133333 / 10000000
  | 23 => 1 / 10
  | 24 => 5 / 10
  | 25 => 1
  | 26 => 2
  | 27 => 4
  | 28 => 125 / 10000
  | 29 => 133333 / 10000000
  | 30 => 1 / 10
  | 31 => 5 / 10
  | 32 => 1
  | 33 => 2
  | 34 => 4
  | 35 => 125 / 10000
  | 36 => 133333 / 10000000
  | 37 => 1 / 10
  | 38 => 5 / 10
  | 39 => 1
  | 40 => 2
  | 41 => 4
  | _ => 0

/-- The first coupling of the grid at which the defect is above the level. -/
def lvFirst : ℕ → ℚ
  | 0 => 5658 / 10000
  | 1 => 5705 / 10000
  | 2 => 7309 / 10000
  | 3 => 8519 / 10000
  | 4 => 8959 / 10000
  | 5 => 9361 / 10000
  | 6 => 9774 / 10000
  | 7 => 9227 / 10000
  | 8 => 9241 / 10000
  | 9 => 9979 / 10000
  | 10 => 10486 / 10000
  | 11 => 10693 / 10000
  | 12 => 10901 / 10000
  | 13 => 11150 / 10000
  | 14 => 9661 / 10000
  | 15 => 9666 / 10000
  | 16 => 10225 / 10000
  | 17 => 11207 / 10000
  | 18 => 11357 / 10000
  | 19 => 11513 / 10000
  | 20 => 11736 / 10000
  | 21 => 5137 / 10000
  | 22 => 5176 / 10000
  | 23 => 6497 / 10000
  | 24 => 7681 / 10000
  | 25 => 8151 / 10000
  | 26 => 8581 / 10000
  | 27 => 8989 / 10000
  | 28 => 7109 / 10000
  | 29 => 7154 / 10000
  | 30 => 8657 / 10000
  | 31 => 9371 / 10000
  | 32 => 9557 / 10000
  | 33 => 9680 / 10000
  | 34 => 9832 / 10000
  | 35 => 9074 / 10000
  | 36 => 9079 / 10000
  | 37 => 9409 / 10000
  | 38 => 9810 / 10000
  | 39 => 9898 / 10000
  | 40 => 9937 / 10000
  | 41 => 10012 / 10000
  | _ => 0

/-- The last coupling of the grid at which it crosses upward. -/
def lvLast : ℕ → ℚ
  | 0 => 5658 / 10000
  | 1 => 5705 / 10000
  | 2 => 7309 / 10000
  | 3 => 8519 / 10000
  | 4 => 8959 / 10000
  | 5 => 9361 / 10000
  | 6 => 9774 / 10000
  | 7 => 9227 / 10000
  | 8 => 9241 / 10000
  | 9 => 9979 / 10000
  | 10 => 10486 / 10000
  | 11 => 10693 / 10000
  | 12 => 10901 / 10000
  | 13 => 11150 / 10000
  | 14 => 9661 / 10000
  | 15 => 9666 / 10000
  | 16 => 10225 / 10000
  | 17 => 11207 / 10000
  | 18 => 11357 / 10000
  | 19 => 11513 / 10000
  | 20 => 11736 / 10000
  | 21 => 5137 / 10000
  | 22 => 5176 / 10000
  | 23 => 6497 / 10000
  | 24 => 7681 / 10000
  | 25 => 8151 / 10000
  | 26 => 8581 / 10000
  | 27 => 8989 / 10000
  | 28 => 7109 / 10000
  | 29 => 7154 / 10000
  | 30 => 8657 / 10000
  | 31 => 9371 / 10000
  | 32 => 9557 / 10000
  | 33 => 9680 / 10000
  | 34 => 9832 / 10000
  | 35 => 9074 / 10000
  | 36 => 9079 / 10000
  | 37 => 9409 / 10000
  | 38 => 9810 / 10000
  | 39 => 9898 / 10000
  | 40 => 9937 / 10000
  | 41 => 10012 / 10000
  | _ => 0

/-- The number of upward crossings. -/
def lvCrossings : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | _ => 0

/-- The half width from the error of the defect. -/
def lvHalfWidth : ℕ → ℚ
  | 0 => 184 / 10000
  | 1 => 184 / 10000
  | 2 => 36 / 10000
  | 3 => 10 / 10000
  | 4 => 6 / 10000
  | 5 => 3 / 10000
  | 6 => 2 / 10000
  | 7 => 833 / 10000
  | 8 => 833 / 10000
  | 9 => 272 / 10000
  | 10 => 44 / 10000
  | 11 => 22 / 10000
  | 12 => 13 / 10000
  | 13 => 10 / 10000
  | 14 => 585 / 10000
  | 15 => 585 / 10000
  | 16 => 566 / 10000
  | 17 => 83 / 10000
  | 18 => 83 / 10000
  | 19 => 39 / 10000
  | 20 => 32 / 10000
  | 21 => 119 / 10000
  | 22 => 119 / 10000
  | 23 => 21 / 10000
  | 24 => 6 / 10000
  | 25 => 4 / 10000
  | 26 => 3 / 10000
  | 27 => 2 / 10000
  | 28 => 1806 / 10000
  | 29 => 1806 / 10000
  | 30 => 223 / 10000
  | 31 => 43 / 10000
  | 32 => 19 / 10000
  | 33 => 8 / 10000
  | 34 => 9 / 10000
  | 35 => 173 / 10000
  | 36 => 173 / 10000
  | 37 => 156 / 10000
  | 38 => 28 / 10000
  | 39 => 28 / 10000
  | 40 => 12 / 10000
  | 41 => 23 / 10000
  | _ => 0

/-- `MR6`. At every level the defect crosses once on the grid. -/
theorem lv_one_crossing :
    ∀ i < 42, lvCrossings i = 1 ∧ lvFirst i = lvLast i := by
  intro i hi
  interval_cases i <;> norm_num [lvCrossings, lvFirst, lvLast]

/-- `MR6`. At every level and for both groups the coupling of the crossing rises from a side
to the next. -/
theorem lv_rises_with_side :
    ∀ i < 14, lvFirst i < lvFirst (i + 7) ∧ lvFirst (i + 21) < lvFirst (i + 28) := by
  intro i hi
  interval_cases i <;> norm_num [lvFirst]

/-- The group of the row `i` of the shifts between the sides 2 and 3. -/
def lvTwoGroup : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | _ => 0

/-- Its level. -/
def lvTwoLevel : ℕ → ℚ
  | 0 => 125 / 10000
  | 1 => 133333 / 10000000
  | 2 => 1 / 10
  | 3 => 5 / 10
  | 4 => 1
  | 5 => 2
  | 6 => 4
  | 7 => 125 / 10000
  | 8 => 133333 / 10000000
  | 9 => 1 / 10
  | 10 => 5 / 10
  | 11 => 1
  | 12 => 2
  | 13 => 4
  | _ => 0

/-- The crossing at the side 2. -/
def lvTwoSideTwo : ℕ → ℚ
  | 0 => 5658 / 10000
  | 1 => 5705 / 10000
  | 2 => 7309 / 10000
  | 3 => 8519 / 10000
  | 4 => 8959 / 10000
  | 5 => 9361 / 10000
  | 6 => 9774 / 10000
  | 7 => 5137 / 10000
  | 8 => 5176 / 10000
  | 9 => 6497 / 10000
  | 10 => 7681 / 10000
  | 11 => 8151 / 10000
  | 12 => 8581 / 10000
  | 13 => 8989 / 10000
  | _ => 0

/-- The crossing at the side 3. -/
def lvTwoSideThree : ℕ → ℚ
  | 0 => 9227 / 10000
  | 1 => 9241 / 10000
  | 2 => 9979 / 10000
  | 3 => 10486 / 10000
  | 4 => 10693 / 10000
  | 5 => 10901 / 10000
  | 6 => 11150 / 10000
  | 7 => 7109 / 10000
  | 8 => 7154 / 10000
  | 9 => 8657 / 10000
  | 10 => 9371 / 10000
  | 11 => 9557 / 10000
  | 12 => 9680 / 10000
  | 13 => 9832 / 10000
  | _ => 0

/-- The shift the record prints. -/
def lvTwoShift : ℕ → ℚ
  | 0 => 3570 / 10000
  | 1 => 3536 / 10000
  | 2 => 2670 / 10000
  | 3 => 1967 / 10000
  | 4 => 1734 / 10000
  | 5 => 1539 / 10000
  | 6 => 1376 / 10000
  | 7 => 1972 / 10000
  | 8 => 1978 / 10000
  | 9 => 2160 / 10000
  | 10 => 1690 / 10000
  | 11 => 1406 / 10000
  | 12 => 1099 / 10000
  | 13 => 844 / 10000
  | _ => 0

/-- The shift over `log (3/2)`, as printed. -/
def lvTwoRate : ℕ → ℚ
  | 0 => 8804 / 10000
  | 1 => 8721 / 10000
  | 2 => 6585 / 10000
  | 3 => 4852 / 10000
  | 4 => 4277 / 10000
  | 5 => 3797 / 10000
  | 6 => 3393 / 10000
  | 7 => 4864 / 10000
  | 8 => 4877 / 10000
  | 9 => 5327 / 10000
  | 10 => 4168 / 10000
  | 11 => 3467 / 10000
  | 12 => 2710 / 10000
  | 13 => 2081 / 10000
  | _ => 0

/-- The rate times `log 2`, as printed. -/
def lvTwoPerDoubling : ℕ → ℚ
  | 0 => 6103 / 10000
  | 1 => 6045 / 10000
  | 2 => 4564 / 10000
  | 3 => 3363 / 10000
  | 4 => 2965 / 10000
  | 5 => 2632 / 10000
  | 6 => 2352 / 10000
  | 7 => 3371 / 10000
  | 8 => 3381 / 10000
  | 9 => 3692 / 10000
  | 10 => 2889 / 10000
  | 11 => 2403 / 10000
  | 12 => 1879 / 10000
  | 13 => 1442 / 10000
  | _ => 0

/-- The width the record prints. -/
def lvTwoWidth : ℕ → ℚ
  | 0 => 1017 / 10000
  | 1 => 1017 / 10000
  | 2 => 308 / 10000
  | 3 => 54 / 10000
  | 4 => 28 / 10000
  | 5 => 17 / 10000
  | 6 => 12 / 10000
  | 7 => 1924 / 10000
  | 8 => 1924 / 10000
  | 9 => 244 / 10000
  | 10 => 49 / 10000
  | 11 => 23 / 10000
  | 12 => 11 / 10000
  | 13 => 10 / 10000
  | _ => 0

/-- `MR6`. The printed shift is the difference of the two crossings within `10⁻⁴`. -/
theorem lvTwoShift_eq :
    ∀ i < 14, |lvTwoShift i - (lvTwoSideThree i - lvTwoSideTwo i)| ≤ 1 / 10000 := by
  intro i hi
  interval_cases i <;> norm_num [abs_le, lvTwoShift, lvTwoSideThree, lvTwoSideTwo]

/-- `MR6`. Every printed shift per doubling is at least `1442/10⁴`. -/
theorem lvTwoPerDoubling_ge :
    ∀ i < 14, 1442 / 10000 ≤ lvTwoPerDoubling i := by
  intro i hi
  interval_cases i <;> norm_num [lvTwoPerDoubling]

/-- `MR6`. Between the sides 2 and 3 every printed shift per doubling is above the one-loop
step. -/
theorem step_lt_lvTwoPerDoubling :
    ∀ i < 14, su2OneLoopStep < ((lvTwoPerDoubling i : ℚ) : ℝ) := by
  intro i hi
  have h := lvTwoPerDoubling_ge i hi
  have h' : ((1442 / 10000 : ℚ) : ℝ) ≤ ((lvTwoPerDoubling i : ℚ) : ℝ) := Rat.cast_le.mpr h
  have h1 := su2OneLoopStep_lt
  push_cast at h'
  linarith

end Aperanton.MeasuredRowsOfTheInstrumentsBesideTheKernelConstants4D
