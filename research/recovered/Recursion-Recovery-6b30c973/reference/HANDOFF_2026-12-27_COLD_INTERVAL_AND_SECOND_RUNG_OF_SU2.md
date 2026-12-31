# Hand-off of 2026-12-27: the cold interval of SU(2) and the second rung

Times EST. "root n" is line n of `LEAN/aperanton/Aperanton.lean` (2909 lines at commit 56dccac311). `L` = `LEAN/aperanton/Aperanton`,
`H` = `STDLIB/build/aperanton/exothen2/unify/hand_20261210b`, `SW` = `H/proofplan_1219/sw`, `R` = `SW/level0_1226/raise`.

Kinds: **[L]** a theorem of the library, checked by the kernel; **[P]** a proof on paper; **[E]** an enumeration in integers; **[N]** a number in
double precision. [P], [E] and [N] support no line of kind [L].

`χ = Re tr U` in `[-2, 2]`, weight `exp(βχ)` on every square, `A(β, N) = 2 log Z(N, 2N, 2N, 2N) - log Z(2N, 2N, 2N, 2N)` = `swapDefect4D`.
`β` is cold (`ColdCoupling`) when some `N > 0` has `A(β, N) ≤ 1/80`. `q = ∫ spatW` is the total of the weight of the slice `(Z/4)³`.

## 0. What stands

1. **[L] Every coupling `0 ≤ β ≤ 0.32957` of SU(2) is cold**: `su2_coldCoupling_upto_first_rung`, root 2882. No hypothesis beside the interval.
2. **[L] One box under `31/200` is enough**, at any side, for every compact group and every continuous unitary representation:
   `wilson_box_under_the_mirrors`, root 2850.
3. **[P, E, N] The box of the second rung reads at most `0.10925`, under `31/200`**, at every `β` of `[0.48890, 0.48892]` (first evaluation `0.12108`); with
   item 2 these couplings are cold. In the library this is a theorem with ONE premise, `hoth` of `su2_second_rung_of_other_choices_mirrors`, root 2851. That
   premise is what the paper proof proves; there is no Lean term for it.
4. **[P, N] All spin assignments of degree twelve and more**, every spin and every support, have a centred norm of at most `0.0542` (first evaluation
   `0.06874`), at every `0 ≤ β ≤ 0.48892` on the slice of side four.
5. **Scope.** Items 1 to 4 speak of finite boxes at fixed couplings. The end theorem of SU(2) has eleven hypotheses (section 5e), all of them inputs;
   a mass gap in the continuum is not claimed anywhere here.

## 1. The roots of this line since 2026-12-26 18:40 [L]

| root | commit, time | module in `L` | what it holds |
|---|---|---|---|
| 2838 | 6233b14df7, 18:42 | `EachOddSideOfAClassHalvesItsSquaresAndTheThreeDoublingsOfASlice4D` | a class of levels with `p` odd sides has squares at most `(1/2)^p` times the square of its sum; the three doublings, as statements on numbers |
| 2849 | bbd5bdfaf3, 19:14 | `HexagonsOfTheCubesAndTheLinesWithAStepOnTheSliceOfSideFourAndTheirPartOfTheMeans4D` | the cycles of six links enter the conditional means with at most `0.0577 q²` |
| 2850 | 7f2bfdbafb, 19:16 | `MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D` | `A(N) < 31/200` gives `A(2N) ≤ (32/5) A(N)²` and a side with `A ≤ 1/80` |
| 2851 | 16cefae4c5, 19:20 | `SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D` | the second rung from `hoth`; the same from two sums |
| 2853 | 78cf07dfcf, 19:24 | `EveryCouplingOfSU2FromZeroToTwentyEightHundredthsIsCold4D` | every `0 ≤ β ≤ 28/100` is cold |
| 2877 | 0556cc2128, 20:43 | `SecondRungOfSU2WithTheCyclesOfTheLengthsSixAndEightPaid4D` | the second rung from `hnear` and `hrest`; the cycles of eight links cost at most `0.0427 q²` |
| 2878 | 6c4c545e25, 20:48 | `SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D` | a level is cold exactly if one box has `levelDefect (k+1) N - weightedMove k N < 31/200` |
| 2882 | 998a52f778, 21:32 | `EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D` | item 1 above |
| 2898 | 0761d00d67, 00:21 | `MeanOfTheWordOfTwoSidesOfASquareOfSU2IsALevelTimesAMemberAtTheSecondWindow4D` | the mean of two sides of a square is a level at most `0.485` times a member, at every field |
| 2899 | 5b3e03e826, 00:24 | `MeanOverSeparatedRunsOfAWalkOfTheSliceIsAProductOfLevelsTimesAMember4D` | the mean over separate runs of a walk is the product of their levels times a member |

Each has a build with no error and no warning, a probe of its names inside `[propext, Classical.choice, Quot.sound]` (`H/build_set1224*.verdict.txt`),
and a forged claim that the kernel refuses with one error (section 3). The statements, their sources and the chain between them are in
`DOCS/MILESTONE_FROM_THE_MIRRORS_TO_THE_COLD_INTERVAL_OF_SU2_2026-12-26.md`.

## 2. The proof from degree twelve upward [P, N]

**Page:** `LEAN/aperanton/RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md` (8e1c814bd0, 7015b28d74).
**Programs, stored sums, outputs:** `R/`.

**Hypotheses.** SU(2); Wilson's weight; the slice of side four. The bound of item 4 asks `0 ≤ β ≤ 0.48892` and nothing else. Item 3 asks
`0.48890 ≤ β ≤ 0.48892`, because its two inputs of low degree are stated there.

| part of the sum | bound | kind | where |
|---|---:|---|---|
| the 240 four-link walks | `0.0782` | [L] | root 2405, `sum_pairs_four_link_walks_le_classes` |
| degrees six, eight, ten, all spins | `0.13534` | [P, E] | `LEAN/aperanton/SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md`, sections 1 to 4 and 6 (c2ca0f73cb) |
| degree twelve and more, all spins | `0.06874` | [P, N] | the page above, sections 2 to 7 |
| the whole covariance | `0.28228` | sum | the box allows `0.2838 · 1.13 = 0.320694` |

For `hoth` the last two count: `(0.13534 + 0.06874)² = 0.0416486`, the premise allows `0.042025`. The largest number it allows for the high degrees is
`0.06966`.

**A second evaluation**, with the raise `z = 1.46` in the place of `1.4875` (section 11 of the page), the same program and all checks run again: degree twelve and
more at most `0.0542`, the whole covariance `0.26774`, the box `0.10925`, the sum of `hoth` `0.03593`. Degree ten and more: at most `0.11553`, so the box also
holds with lists for the degrees six and eight alone (`0.0782 + 0.11226 + 0.11553 = 0.30599`, the box at most `0.14154`).

**The steps on paper.** (i) The weight of the squares with a time side is raised, `R_m → z^m R_m` with `z = 1.4875`; a part of degree at least `D` is at most
`z^(-D)` times the raised kernel. (ii) Three doublings in the space directions, with the parities of the windings, bring the box `(2; 4, 4, 4)` down to the
torus `2⁴`. (iii) A Cauchy-Schwarz bound at every site and Hölder's inequality with the exponent four. (iv) A bound of the vectors that are left out at a
site. **The numbers:** 1832 classes of a site with 1350740 vectors each, and the sum over the closed sets of `2⁴` (840 classes times `2²⁴`), in double
precision with the rounding paid as section 7 of the page says.

**Run it** (from `R/`):

~~~sh
g++ -O3 -march=native -std=c++17 -pthread -o high_degrees.exe high_degrees.cpp
./high_degrees.exe 1.4875 5 site_sums_z1.4875.txt 11 24 11   # everything from nothing: 36 min with five threads
./high_degrees.exe 1.4875 5 site_sums_z1.4875.txt            # from the stored site sums: 11 s, high_degrees_z1.4875.out
sh run_checks.sh 1.4875 site_sums_z1.4875.txt 68740          # all checks: 10 min, exit 0, checks_z1.4875.out
node premise_test.cjs 68740                                  # the premise hoth, fractions of integers, premise_test.out
./high_degrees.exe 1.46 6 site_sums_z1.46.txt 12 10 11       # the second evaluation: 44 min, high_degrees_z1.46.out
sh run_checks.sh 1.46 site_sums_z1.46.txt 54200              # its checks: exit 0, checks_z1.46.out
node start_at_ten.cjs 115530                                 # the box without the lists of degree ten, start_at_ten.out
node cut_test.cjs 1.4875                                     # the cut at the index 24, fractions of integers, cut_test.out
node kernel_levels.cjs                                       # degrees six to ten on the levels of the kernel, kernel_levels.out
~~~

## 3. Checks, and what is refused on purpose

| check of 2026-12-27 | result |
|---|---|
| the sum over the closed sets, sector by sector in low orders, against 1132 enumerated closed surfaces of at most eight squares [E] | 0 differences |
| the same sum by a second program [N] | `0.06873` against `0.068735`; at `z = 1.46` `0.05419` against `0.054193` |
| 27 site sums by a second program with another order of elimination [N] | equal to `3e-9` |
| the bound of the vectors left out, on all 1832 classes [N] | holds; at most `0.0512` of it is used |
| space coupling zero, against integrals over conjugacy classes [N] | exact values below the bounds in all four sectors |
| one doubling on exact partition functions, four pairs of signs [N] | holds |
| the assignments of the degrees 4, 6, 8, 10 through one link by a second enumeration [E] | `5 + 80 + 2850 + 68660`, the lists of the page on degree ten |
| the program of the page on degree ten, run again [E] | exit 0, all its assertions hold |

**Refused programs:** `0.108` in the place of `0.06874` in the cold test; `0.0697` in the premise; `0.1303` in the test without the lists of degree ten; the
doubling without the odd sector (at `z = 4` it lies below the exact value); the bound without the parities (`0.287`, the box fails). **Refused by the kernel**,
one forged claim for each root, texts and refusals in `SW/entry_1226/<name>.fg.lean`, `.fg.out`:

| root | name | the forged claim |
|---|---|---|
| 2838 | `odd` | the last doubling with `34/1000` in the place of `35/1000` |
| 2849 | `hex` | the four numbers of the length six under `576/10000` |
| 2850 | `mirror` | the mirror commutes with every turn of the slice |
| 2851 | `paid` | the two numbers of the centred form under `801/10000` |
| 2853 | `interval` | the trace of one step up to `28/100` under `2618/10000` |
| 2877 | `oct` | the three numbers of the length eight under `426/10000` |
| 2878 | `move` | the signed move from below at half the price of the curvature |
| 2882 | `cold` | the last number under `794/10000`; at the first rung it is `0.0794289` |
| 2898 | `two` | the level of two sides under `475/1000`; at the aligned field it is `0.4769` |
| 2899 | `runs` | half the product of the levels; two empty words refute it |

**An error found and repaired.** An earlier version of `high_degrees.cpp` read a table of 25 powers up to the index 48 and printed `0.06662`, too small. The
comparison with the second program found it. The table has 49 entries; every number above is from the repaired program.

**A comment corrected.** At the cut of the indices (24) the same file said that what is left out is below `1e-30`. The first coefficient left out is `7e-28`. The cut
changes no sum by more than `4e-19` of itself, the program pays `1e-9` at every value, and no number changes: the two versions compile to the same machine code
(`cut_test.cjs`).

## 4. Checks of neighbouring papers

| subject | record | outcome |
|---|---|---|
| the two papers on the criteria E112 and E123 | `DOCS/CHECK_OF_THE_HANDOFF_ON_THE_TWO_FIELD_HEADS_E112_E123_2026-12-26.md` (a123e936a6) | read against the library; two PDFs and two scripts it names are not on this machine |
| the page on the odd windings and the relative cut, 4347c43039 | `DOCS/CHECK_OF_THE_WINDING_PAGE_AND_THE_RELATIVE_SPIN_CUTOFF_2026-12-26.md` (099c651d2c) | stands; the word "even" for `L` can be dropped |
| the star charge of the simple cycles at `K₆`, `K₄`, `K₃` | `LEAN/aperanton/StarChargeOfTheSimpleCyclesAndTheOddWindingsAtTheSecondRung4D.md` (099c651d2c) | rooms `.025604`, `.029943`, `.023182` with the odd windings carried whole |
| the binary sum of degree twelve and the growing transfers | `DOCS/CHECK_OF_THE_BINARY_SPIN_SUM_AND_OF_THE_GROWING_TRANSFERS_2026-12-27.md` (23bedc242f) | stands; it leaves the rooms `.0105`, `.0148`, `.0081` |

## 5. Open, as typed statements

**(a) `hoth`, root 2851** (the one premise of the second rung):

```lean
∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
  ∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), restCoef β N i * restCoef β N j *
      wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2 ≤
    42025 / 1000000 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4
```

On paper: section 2. For the kernel: the raise, the doublings with the parities, the bound at a site, Hölder's inequality, the bound of the omitted vectors,
the site sums and the sum over the closed sets as certificates, and the degrees six to ten.

**The levels in it.** The degrees six to ten rest on levels of runs of links. On the page on degree ten these are bounds on paper; the library has a theorem
for every one of them (roots 2283, 2898, 2478, 2280, 2659), and with the numbers of the library the sum of `hoth` is at most `0.03624 q⁴`, with the first
evaluation `0.04199 q⁴` (`kernel_levels.cjs`, section 12 of the page). So a Lean proof needs no new level.

**(b) `hnear` and `hrest`, root 2877** (another way to the same rung). With `0 ≤ s ≤ 0.1046` and `m + 0.205 (s + 0.1004) ≤ 0.042025`, for every `β` of the
same window and every `N`: `hnear`, the sum of (a) over the pairs `(i, j)` with a common link is at most `m q⁴`; `hrest`, the sum of `choicePart β N J` over
the choices `J` outside the lists of the cycles of six and of eight links is at most `s q²`. Members:

* in the kernel: the cycles of six links (`0.0577`) and of eight links (`0.0427`) in the conditional means; the levels `0.6526`, `0.485`, `0.38` of one,
  two, three sides of a square (roots 2899, 2898, 2478) and their product over separate runs (root 2899);
* a number with such levels: the near pairs of the lengths six and eight, `0.0156` where single links give `0.0338`
  (`SW/milestone_1226/near_pairs_runs.out`);
* open: the near pairs of all other choices; in `hrest` the other supports of eight links, the unions, ten links and more, the spins above one half.

The paper proof of (a) does not serve (b): for the sum of `hnear` it gives `0.008239 + 2 · 0.13534 · 0.0542 + 0.0542² = 0.0259`, above the `0.0214` that the
budget leaves at `s = 0`, and `hrest` has its coefficients in the first power.

**(c) The couplings between.** The kernel has no statement on `0.32957 < β < 0.48890`. Root 2877 and root 2851 conclude at one coupling, the second two-loop
step from `1/10`. The bound of the high degrees holds on the whole interval; the inputs of degree four to ten are stated on the window
alone. The third point of the orbit is near `0.6266`; there the raise would have to begin at a degree between 16 and 25 (an estimate).

**(d) Every later coupling.** Root 2878: level `k` is cold from level `k + 1` if one `ℓ < 31/200` has `-ℓ ≤ weightedMove s β k N` at sides `N` as large as
we like. Open at every level for Wilson's weight at an unbounded sequence of couplings. The other form is the premise (C) of `wilson_cold_of_returns`: one
side, then the two seam parameters, then the number of rounds, one number for the four boxes. `3/20 < 31/200` supplies nothing of it.

**(e) The end theorem of SU(2)**, root 2908, `su2_complete_of_cold_schedule_with_furtherMixing`, asks eleven inputs: `ColdSchedule` (every rung of an unbounded
two-loop schedule at `1/80`); `CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp`; `PairRungStepsFrequently` for the pseudoscalar pair, the stress
pair and the pair of the difference field; `JointExcessVarianceHyp`; `ReflectionAtCurvatureChannelsHyp`; `RotationConjunctAtRanksHyp`;
`WardConjunctOfTheTowerAtScheduleHyp`; `ChargeRelationAtSignsHyp`; `ExpansionConjunctsOfTheTowerAtScheduleLimitHyp`. This line works on the first alone, at
its smallest couplings.

## 6. Owed

1. **Texts after the change of the stress row (f05d7b10ad).** The stored declarations of 178 modules were read again by the kernel in the place of a
   compile. Two of their texts were compiled since, with no error and no warning. 176 wait, 48 of them name the changed row: the list with the seconds on
   record is `SW/sign_1226/runs/text_check.open.txt` (79 min for the 48, 2.8 h for the others). One of the 48 was stopped at its time limit, with one style
   warning and no error. In a free slot, as often as needed (each hold ends by itself):
   `bash H/proofplan_1219/hb/hold_run.sh SW/sign_1226/text_check.sh`.
2. **The working copy `C:/iii_local_build/stress_sign_20261226`** (24 GB) is read by that script. When 1 is done it can go. Its `aperanton/.lake/packages`
   is a junction to the packages of the library: take the junction away first (`cmd /c rmdir`), then the folder.
3. **The preprint** has the passages for the roots 2877, 2878, 2882 (f428b90c90), 2898 and 2899 (615c4ab5cb). It holds statements of the kernel; the paper
   proof of section 2 stands on its page alone.
4. **A Lean module that begins (b)**, designed, no text: the runs of one square as `MeanIsLevel` (three sides `0.38` from root 2478, two sides `0.485` from
   root 2898); two consecutive steps of a walk on different axes are two sides of one square; then the count of `choicePart` and of the near pairs by runs on
   the lists of root 2641 and root 2877.

## 7. The next step

For the kernel: Lemma 1 of the page (three doublings with the parities of the windings) as a statement on a positive operator that commutes with a change of
sign, beside root 2838, whose doublings are of the same kind. It is free of numbers and is used by every later rung. (Every level of a run of links that the
degrees six to ten need is a theorem already: section 5a.) Then Lemmas 2 and 3 on the torus `2⁴`, then the certificates.

On paper: the third point of the orbit asks another way to the degrees below 16; the lists end there.

## 8. A decision that waits for the owner of the target

The clauses `hPin_poly`, `hPin_loopPoly`, `hPin_faithfulLoop` of the target (root 391) leave the mixing lists free, so the row of a word may cancel its own
monomial and read another field. Two clauses that tie each row to its own monomial are written in `SW/sign_1226/ROWS_OF_WORDS_AND_LOOPS.md`. They ask more of
the target and touch about as many texts as the change of the stress row.
