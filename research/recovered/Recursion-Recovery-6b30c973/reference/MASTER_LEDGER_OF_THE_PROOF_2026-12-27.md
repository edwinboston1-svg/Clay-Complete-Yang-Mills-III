# Master ledger of the proof, 2026-12-27

This page names, for every implication between the lattice and the target, the theorem, its hypotheses with their order of quantifiers, the kind of its proof, and what stays a
hypothesis. The Lean statements themselves are copied from the files by a program into the companion page
[MASTER_LEDGER_OF_THE_PROOF_2026-12-27_LEAN_STATEMENTS.md](MASTER_LEDGER_OF_THE_PROOF_2026-12-27_LEAN_STATEMENTS.md), with file, line, root and SHA-256 of each file.

**Verdict.** The four-dimensional theory with a mass gap is NOT proved. The target `ClayYangMillsStatement4D` has 337 theorems of the library that conclude it or one of its three
forms, and every one of them has hypotheses. For SU(2) the newest of them (root 2908) has eleven. Each of the eleven is open. This page claims nothing beyond the statements it names.

**What stands without a hypothesis** (in the kernel):

* every coupling `0 ≤ β ≤ 32957/100000` of Wilson's SU(2) has a cold box (root 2882);
* one box with `A(β, N) < 31/200` is enough for a cold box at the same coupling, for every compact group and every continuous unitary representation (root 2850);
* cold boxes along the schedule give the gap `log(20/17)/ℓ_conf` in physical units to every limit of the separated Schwinger functions (roots 372, 461, 293);
* the tools of section 5: for SU(2) a field is refilled in a box at a cost free of the side of the box (roots 2907, 2911) and cut off round a box (2913), any field in a ball is forgotten by a chain of steps that repair
  first (2920), a rough hole can be resampled (2912), and a rough plaquette of Wilson's law is rare at every outside of a fixed ball (2926, 2927);
* for SU(2) the target follows from eleven statements on ONE tower whose exponents at the curvature channels are 4, so that the tilts in the signed estimate stay bounded (root 2908).

Words: KERNEL = a theorem of the library, built, its axioms read. PAPER = proved by hand, no Lean text. PROGRAM = an enumeration in integers or a number in double precision. OPEN = no
proof in any of these kinds. A result of the kind PAPER or PROGRAM is never a proof of a Lean premise here.

## 1. Pins

| what | value |
|---|---|
| library | `LEAN/aperanton/Aperanton/`, root file `LEAN/aperanton/Aperanton.lean`: a root's number is its line number at HEAD |
| state read | HEAD `d8f102ca98` (2026-12-27 06:32), 2927 roots; newest end theorem: root 2908, commit `c51d0165f8`; none of the roots 2909 to 2927 names the target or one of its three forms |
| toolchain | `leanprover/lean4:v4.35.0`, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| import closure of root 2908 | 1416 modules: every source is the text that was compiled and is HEAD's text, every compiled file has its recorded bytes, all 3260 import edges agree (section 8) |
| axioms | all 133403 theorems up to root 2788 use only `propext`, `Classical.choice`, `Quot.sound`; root 2908: 33 names asked, the same answer |
| count of concluding theorems | `H/proofplan_1219/vf/desk_1226/concl_2908.json` |

`H` = `STDLIB/build/aperanton/exothen2/unify/hand_20261210b`. Lean files without a folder are in `LEAN/aperanton/Aperanton/`.

## 2. The target

`ClayYangMillsStatement4D` (`ClayCompleteJaffeWittenTarget4D.lean`:1573, root 391): for EVERY compact connected simple Lie group there is a datum `L` with
`Nonempty (ClayCompleteYangMills4D G L)` (:1532). That structure extends `GroundedYangMills4D` (`ClayMillenniumSpec4D.lean`:1582, its core :1412). What a member has to hold:

| requirement of the problem | fields |
|---|---|
| the theory is the limit of Wilson's lattice theory | `N_lat`, `a_lat → 0`, physical side `N·a → ∞`, `β_lat → ∞`, `φ_lat` gauge invariant, shift covariant, local, continuous; `schwinger` with `hLattice_origin` |
| Euclidean axioms | temperedness, shifts, O(4), permutations, `hSchwinger_rp2` (reflection positivity) |
| Hilbert space and Wightman axioms | `H`, `Ω`, unitary `U_poincare`, Wightman distributions with shift, Lorentz covariance, locality, dense states, inner products; the tube function with its two boundary bridges (`cp10_tube_holo`) |
| positive physical gap | `Δ` with `hΔ_pos`, the spectrum in `VacuumOrMassShell4D Δ`, `hTube_massGap` |
| the theory is not trivial | `hPos_variance`, `hExcited_nonempty`, `hUrsell4_ne_zero` |
| agreement with the asymptotically free theory at short distance | `jw1_local_poly`, `jw2_asymptotic_freedom`, `jw3_stress_tensor`, `jw4_wilson_ope` |

One property of the target as typed is to be known by its reader: the clauses `hPin_poly`, `hPin_loopPoly`, `hPin_faithfulLoop` leave the mixing lists free, so a row could cancel its
own monomial and read another field. In root 2908 the heads of the rows are held by lower bounds of their factors (`hzo_lo`, `hlow`). Two clauses that tie each row to its own monomial are
written in `H/proofplan_1219/sw/sign_1226/ROWS_OF_WORDS_AND_LOOPS.md`.

## 3. The end theorem of SU(2) and its eleven hypotheses

`su2_complete_of_cold_schedule_with_furtherMixing` (`EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean`:1326, root 2908).

**Order of the data.** First `ℓ_conf > 0`, `z_tr₀ ≠ 0`, `M ≥ 1`, `b`, `e`, `K` with `m ≤ K m`; then the factors of the rows with polynomial bounds in `1/a_m`, the free mixing `X` (zero at four
different indices), the exponents `p_uv` (4 at the pseudoscalar and at the stress (0,1), linear in the dimension on loops). Then H1 to H5. Then the theorem GIVES two sequences `cw`, `cl` of zeros and
ones, and for the one tower `T` made with them asks H6 to H11. All eleven are read on the same schedule and the same torus.

| | hypothesis | order of quantifiers | place | state |
|---|---|---|---|---|
| H1 | `ColdSchedule F₂ M b e` | `2c₁ ≤ b`, `−c₁ ≤ e m`, `e → 0`, and for EVERY `m`: `A(β_m, 2^m M) ≤ 1/80` | `SignedWilsonIntervals4D.lean`:125, root 1501 | OPEN |
| H2 | `CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp`, four clauses | (1) `∃ C_ann ≥ 1, δ_uv ∈ (0,1], ∀ k ≥ 2, ∃ C_span, ∀ᶠ m, ∀ R ≥ 1` with `R a_m ≤ δ_uv/16`: `E abs(annulus mean)^k ≤ (4 C_ann)^k k! R^(−4k) + C_span e^(−κR)`; (2) for every `k ≥ 2`, `δ`, `R_s`, separated test function: an O(4)-invariant kernel within `ε_m → 0`; (3) steps of the two-point function with summable relative errors at a sequence of radii `t_j`, `(8 t_j)^300 ≤ β_j`; (4) steps of the smeared stress pairings, `t_j^1500 ≤ β_j` | `CarriesOfTheSmearedNumbersOnTheAxis…`:483, root 2565; clauses at `EndTheoremsOfSU2WithTheAnnulusMoments…`:228, root 2489 | OPEN |
| H3, H4, H5 | `PairRungStepsFrequently` for the pseudoscalar pair, the stress pair, the difference pair | `∃ t_j → ∞, e_{j,m} ≥ 0, σ_j → 0`; for frequently many `j`: `Σ_m e_{j,m} ≤ σ_j` and for all `m ≥ j`, all `x` with cell distance in `[t_j, 8 t_j)` in the cone: `abs(S_{m+1} x − S_m x) ≤ e_{j,m} abs(S_m x)` | `CarriesOfTheThreeTowerPairs…`:126, root 2574 | OPEN |
| H6 | `JointExcessVarianceHyp`, THE SIGNED ANNULUS ESTIMATE, on the raw fields of `T` | section 4 | `SeveralAnnulusMeans…`:766, root 2314 | OPEN |
| H7 | `ReflectionAtCurvatureChannelsHyp` | for every `n`, every list of channels with one curvature channel, every separated test function: the reflected mixed function less the mixed function `→ 0` | root 2908's file :771 | OPEN |
| H8 | `RotationConjunctAtRanksHyp` | for every `n`, every list of summands, EVERY rotation `R ∈ SO(4)`, every test function: the turned function less the representation sum `→ 0` | `EndTheoremOfSU2WithEveryStateProved…`:160, root 2769 | OPEN |
| H9 | `WardConjunctOfTheTowerAtScheduleHyp` | for every order, every place of the divergence of the stress row, every test function: `→ 0` | `FiveStatementsInThePlace…`:403, root 2571 | OPEN |
| H10 | `ChargeRelationAtSignsHyp` | for every subsequence with a limit that has the laws, O(4), the gap and a member `ursell ≠ 0`: the stress charge acts as the derivative of translations on every pair of states | `EndTheoremOfSU2WithEveryStateProved…`:200, root 2769 | OPEN |
| H11 | `ExpansionConjunctsOfTheTowerAtScheduleLimitHyp` | for the same limits: a product expansion of every pair of curvature tags with coefficients bounded at the scaling dimension, up to logarithms, and a remainder of every order | `FiveStatementsInThePlace…`:658, root 2571 | OPEN |

**What each has in the kernel.**

* **H1.** Cold couplings: `[0, 32957/100000]` (root 2882). The schedule cannot use them past the first two rungs: with `c₁ = 11/(6π²)` the least coupling that `2c₁ ≤ b`, `−c₁ ≤ e m` allow at the rungs
  `m = 0, 1, 2` is `.2400`, `.3920`, `.5387`, so rung 0 can be served by the kernel, rung 1 only by the window `[.48890, .48892]` (PAPER with PROGRAMS, section 6), and at rung 2 and every later one no
  cold box is known. An equivalent form, checked by hand here from roots 2850 and `carrier_far`: H1 can be met exactly if there are `C` and a phase `b*` such that for every large `j` there are a
  coupling `t_j` and a side `1 ≤ n_j ≤ C 2^j` with `A(t_j, n_j) < 31/200` and `t_j − j c₁ log 2 − (51/121) c₁ log(j log 2) → b*`. The step from rung to rung is typed as `hstep` of
  `coldSequence_of_threeHalvesScalingViolation` (root 2092).
  WHAT H1 SAYS, exactly ([EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md](EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md), section 5, checked here): `A/2 ≤ −log p₀(L) ≤ A`, `p₀(L)` the share of the lowest level in the
  trace over the length `L`, and `p₀^(1/2)` is the affinity of two opposite slices with two independent slices of the vacuum. So at EVERY rung opposite slices of the torus of the fixed side `2 ℓ_conf` forget each other, the sectors of electric flux
  included: one unit of flux has an energy of at least `5.47/ℓ_conf`. A block step leaves partition functions unchanged. So with the class of section 5 at every coupling above a number `κ*`, H1 for all rungs is ONE statement: the weights of the class at `κ*` are cold on a box of a fixed side.
* **H2 (1).** From the chance that a place is rough, at every outside: roots 2894, 2901 (rings of a ladder with a cut-off at every level). That chance is the subject of section 5.
* **H2 (2).** At `k = 2` from H1 and clauses 1, 3 of root 2371 (roots 2529, 2535, 2538, 2581); at every `k` from `ProductBound` and `ShellModulus` (root 2568); `ShellModulus` is held by no theorem.
* **H2 (3), (4), H3 to H5.** Summable steps give the carries (roots 2460, 2565, 2574). The steps themselves are open: they are statements on the mean of two or four fields over one block step.
  One step for a cluster near the unit field: roots 2900, 2909, with the class of the potential, its locality and the chance of a rough place as hypotheses.
* **H6.** `annulusBound_of_jointExcessVariance` (root 2571) and `reducedTowerBounds_of_furtherMixing` (root 2908) carry it to the limit. With exponent 4 the tilt `32 c⁻¹ R⁴/R⁴` is a constant.
  A NECESSARY CONDITION, proved on the page just named, section 6: H6 at one place gives `a² Cov(X, θX) ≤ C_v + a² Var(X) C_lf e^(−γ_lf R)` for the box sum `X` and its mirror image beyond the ball, at every rung with one constant. That is the upper bound of the
  two-point function at the distance `R`. For a mirror pair the signed product is a square, so no choice of signs removes it: any proof of H6 proves this first.
* **H7 to H11.** They are read on the limit of the same tower. The two curvature rows of the exponent 5, whose reflected tilt grows like `R`, belong to the tower of root 2769 and are no premise here.

## 4. From the signed annulus estimate to the limit, the gap, the axioms and the groups

**The scales.**

| quantity | value | limit |
|---|---|---|
| spacing | `a_m = ℓ_conf/(2^m M)` | `→ 0` |
| coupling | `β_m = b + m c₁ log 2 + (51/121) c₁ log(b/c₁ + m log 2) + e_m` | `→ ∞`, of the order `c₁ m log 2` |
| half side of the box of H1 | `2^m M` sites, physical length `ℓ_conf` | fixed length |
| side of the torus of H2 to H11 | `2·2^(K m)·2^m M` sites, `K m ≥ m`, physical length `2^(K m + 1) ℓ_conf` | `→ ∞` |
| annulus | `R_m = ⌊δ/(16 a_m)⌋` | `→ ∞` at fixed `δ` |

Volume and cutoff go to their limits along ONE sequence. No limit of volume at fixed cutoff is taken in the end theorem.

**The signed estimate (H6), in its order.** The numbers `c_weib(α) > 0`, `r_UV > 0`, `γ_lf > 0`, `C_v ≥ 0`, `D ≥ 0` come FIRST. Then: for every `n ≥ 1`, every list `αs` of `n` channels, every `0 < δ ≤ r_UV`
there is `C_lf ≥ 0` such that eventually in `m`, for every `n` places whose physical distances are at least `δ/3`, there is ONE measurable event `E` with

1. for every field `W ∈ E`, every `j < R`, every choice of signs `|a_i| = 32 c_weib(α_i)⁻¹ R^(p_i)/R⁴`, every `r ∈ [0, 1]`: `−n C_v ≤ Σ a_i² Var_W(r a_i) − Var(r)`: the sum of the conditional variances
   of the box sums, tilted, given the outside `W` of the balls of radius `R + j`, less the variance of the whole tilted source;
2. `E[1_E exp(Σ tilt_i |coreOsc_i|)] ≤ D^n`;
3. `P(E^c) ≤ C_lf e^(−γ_lf R)`.

The event is one for all signs, all `j` and all `r`; the numbers are chosen before `n` and `δ`; `C_lf` and the first `m` may depend on `n`, the list and `δ`.

**The implications.**

| step | theorem | hypotheses | conclusion | kind |
|---|---|---|---|---|
| 1 | `annulusBound_of_jointExcessVariance` (`FiveStatementsInThePlace…`:826, root 2571) | H6 | the annulus bound of the tower with the numbers `γ_lf`, `max (2 e^(C_v/2)) D`, `r_UV`, power 1, `c_weib` | KERNEL implication |
| 2 | `reducedTowerBounds_of_furtherMixing` (root 2908's file :856) | step 1, H7, H8, H9, H10, H11 | `ReducedTowerBoundsAtSchedule` | KERNEL implication |
| 3 | `cube_rung_contraction` (root 372), `rescaled_cube_meshContraction_of_cold` (`RescaledScheduleGroundedBridge4D.lean`:237, root 461) | H1; `N₀ a ≤ ℓ` with one `ℓ` for all `m`; one mesh `δ` for all test vectors of a combination; the remainder `(17/20)^(2^k)` times a power of the bounds `→ 0` | `MeshContraction`: contraction by `17/20` over the length `ℓ_conf` for every finite combination | KERNEL implication |
| 4 | `offDiag_hasMassGap_of_meshContraction` (`OffDiagGapMeshLimit4D.lean`:191, root 293) | step 3 and the limits | `OSHasMassGap … (log(20/17)/ℓ_conf)` | KERNEL implication |
| 5 | `complete_on_one_torus_sequence_of_annulus_orders_and_reduced_tower` (`EndTheoremWithTheTowerHypothesisAtTheReducedSurface…`:285, root 2631) | H1, H2, step 2 | ONE strictly increasing subsequence `ν`, limit functionals `S`, their laws, O(4), reality, `ursell ≠ 0`, the Euclidean fields, the gap of step 4, the mixed fields; then the three forms of the target | KERNEL implication |
| 6 | root 2908 | H1 to H11 | the three forms for SU(2) | KERNEL implication |
| 7 | `statement_of_one_torus_sequence_per_group` (`StatementOfTheTargetFromOneTorusSequencePerGroup…`:59, root 1606) | for EVERY compact connected simple group: a simply connected cover with finite kernel, a cold schedule of the cover, `CoverSubExpMGFLayer2AHyp`, the transfer cover to quotient, `MixedBoundsForCarrier` | `ClayYangMillsStatement4D` | KERNEL implication |

**The gap is physical.** The rate is `log(20/17)` per length `ℓ_conf`, and `ℓ_conf` is a fixed positive length while `a_m → 0`; this is what H1 at EVERY rung pays for. A gap at each cutoff in units of the lattice does not give it.

**No circle.** H1 and H2 read lattice expectations at finite cutoff. H10 and H11 read limits that steps 3 to 5 make from H1 and H2, and give no input to these. The recursion of section 5 reads, at a level, that level and finer ones.

## 5. The first missing estimate that reads nothing later, and what could refute it

**Statement P (the chance of a rough place at every outside).** Along the block steps from the finest lattice of spacing `a_m` up to a fixed physical scale: for every `r > 0` there are `c, C, d₀`, free of the level `j`, of `m` and
of the volume, such that for every level `j` with sharpness `κ_j` large, every plaquette `p`, every `d ≥ d₀` and EVERY value of the field outside the ball of radius `d` about `p`,
`P(|U_p − 1| ≥ r | outside) ≤ C e^(−c κ_j r²)`.
It feeds clause (1) of H2 (roots 2894, 2901), the steps of H2 (3), (4), H3 to H5 (roots 2900, 2909) and the step of H1.

The page [THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md](THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md) has the recursion. Its parts:

| part | content | state |
|---|---|---|
| base | Wilson's own law, no block step, fixed ball | KERNEL, roots 2926 and 2927 (section 10.1) |
| E, filling | a field of SU(2) on `Z⁴` is refilled in a box of half side `2^(k+3)` at the cost `C min(D, D^(4/5))`, `D` its energy between the boxes `2^k` and `2^(k+3)`; nothing is asked of the field | KERNEL, roots 2907 (one cube) and 2911 (`exists_filling_of_box`) |
| chain energy | the energy of a chain of block averages bounds the energy of the coarse field | KERNEL, root 2904 |
| H, healing | any field in one ball of the cone is forgotten by a chain of steps that repair first | KERNEL, root 2920 (`healed`), with roots 2910, 2914, 2917, 2919 and 2921 to 2925. What a use of it still asks: the chance of the noise, PAPER, `(2√2)^(N′) e^(−kε/4)`; the three laws of `AverageLaws` for the average that repairs first (then roots 2869 and 2914 give the kernel); clean held values in root 2906 in the place of the unit. Its numbers ask `κ` of the order `10^188·16^(n₀)/r²`, free of the level |
| resampling | with the hole resampled first: `q_j(d) ≤ ν_j + (1 + N q) φ₀ + 2 N² q²` | KERNEL, root 2912 (`chanceOn_le_of_resampled`, `recursion_closes` with `10 N² g ≤ 1`); its hypotheses are the chances `q` and `φ₀` |
| M, clean cut-off | a field with plaquettes at most `s` between the boxes `2^k` and `2^(k+1)` is equal on the box `2^k` to a field that is THE UNIT FIELD off the box `2^(k+2)`, with plaquettes at most `C s` off the box `2^k` | KERNEL, root 2913 (`exists_cut_off`, `exists_cut_off_of_shell`) |
| Q, cost of a clean change | for clean fields `U`, `U'` equal off `G`: `F(U) − F(U') ≥ κ(c₂ E_G(U) − C₂ E_(G⁺)(U')) − errors` | PAPER from the class with exchange and M, by a moving mirror (recursion page, 11.3) |
| F given the coarse field | the same at a given clean coarse field | PAPER from Q and the class (recursion page, 11.4), read line by line by a second reader, two steps completed |
| exchange (b), a fixed number of steps | across a layer on which the coarse field is clean the mixed difference of ANY two changes is at most `κ^C |A|² e^(−c w)` | PAPER for any fixed number of block steps above Wilson's law (recursion page, 11.6, 11.7), read line by line by a second reader, no fault found |
| exchange, constants free of the level | the same bound for the potential of every level, with one rate | PAPER, TWO PROOFS from the class at clean fields and rare rough places. (1) Recursion page, 11.8 (Theorem B) and 11.9: rough places allowed, uses the running `κ_(j+m) ≥ κ_j + b` for a floor; read by two other readers, one split and one choice of lengths corrected, two details added. (2) `DOCS/EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md`, Theorem 1: surfaces of agreement in every level; no floor and no running; read line by line by a second reader, no fault found |
| N, the class at clean fields | at every field with plaquettes at most `(log κ_j)^(−P)` within the distance `(log κ_j)²` the second derivative of `F_j` is within `κ_j^(3/4)` of `κ_j` times that of the least chain energy, and the third is at most `C κ_j`; constants free of the level, for every ladder whose couplings stay above `κ*` | CONDITIONAL on the next row; the implication is PAPER on one road (recursion page, 11.11; its steps 1 and 3 read by a second reader, one term added). The induction is over the levels, finest first; no running of the coupling is used. Two programs check its density identity and the order of its constants, each with a control |
| rough places over ANY coarse field | one block step of side `L = (log κ)^(C₅)` with frames drawn at random in the place of `log₂ L` steps: a change of the fine field in a ball of radius `d` moves the log of the kernel by at most `C(μ d⁴ + a (d/L)³)`, so over every coarse field and every outside a place is rough with a chance at most `exp(polylog − c κ T_r²/2)`; healing is one inequality for every field | PAPER (recursion page, 11.12, lemmas 6 to 9 and the recursion), one road, two programs. It takes the place of the statement (G_m) on rough places, and of statement H on this road |
| **(K_L) and (G_L), the two inputs of N** | **(K_L): the least fine field of one step over a clean coarse field is unique, its plaquettes are at most `C L^(−2)` times those of the coarse field, its lifts fall, it is coercive. (G_L): a clean fine field far from it can be changed nearby at a gain that is a negative power of `log κ`. Constants free of `L`** | **OPEN as written proofs. THIS IS THE FIRST MISSING ESTIMATE.** Deterministic, on clean fields. In the abelian case (K_L) is linear and explicit; the group enters as a perturbation of the size `T_c w₀`. In the kernel beside it: chain energy (2904), lifts free of the depth (2828), the tower at the unit field (2486, 2499, 2503, 2516), a graded mesh (2911), the finest plaquettes below any fraction, without a rate (set 1224jt, state in section 13) |

For every FIXED number of block steps the statement follows from the base case and H, with constants that depend on the number of steps. What is asked is constants free of the number of steps, because clause (1) of H2 needs
annuli up to `R ~ δ/(16 a_m) → ∞`.

**What the row N would give, and what it would not.** At every level with a coupling above `κ*` a plaquette above a threshold that is a negative power of `log κ_j` has, at every outside, a chance smaller than every power of `1/κ_j`. `κ*` is a very large number: with sample constants the recursion closes from `log κ` of the order
`6·10³` on. Nothing in this section speaks of couplings below `κ*`: the way from `κ*` to the cold box is H1, and it has no proof of any kind here beyond the couplings of section 3.

**Tests that can refute it.**

1. Exchange: a pair of changes on the two sides of a clean layer whose mixed difference, at one block step of Wilson's law, does not fall with the width of the layer. It would refute section 11.7 of the recursion page. A finite computation: one step, SU(2), the covariance of the
   noise terms under the conditional law.
2. Q: two clean fields equal off a set, with `F(U) − F(U')` below the bound. A finite minimisation of the energy of a chain of one to three levels.
3. A chain of bounded energy whose coarse fields have rough places at arbitrarily many levels: refutes the use of E.
4. An outside of a ball of fixed radius that forces a rough plaquette at its centre at arbitrarily large `β`. For the finest level of SU(2) this is excluded (base case, section 10.1); for a group with loops that do not contract, such as SO(3), it
   exists (a line of `Z₂` monopoles), so the statement is one on simply connected covers.
5. N: at large `κ`, one group of steps above Wilson's law and a field with small plaquettes at which the second derivative of the potential differs from `κ` times that of the least chain energy by a fixed fraction of `κ`, while the finer field stays near its least chain. A finite computation.
6. (K_L), (G_L): a constant that grows like a power of `L`. In the abelian case the test was run: over three kinds of coarse fields the largest plaquette of the least field times `L²` is at most `.148` of the largest coarse plaquette at `L = 16`, with increments that halve from `L` to `2L`, and it is smaller near the coarse sites (`least_field_one_step.*` in `H/proofplan_1219/vf/desk_1226`). The test left is the same for SU(2), over a coarse field with fluxes of different colours.

## 6. The two gaps that are asked to be explicit

**The signed interpolation.**

* Second rung of SU(2), one coupling: the comparison `Δ = A₀(2) − A₁(2) ≤ .029` between the weight of the level zero and of the level one on the slice of side four is undecided. Inputs of the form
  `m_B + .2428 s_B ≤ .008125` and `m_H + .100755 s_H ≤ .005059` are not established. A later paper (`LEAN/aperanton/SignedLowTransferAndTheHighHarmonicCredit615C4AB5CB.md`) puts the part of the characters from four on in `(−.000695, .004679)`; its test for the lower ones, `J′ ≤ .00009500`, is open. The bound `A₀(2) ≤ .10925` (next item) does not give it: a bound on one end is no bound on the difference. Section 12 of `LEAN/aperanton/SignedStapleLawAtTheFirstWindingAndRaisedTailAudit8B1B1AA248.md` reduces `Δ < .029` on the whole window to ONE comparison at its upper end:
  `Tr T² − ½ (Tr T⁴)^(1/2)` does not fall as `β` grows (derived again here: `T³ ⪯ (Tr T⁴)^(1/2) T`, the derivative of the crossing faces is positive semidefinite, and three of the six planes contain the time axis), so `H² ≤ 1.0230 F` at `β = .48892`, `H` and `F` the partition functions of the time lengths two and four on the slice of side four, is enough, given its bound `.401` for the derivative of one face, which was not checked here. That comparison is not evaluated.
* The cold box at the second rung by another way: `hoth` of `su2_second_rung_of_other_choices_mirrors` (`SecondRungOfSU2AtTheBarThirtyOneTwoHundredths…`:246, root 2851) for `β ∈ [.48890, .48892]` and every cut `N`:
  `(.13534 + .0542)² = .0359254 < .042025`, and then `A(β, 2) ≤ .10925 < 31/200`. A second way to the same premise splits the raised norm by degree (`LEAN/aperanton/BinaryFarContactFromTheRaisedWilsonKernel615C4AB5CB.md`, section 4; checked here degree by degree):
  `.031776` with the first raise, and `.026192` with the second (`H/proofplan_1219/vf/desk_1226/hoth_by_degree_split.*`, exact integers on the inputs `5.0839`, `.05928`, `.115934`, `.135333`). So a Lean proof may use one bound `.168` for the three low norms, or a raised norm
  up to `9.13`. Two more ways are in sections 10 and 11 of `LEAN/aperanton/SignedStapleLawAtTheFirstWindingAndRaisedTailAudit8B1B1AA248.md`:
  `.041436` from the prefixes below 8 and below 10, and `.041717` from one prefix and the two raw moments of the raised kernel. Their comparisons of coefficients (`1 + 43`, `z⁸ + 23.36`, `z¹⁰` against 44; `z⁴ + 39.46` against 44, `z = 1.46`) and their arithmetic were checked here; both are weaker than `.026192`, the second needs the shortest table.
  Section 10.3 there gives `A₀(2) < .07465` on inputs of the same kind (arithmetic checked, inputs not). All these ways read the same raised partition function, a number in double precision. PAPER with PROGRAMS (`LEAN/aperanton/RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md`, commits `8e1c814bd0`, `7015b28d74`, `aa954afc99`). No Lean term. The kernel has no
  statement on `.32957 < β < .48890` and none on `β > .48892`.
* From level to level at every coupling: `∃ ℓ < 31/200`, frequently in `N`: `−ℓ ≤ weightedMove s β k N`, at every level `k`, for couplings without a bound (`level_cold_of_signedMoves`, root 2878). OPEN.
* In the tower: H6. The bare chance of the event is not the statement; the lower bound of the signed difference on the event is.

**The physical continuum gap.** It is conditional on H1 at every rung. With H1 alone the implications 3 and 4 give the rate for every limit that exists; that the limit exists, is O(4) invariant and not trivial is H2; that it carries the
stress tensor, the product expansion and the loop fields is H6 to H11.

## 7. Groups

| groups | what is there |
|---|---|
| SU(2) | roots 2908 and 2769: eleven hypotheses each |
| simply connected compact simple groups | roots 2374, 2631: H1, `CoverAnnulusOrdersLayer2AHyp` (root 2371), and the tower statement; the reduction of the tower statement to H6 to H11 on one tower is written for SU(2) |
| every compact connected simple group | root 1606: the cover, the transfer to the quotient and the five hypotheses for every group |
| cold couplings | SU(2): `[0, 32957/100000]`; every group with a representation of dimension `d`: `[0, 1/(24 d)]` (root 474) |

For SU(N), `N ≥ 5`, with Wilson's weight a first-order jump at one coupling is reported from numerical work; a box at the jump reads `log 2` and is not cold. A schedule may begin above it: `ColdSchedule` asks nothing below `β_0`.

## 8. Checks

| check | result | where |
|---|---|---|
| compile, forged claim, build, root file, probe of root 2908 | 0 errors, 0 warnings; the forged claim is refused; 10462 jobs; 33 answers on the three standard axioms | `H/build_set1224kb.*` |
| the same for the base case, roots 2926 and 2927 | the joined compile of both 06:08:52: 0 errors, 0 warnings; both forged claims refused with one type mismatch each (every `b` in the place of the bound of the factor; every link held); 9974 and 10315 jobs, 0 warnings; the root file of each commit elaborates; 36 and 16 answers on the three standard axioms or none; commits `6c58412c27`, `d8f102ca98` | `H/build_set1222qm.*`, `H/build_set1222qn.*` |
| the root file of HEAD `d8f102ca98`, all 2927 imports | elaborates with 0 errors, 06:33:18 | `H/proofplan_1219/vf/rootcheck.head.out` |
| axioms of the library up to root 2788 | 133403 theorems, no `sorryAx`, no `ofReduceBool` | memory note of 2026-12-26 on the axioms of the whole library |
| the chain by name | 17 theorems of the chain: standard axioms; a planted `sorry` is reported | `H/proofplan_1219/vf/chain_axioms_20261226.out` |
| compiled files behind root 2908 | 1416 sources = the compiled texts = HEAD; 1416 compiled files with their recorded bytes; 3260 of 3260 import edges | `bash H/proofplan_1219/vf/provenance_1227/run.sh 2908`, ten seconds, no Lean |
| roots entered without probe and forged claim | 542 in all, 227 of them run since. Under root 2908 stand 96, 75 of them run since; the other 21 are below root 2788, so their axioms are read and their forged claims are owed. Above root 2788 there are 19 (2793, 2794, 2798, 2804, 2805, 2822, 2833, 2834, 2835, 2854, 2855, 2856, 2860, 2861, 2866, 2879, 2881, 2883, 2892), only 2860 run since; none of them stands under roots 1606, 2882, 2894, 2901, 2908 | `H/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`, `H/ROOTS_WHOSE_PROBE_AND_FORGED_CLAIM_WERE_RUN_LATER.md` |
| the density identity of section 11.11 (Lemma D) | in two and three dimensions the sum of the box terms over all positions and mirrors equals `2^D` times the whole function: `312.801885870` and `1627.321937143` on both sides; for the Chern–Simons sum, which is odd under a mirror, the sum is 0 and the function is not, as it must be. `H/proofplan_1219/vf/desk_1226/four_mirrors.*` | no proof, a test of the formula |
| the order of the constants of section 11.11 | with sample exponents the recursion for the threshold closes from `log κ` between `5.8·10³` and `1.1·10⁴` on; with too short a group it never closes. `falling_threshold.*` in the same folder | the same |
| the sums of Theorem B (section 11.8) | 200000 choices of the lengths and masses, none above its share, both controls fail as they must. `theorem_b_sums.*` | the same |
| texts that wait for a compile after the change of the sign of the stress row (`f05d7b10ad`) | 176 texts, 48 of them name the row; their stored declarations were read again by the kernel | `DOCS/HANDOFF_2026-12-27_COLD_INTERVAL_AND_SECOND_RUNG_OF_SU2.md`, section 6 |

**Two findings of an outside audit, settled here.**

* *49 import edges with stale hashes, 17 consumers under root 2908.* The numbers come from comparing the recorded value with the hash of the `.olean` file alone. Lake 4.35.0 mixes five hashes for a file of the `module`
  system (`.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`; the toolchain's file Build/Module.lean of Lake, `computeExportInfo`), and 36 imported files are of that kind. With Lake's rule no edge under root 2908 differs, and in the whole build folder two do, both
  in files that are no roots. The program prints both counts.
* *The first omitted coefficient of the second-rung program is above the bound in its comment.* True of the comment in `high_degrees.cpp`, line 38 ("below 1e-30"), corrected in `aa954afc99`: on a time square the first coefficient left out is `6.935e-28`. In exact
  fractions the cut changes no sum of the program by more than `3.5e-19` relative; the program pays `1 + 1e-9` on every value it passes on. No bound changes (`H/proofplan_1219/vf/desk_1226/truncation_second_rung.*`).

## 9. Outside papers, read and checked

None of them discharges a hypothesis of section 3. They are not edited; the pin is the SHA-256 of the file that was read.

| paper | SHA-256 | read | what holds, what does not | bearing |
|---|---|---|---|---|
| `SKYDIVE_WILSON_OCCUPIED_CYCLES_AND_CONDITIONAL_ENTROPY_20261227_0B88CC.md` | `d5453508c3e6ec37` | whole | finite statements; says itself: no continuum and no gap result; its signed target (2) and the integrated ring quantile are open | the rows of exponent 5 of root 2769's tower, no premise of root 2908 |
| `SKYDIVE_WILSON_INTEGRATED_RING_OVERLAP_20261227_A70D15.md` | `35a445c29e9df080` | whole | (1), (5), (7) to (9), the abelian field with the value 16, (17), (18) ⇒ the partition part: checked by hand; constants of the size `10^13` not derived again; (15), (18), (19) open | the same rows |
| `SKYDIVE_WILSON_MAXIMIZING_EXTERIOR_20261227_C51D01.md` | `e9b855d937b9531` | sections 1 to 9 | (2) to (8), (10), (15), (16), (22) checked by hand; the constant lower quantile of the signed annular integral and the site estimate (26) are open | the same rows |
| `LEAN/aperanton/WilsonStarBoundsAndRelativeTransferComparison0B88CC92D3.md` | `f4610772943f0b97` | whole | section 4, line 137: `C_S ≤ 12 log 2/π² − 1/S − 1/(2S²)` is FALSE, at every even side from 4 to 4000 (at `S = 4`: `.627905` against `.561516`); withdrawn by its correction | next row |
| `LEAN/aperanton/WilsonStarShellCorrectionAndSurvivingSideTests720D9AEBCD.md` | `b5feed4f059c1d4b` | whole | `C_4 = 15/32 + 1/(2π) = .627905`; `C_S < 12 log 2/π² − 8/(π² S)` holds; the input (A) and the trial (B) derived again; for every even `S = 2L ≥ 4`: `A(β, L) < 31/200 ⇒ β < 64 S/25`, and `β < 7.79` at `S = 4` | a NECESSARY condition on H1: a box of half side `N` under the bar has `β < 5.12 N`. It gives no cold box and says nothing on the comparison with `.029` |
| `DOCS/WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md` | `51ebb9d38072733f` | sections 1 to 3 | the least couplings `.2400, .3920, .5387` of the first three rungs and the equivalent form of H1 with `n_j ≤ C 2^j`: checked by hand; the rest not checked | H1 |
| `DOCS/WILSON_TRANSFER_FROM_PERIODIC_TRACES_TO_PHYSICAL_ENERGY_2026-12-27_C51D01_6F42.md` | `cbf0781fd6c40cae` | sections 1 to 4 | from one cold box the bound `‖T^j Q‖ ≤ (2/25)^(j/N)` at every larger spatial side; one common cold side for `[0, .32957]`: not checked to the end | the constant of the gap, no premise |
| `DOCS/III-WILSON-CUBE-CONTACT-NOISE-AND-LOCAL-OS-ENERGY-54399941D0.md` | `3ec32c3890d7cfe0` | section 1 | says: the two-point function diverges on a product test that is not separated; such tests are outside the target's class | none claimed |
| `LEAN/aperanton/SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md` | `67799bd31efe2000` | sections 1 to 3 | four signed responses of the interpolation; says: `Δ ≤ .029` is undecided | section 6 |
| `SKYDIVE_WILSON_CONTACT_QUANTILES_AND_HIDDEN_LAYERS_20261227_23BEDC.md` | `d3fc3ba9a939c408` | section 1 | says: no bound for the two projected contact laws | the rows of exponent 5 |
| `DOCS/III-WILSON-LOCAL-CURVATURE-AND-PHYSICAL-TRANSFER-01A2B687.md` | `acc91180b4a2503a` | sections 1 to 11 | pair law of the cube field for `1 ≪ d = o(β^(3/28))`; clause (1) of H2 for radii `R ≤ β^(3/28)/log β` at every fixed order; a positive separated fourth cumulant there; from H1 and four further inequalities (50), (71), (72) and a loss budget the scalar theory. The leading constant `1/(16π⁴)` and the averaging were checked by hand, the error terms not | H2, on a window that is a power of `β`, where H2 asks radii up to `δ/(16 a_m)`, exponential in `β`. It says itself that this interval is open |
| `III_WilsonCube_ExteriorVariance_20261227_23797073A7F5.md`, `III_WilsonCube_TheMovingCollarAndTheCostOfOnePotential_20261227_23797073A7F5.md` | `c06db1856911ba47`, `c7bb2c2486e48efc` | statements | `β² Var ≤ C max(r^(−8), β^(−1), N^(−6))` for the exterior mean of a cube; a lower cost for a proposed potential; at a fixed physical distance the bound is `O(β^(−16/5))` and the wanted one is open | clause (1) of H2 at `k = 2` on short radii |
| `LEAN/aperanton/ContactEntropiesFromWilsonStripsInAnAnnulus4D.md`, `LEAN/aperanton/ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md`, `LEAN/aperanton/WilsonElectricMagneticSiteAndNarrowRectangles4D.md` | `27bec62bfe0e8f0c`, `f066fa0614457bbd`, `26f2e7027b101f37` | statements | a ring price `C R³ (1 + log β)²` that grows; no fixed price and no decay `R^(−5)` at a site follow (they say so) | the rows of exponent 5, no premise of root 2908 |
| `LEAN/aperanton/SignedStapleLawAtTheFirstWindingAndRaisedTailAudit8B1B1AA248.md`, `LEAN/aperanton/Binary14ConditionalWilsonStars615C4AB5CB.md`, `LEAN/aperanton/SignedLowTransferAndTheHighHarmonicCredit615C4AB5CB.md`, `LEAN/aperanton/BinaryFarContactFromTheRaisedWilsonKernel615C4AB5CB.md` | `bc8f8d7079a14d14`, `3cfc6bd08ab4bbd4`, `72f716b255a379ad`, `694828845a643c91` | statements; the last one whole | second rung at one coupling: conditional variances from degree fourteen, both orders of the covariances, the second way to `hoth` above; the sign of the low part is open | section 6 |
| `LEAN/aperanton/SignedStapleLawAtTheFirstWindingAndRaisedTailAudit8B1B1AA248.md`, sections 10 to 12, landed after the state in the row above (`e35c614934`, `8144bf2cba`, `f3037eba33`) | `1d2fb2e726d45de3` | sections 10 to 12 | (12), (13), (14), (15) checked by hand; the constant `.401` of (16), the smaller `D` and the numerical inputs not | section 6 |
| `SKYDIVE_MANUAL_*_20261227.txt` (six) | | whole | elementary lemmas; each says it is no estimate for Wilson's law | none |

A paper named HB734 was asked for: no file of that name and no mention of it is in III, in the download folders or in the hand-off archives that were searched.

**Landed on 2026-12-27 between 03:40 and 06:31 and NOT read here**, by commit. No statement of this page rests on one of them, and none of their titles claims a hypothesis of section 3.

* exterior mean of a cube, collars, histories: `beb73b709b`, `4688722059`, `228d179147`, `2b5ca53490`, `f882721bf9`, `512072d475`, `b86fccc438`, `207cf51a29`, `01dcb61276`, `fd7daf6399`, and root 2918 (`47df20a406`);
* contact rows, F112 and F123, heat baths and redraws: `34af929792`, `84e48a5013`, `2c1824f3e6`, `b5e59ea47f`, `facdf2d5f8`, `7b70c362a0`, `2692ee12c1`, `7d695d35cc`, `8e819e59e2`;
* signed intervals, slices, rank and angular responses: `fb1f1b4a35`, `ea9f0a7d60`, `94b6769507`, `f7b9298b2d`, `0a7f277644`, `2d18974b3a`, `6e0495e893`, `70fceda841`, `0cfb29cda0`, `e279dd8269`, `64283a5f70`, `29910ac42a`;
* schedule and stress (`DOCS/WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md` after its section 3): `4c282cbc0d`, `19b969a485`, `dc44854a94`.

## 10. Where the results of every line are kept

| line | hand-off | not yet a root |
|---|---|---|
| filling, rows of the tower, exchange through all levels | `H/handoff_1227/6d48.md` (final, `88e3b42958`); `DOCS/EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md` (`e92a78194b`) | roots 2907, 2908, 2911, 2912, 2913 are its sets 1224kc, kb, kd, ke, kf; clean and unentered: 1224jk, 1224il, 1224iw; 1224im, 1224iv do not compile yet |
| healing, one step for clusters | `H/handoff_1227/c917.md` (final, `4383711764`), `c917_signatures.md`, records `0daaf879fa` | none: roots 2909, 2910, 2914, 2917, 2919 to 2925, each with probe and forged claim |
| cold interval, second rung | `H/handoff_1227/5271.md`, `DOCS/HANDOFF_2026-12-27_COLD_INTERVAL_AND_SECOND_RUNG_OF_SU2.md`, `0d99349b3b`, `aa954afc99` | none |
| base case, class of a level | this page; plan `H/wall2_1221/PLAN.md` sections 24.71 to 24.86; `H/proofplan_1219/vf/` | roots 2926 and 2927 are its sets 1222qm, 1222qn; set 1224jt (background of a clean coarse field): state in section 13 |

**10.1 The base case, in the kernel.** Two modules, roots 2926 and 2927, each with its probe and its refused forged claim. `AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D`: if every field of an event can save the energy `ε` by a change inside a ball, the event has the chance `C e^(b − β ε/2)` at every outside, uniformly in the
torus and the coupling. `ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D`, closing theorem `su2_rough_chance_le`: for every `δ > 0` there are `R`, `C` such that on every torus with sides above `2R`, for every plaquette, every free set that
holds the ball of radius `R`, EVERY value of the other links and every `β ≥ 0`, Wilson's conditional chance of `2 − χ(U_p) ≥ δ` is at most `C e^(b − β δ/4)`, also for a weight that moves by at most `e^b` over the ball. Records: `H/build_set1222qm.*`,
`H/build_set1222qn.*`, the joined compile `H/proofplan_1219/vf/qm.try3.out`.

## 11. Next steps, in order

1. (K_L) AND (G_L), THE FIRST MISSING ESTIMATE: the least field of one block step of side `L` over a clean coarse field, and the saving of a clean field that is far from it, with constants free of `L` (recursion page, 11.12). Both are statements on smooth fields. Then a second reader for section 11.12.
2. Lean texts that need no new idea: lemmas 6 to 9 of section 11.12 (a kernel with frames drawn at random, the bound of a small ball, the comb frames, healing in one step), Lemma D of 11.11 (a finite identity from the exchange and the mirrors), Theorem 1 of the exchange page (finitely many cells, (A1) and (A2) as hypotheses, no gauge theory), the chance of the noise, `AverageLaws` for the average that repairs first.
3. H1. Below `κ*` nothing is known beyond `[0, .32957]` in the kernel and `[.48890, .48892]` by programs. With step 1 it becomes the question whether the weights of the class at one large coupling are cold on a box of a fixed side. For the second rung: Lemma 1 of its page as a statement on positive operators beside root 2838, and `hoth`.
4. Then the steps of H2 (3), (4) and H3 to H5 from roots 2900, 2909, which ask the class of the potential, its locality and the chance of a rough place; H6, whose first part is the upper bound of the two-point function (section 3); H7 to H11.
5. Owed: the forged claims of the roots entered on the fast path (section 8).

## 12. Run the checks again

* statements: `node H/proofplan_1219/vf/ledger_extract.cjs LEAN/aperanton/Aperanton <list of roots with line numbers> <out.md>`; the list is `git show HEAD:LEAN/aperanton/Aperanton.lean | tr -d '\r' | grep -n "^import Aperanton\."`
* compiled files: `bash H/proofplan_1219/vf/provenance_1227/run.sh <root>`
* star bounds: `node H/proofplan_1219/vf/desk_1226/shell_coefficient.cjs`, `winding_threshold.cjs`; `winding_trial.c` for the two inputs of (A)
* second rung: `sh run_checks.sh 1.4875 site_sums_z1.4875.txt 68740` in `H/proofplan_1219/sw/level0_1226/raise`; the second evaluation with `z = 1.46`: section 12 of its page

## 13. State of the runs at the end of this page

