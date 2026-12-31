# Status of the dependency chain, from a finite lattice to the mass gap

2026-12-26, 23:56 EST, at commit 36e04ad928 (root file: 2897 lines). It states the chain at that instant. Sections 5, 7, 9 and 10 amended 2026-12-27, 01:57 EST, at commit 9497aaf8a3 (root file: 2905 lines); the premises H1 to H8 are the same.
FOLLOWED BY [MASTER_LEDGER_OF_THE_PROOF_2026-12-27.md](MASTER_LEDGER_OF_THE_PROOF_2026-12-27.md), which reads the newest end theorem of SU(2), root 2908, with eleven hypotheses on one tower. H1 to H8 below are those of root 2769. Three rows were corrected on 2026-12-27, 03:45 EST: the cold couplings (section 3), statement H and statement Q (section 7). Section 7 was brought up to date on 2026-12-27, 06:35 EST.

## 1. Verdict

The library holds no proof of the mass gap. It holds a chain of kernel-checked theorems that end in the target statement FROM premises, and three groups of premises are not proved for Wilson's measure at weak coupling.
335 library theorems conclude the target or one of its three forms. None of them is free of hypotheses. A clean compile of one of them checks the step from the premises to the conclusion and says nothing about the premises.

Marks below: KERNEL (a theorem of the library with no open hypothesis), KERNEL FROM (a theorem whose named hypotheses are open), HAND (written proof, not in Lean), ARGUED, OPEN.

## 2. The target and the last end theorem

TARGET: `ClayYangMillsStatement4D` (root 391, `ClayCompleteJaffeWittenTarget4D.lean`, 1573): for every compact, connected, simple group there is a scale and an inhabitant of `ClayCompleteYangMills4D` (1532), which extends `GroundedYangMills4D` (`ClayMillenniumSpec4D.lean`, 1582) by the clauses on local fields, asymptotic freedom, the stress tensor, the operator product and the tube.
END THEOREM FOR SU(2): root 2769, `su2_complete_of_cold_schedule_on_scalar_loop_rows_and_tensor_rows`. Its open premises:

| | premise, by its Lean name | on which measure | state |
|---|---|---|---|
| H1 | `ColdSchedule` (root 1501): along the two-loop schedule every box `M_m` has `swapDefect4D ≤ 1/80` | Wilson, couplings going to infinity | OPEN |
| H2 | `CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp` (root 2565) | Wilson on the schedule | OPEN |
| H3 | `PairRungStepsFrequently` (root 2574) for three pairs of the tower | the tower | OPEN |
| H4 | `JointExcessVarianceHyp` (root 2314) on the wired tower | the tower | OPEN, and as typed it has NO WITNESS at two heads (ARGUED, section 6) |
| H5 | `RotationConjunctAtRanksHyp` (root 2769) | the tower | OPEN |
| H6 | `WardConjunctOfTheTowerAtScheduleHyp` (root 2571) | the tower | OPEN |
| H7 | `ChargeRelationAtSignsHyp` (root 2769) | the tower | OPEN |
| H8 | `ExpansionConjunctsOfTheTowerAtScheduleLimitHyp` (root 2571) | the tower | OPEN |

For general groups: root 2374, `complete_of_cold_schedule_and_annulus_orders`, from `ColdSchedule`, `CoverAnnulusOrdersLayer2AHyp` (root 2371) and a tower statement, with `[SimplyConnectedSpace G]`.

## 3. The chain, link by link

| link | statement | state |
|---|---|---|
| 1 | Finite torus: positive transfer operator, the swap defect as a ratio of traces | KERNEL (`LatticeGaugeModel4D`, root 89, and its successors) |
| 2 | ONE COLD BOX GIVES DECAY. One box with defect at most 1/80 (31/200 is enough: roots 2850, 2878) gives, for EVERY finite combination of the smeared cube fields at once, the factor `(17/20)^(j/N₀)` | KERNEL FROM one cold box (`cube_rung_contraction`, root 372; several channels: root 668) |
| 3 | Decay at a common physical rate along a schedule | KERNEL FROM H1: the rate per box is link 2, and `N₀ · a ≤ ℓ` is an identity of the two-loop schedule |
| 4 | `MeshContraction` gives the gap of the limiting generator (`offDiag_hasMassGap_of_meshContraction`, root 293) | KERNEL FROM `MeshContraction` and the limit |
| 5 | The limits of the Schwinger functions, their bounds, the rotations, all further clauses | KERNEL FROM H2 to H8 |

WHICH COUPLINGS ARE KNOWN TO BE COLD (KERNEL): SU(2), every `β` in `[0, 32957/100000]` (root 2882); every group on `[0, 1/(24 d)]` (root 474). AT ONE COUPLING in `[0.48890, 0.48892]`: FROM two named premises (root 2877), or from the one premise `hoth` (root 2851), which is proved on paper with programs and has no Lean term. The library has no statement on `0.32957 < β < 0.48890`. THE SCHEDULE NEEDS COUPLINGS WITHOUT BOUND. The proved interval lies at strong coupling and holds no member of a schedule.
"Cold at every coupling" is not to be expected for SU(N), `N ≥ 5`, with Wilson's weight: at a first-order jump, which the numerical literature reports there, every large box reads `log 2`. H1 asks one schedule only.

NO CIRCLE. Links 1 to 4 read no property of the limit. H1 is a statement on finite tori. H2 to H8 are statements on finite tori along the schedule. The recursion of section 7 reads the finer level only.
Two circles were found and taken out on 2026-12-26: a bound asked at the level it was to prove (audit page of the one-step theorem, section 3 (a)), and a healing theorem read as if it had no coarse field (root 2860 has one, near the unit, and it acts as a mass).

## 4. The three questions on the bridge

1. ALL FINITE COMBINATIONS WITH CROSS TERMS: given by the lattice estimate from one cold box. Not an assumption.
2. A COMMON RATE AT A PHYSICAL TIME: per box a theorem; UNIFORM along the schedule it is H1, an assumption.
3. THE LIMITING GENERATOR: its construction, density, semigroup and vacuum are theorems given the limit; the limit is H2 to H8, an assumption.
The scalar improvement to the rate `log(25/2)/ℓ` is right (HAND, for the scalar and the mixed family) and replaces no premise; it is not entered. The single-time Gram criterion is sufficient and not necessary, as said; the library uses the form for all times.

## 5. What was settled today

* THE FLOOR IS GONE, WITH A THEOREM. No cost, whatever its coefficient, makes a rough block pay a fixed price at every level: root 2893, and the same at every outside: root 2905. My plan section 24.84, points 3, 4 and 6, is withdrawn.
* ROOT 2860 is conditional healing: given a coarse field near the unit, at every outside, for Wilson's weight. For the weight of a higher level its hypothesis `CleanedWeightLe` is open. Its threshold is about `κ = 10^72`. It is used by no other file as a proved premise.
* THE ENERGY OF A CHAIN OF STEPS pays for its coarsest field with a constant free of the number of levels, for averages over all sixteen offsets and for any fields: KERNEL, root 2904 (the constant is about `6·10²⁴` for SU(2)).
* THE NORMALISER OF A STEP WITH A COST: far data reach it only through clean walls, and it is harmless in the class of a level and in its chart modulus, for a cost that is exactly zero below its threshold: KERNEL, roots 2902 and 2903.
* A ROUGH PLACE NEED NOT BE CARRIED FROM LEVEL TO LEVEL: a block step that steers round it, and the recursion that closes with it (section 7).
* H4 HAS A DEFECT AT TWO HEADS (section 6). The repair is in work as set 1224kb (multiscale line, 2026-12-27 00:30 EST): one tower without the heads, every exponent may be 4; for a tuple with a curvature row the statement that the row and its reflected partner have the same limits is asked directly; the curvature rows get free further mixing entries `X`.
  `X` also serves H5: a finite scalar part in a corner row breaks the rotation conjunct as well. Size of what `X` has to remove, argued at one loop: `β^(7/11)` for a corner row of the fourth kind, so `X` has to be right to a relative accuracy better than `β^(−7/11)`. The stress part left over falls like `β^(−4/11)`.
* Entered by this line this evening: 2879, 2881, 2883 (the third order and the form of the next level, FROM the rarity of rough fine fields) and 2892 (the error of the form comes back halved). On the fast path: probe and forged claim are owed.

## 6. Gaps and counterexamples

| statement | verdict | where |
|---|---|---|
| H4 at the heads `emCovDerivHead 1 1 2`, `1 2 3` with the exponent 5 | no witness: the one-loop part has dimension four; and the tilt passes the action. ARGUED, one step short of a theorem | `DOCS/THE_CENTRAL_FIELD_OF_THE_TWO_ELECTRIC_MAGNETIC_HEADS_2026-12-26.md` |
| a floor for each rough cell at each level | false | root 2893 |
| "one step does not raise the energy" and "rough places become fewer" for rough SU(2) fields | false: two links at a site, and a corner of eight links | audit page, 6a |
| the chance of a rough place is small at every outside, for groups that are not simply connected | false: a line of `Z₂` monopoles forced through the ball | `DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_…`, section 8 |
| cleaning by one movable link | impossible at an admissible outside: six deficits add to 12 | audit page, section 5 |
| `(1+β) J(R) R ≤ C T` for the SU(2) Wilson measure | false | root 2779 |
| contraction of the boundary laws from one layer to the next in total variation | not available: tends to one | `604324` |
| the first form of the tower statement (root 937) | no witness (ARGUED), retyped since | roots 2561, 2650 |

## 7. The next decisive bottleneck

Two clauses of H2, the orders of the annulus means (root 2371) and the four-point number (root 2718), wait for one fact: HOW RARE IS A ROUGH FIELD AT A LEVEL, GIVEN ANY FIELD OUTSIDE A BALL, with constants free of the level. H3 and the other clauses of H2 are not reduced to it. The page `DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md` reduces it, by written proofs, to four statements:
(H) the healing step leaves no rough place behind a cluster, with constants free of the number of steps. Its first form was false (a counterexample with coherent noises, 2026-12-27); the corrected form is IN THE KERNEL since 2026-12-27: root 2920 (`healed`), with roots 2910, 2914, 2917, 2919 and 2921 to 2925; the chance of its noise is proved by hand.
(E) a strong field of SU(2) can be cut off at a cost `C min(D, D^(4/5))`, `D` the energy of a shell. IN THE KERNEL for SU(2) since 2026-12-27: roots 2907 (one box) and 2911, its mirror image (the field kept in a box, the unit field off it) root 2913, the resampling of a rough hole root 2912. With the growth lemma it gives the finest level: under Wilson's law of SU(2), for every volume and every field outside a fixed ball, a plaquette has `|U_p − 1| ≥ r` with a chance of at most `C(r) exp(−β r²/4)`: IN THE KERNEL since 2026-12-27, roots 2926 and 2927 (`su2_rough_chance_le`).
(Q) the weight of a level, read at two clean fields that agree off a region, is its action up to constants: BY HAND from the class with exchange (section 11.3 of the page).
(C) the class of the levels passes from one level to the next once rough places are rare. Two parts. THE EXCHANGE (a change at one place feels a change elsewhere by at most `κ^C e^(−c d)`): BY HAND for a fixed number of block steps (sections 11.6, 11.7 of the page), and with constants free of the number of steps from the class of the finer level at clean fields, by two proofs: sections 11.8, 11.9 with the running of the coupling, and `DOCS/EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md` without it. THE CLASS AT CLEAN FIELDS (N): by hand on one road, with a threshold that falls like a power of `1/log κ` (sections 11.11, 11.12), CONDITIONAL on two classical statements without a written proof, (K_L) and (G_L); in the kernel are roots 2879, 2880, 2881, 2883, 2892, 2903.
So the bottleneck of this clause is now classical: (K_L) and (G_L) of section 11.12, the least fine field of ONE block step of side `L = (log κ)^C` over a clean coarse field, and the saving of a clean field far from it, with constants free of `L`. The rough places over any coarse field are paid by hand (section 11.12, lemmas 6 to 9).
H1 is separate: cold boxes at couplings without bound. No page here reduces it further than one cold box for each rung and a bound of the step between rungs.

## 8. Checks that can be run again

| check | command, from the root of III | result |
|---|---|---|
| the count of section 1 | `node vf/desk_1226/concl.cjs <LIB> vf/desk_1226/roots_now.txt "GroundedYangMills4D\|ClayCompleteYangMills4D\|ClayCompleteFaithfulYangMills4D\|ClayYangMillsStatement4D" out.json` | 335 at 23:54; the same names as at 22:00, where the binders of each were read |
| axioms of 17 theorems of the chain | `vf/ChainAxioms_20261226.lean` | the three standard axioms; a planted `sorry` is reported |
| axioms of the library to root 2788 | census of 12-26, 133403 theorems | the three standard axioms |
| the two roads of the one-loop table | `vf/desk_1226/oneloop.c`, `sd112.c`, `sd123.c` | equal within 0.002 |
| least-action fields with rough and with coherent boundaries | `vf/desk_1226/relax_ball.c` | size at the centre bounded by 15.2 in the scale-free unit, half side 3 to 8 |
| the two certificates of the repeated-link notes | the `js` blocks of `TwoSided…DegreeEight4D.md` and `WindingObstructions…4D.md`, run in `LEAN/aperanton` | exit 0, both |

(`vf` = `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/vf`.) No Lean build was run for this page.

## 9. The relayed reports, one line each

CHECKED means: the derivation was redone by hand. None of them is a premise of the chain unless it says so.

| report | verdict |
|---|---|
| `CONTINUUM_SCALING_BRIDGE`, its supplement and correction | right; section 4 answers it |
| scalar rate `log(25/2)/ℓ` (`SKYDIVE_PROOF_BRIDGE_AUDIT`) | right, also for the mixed family; closes no premise |
| `UNIFORM_CONDITIONAL_CLEANING` and the six plaquettes | right; the abstract step is root 2761; it does not give the pointwise weight bound of a level |
| `5E7040`, `4892D5` (fixed layer) | right; `4892D5` pays the retention of the cutoffs in root 2880, not its four-point clause |
| `604324` | right; closes the road by layer-to-layer contraction |
| `05D1FF` | right; the signed criterion is the correct one, the estimate itself is open there |
| predictable bad boundary | right as an abstract reduction; the sizes it needs fail for Wilson by a power of `R` |
| Half-Bit, F112 and F123 at the boundary | the geometry, the contact term and the boundary size `c/β` agree with an independent computation (0.187, 0.175); the constants of the paper were not seen |
| Half-Bit, typical pairs and stopped score | the elementary parts are right; the formula for `K_s` as pasted gives infinity and needs the root of its tree equation; from the loss `m e^(−2v+2W)` the maximal inequality gives `m e^(−v+2W)`; the paper is not on this disk |
| Fixed-field scalar error (Half-Bit, its correction flag, and the withdrawal of 2026-12-27) | TWO FRESH INDEPENDENT BLOCKS read a unit quaternion `q` and then `conj q`, once each, one sign for each coordinate, all signs independent given `q`: `E[(Re(T_q T_conj q) − 1)²] = 64 − Σ_a q_a⁴`, 63 on an axis, 63.75 at `(1+i+j+k)/2`, 63.5 in the mean over Haar `q`. PROVED (four independent terms, means `q_a²`, second moments 16) and equal in exact integers in 6 cases. FOR A CHAIN of fixed factors `q_j` read `m_j` times in that way: `[B + tr Π_j (R(q_j) − diag R(q_j)/m_j)]/4 − h²`, `B = Π (1 + 15/m_j)`, `R` the rotation of the factor; equal in exact integers in 8 more cases with two and three factors. WITHDRAWN: `[B − 1 + (b − 1)(4h² − 1)]/4`, `b = Π (1 − 1/m_j)`, and 63 for every fixed field. They ask the covariance `(4I − qqᵀ)/m` of a reading, which holds when ONE coordinate is drawn at random for each reading; independent coordinate signs have `diag(4 − q_a²)/m`. The formula with `τ` asks a free Haar gauge at every inner site: not fixed links, and not a law changed by an earlier likelihood or a completion event. UNTOUCHED: the bound `(4/15)(B − 1)`; it asks only independent unbiased readings with covariance at most `4/m` and trace `15/m` (sum over the sets of factors that carry noise), true in both readings. CONSEQUENCES HERE: none for the chain. No theorem of the library and no premise H1 to H8 reads any of these formulas; the notes on file that use the scalar error (`59B7CE`, `B62FC9`, the posterior-energy note) use the bound or the `τ` formula under its hypothesis. It is a statement on readings of a held field and says nothing on Wilson's law |
| Half-Bit, exact revelation of `Θ(n R⁴)` axial links | links on a forest carry no gauge-invariant information, so for gauge-invariant heads their revelation costs nothing whatever the number of readings; the content begins with closed loops, as the report says; the paper is not on this disk |
| repeated links, degrees to eight (`8bc3679a02`) | the covariance inequality is right, certificate exit 0; degrees from twelve on open there |
| repeated links, winding (`4347c43039`) | sections 2 to 5 CHECKED: a cold box of half side `L` forces `β < 6L`; the relative cutoff (6) is right; certificate exit 0. It turns coldness at one `β` into a test on one finite operator and evaluates no such test |
| `C76E8D` (sha256 814b583b…2070459f1, equal to the relay) | sections 5, 7 to 9.3 and 11 CHECKED: `960/π⁴` is right; the late-prefix budget is not the budget of the empty or an early history; the fixed-offset limit is not used at `t = R`; it gives no gap. It supports section 6 |
| GWOSC exploratory rule | a null result on data; it has no statement in common with this chain and nothing of it is used |

## 10. Who holds what

This line: the recursion at every outside, the growth lemma and the finest level of SU(2) (from statement E), the coherent flux with holes given a coarse field, the class of the levels at first to third order. Four-point line: the healing kernel, its laws, statement H, the count of rough places, clusters. Multiscale line: statement E (one box, mesh, mean), the repair of the two heads (1224kb), the background of a clean coarse field, the clean walls. Rung line: the cold interval of SU(2). The reports in section 9 stand for the texts that were read; no continuation of the four relayed lines (Half-Bit, the Wilson audit, repeated links, GWOSC) has reached this page, and none of them counts as finished.
