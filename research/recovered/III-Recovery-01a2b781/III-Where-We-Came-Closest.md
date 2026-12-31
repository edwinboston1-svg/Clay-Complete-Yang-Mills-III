# Where III came closest

**For Edwin Boston · 27 December 2026 · A retrospective on [III at beb73b709b](https://github.com/edwinboston1-svg/III/commit/beb73b709b5385f133e6d0223728818fc8977e0a)**

My pick is the moment III started asking **which observation would force two explanations apart, and how cheaply could it be checked?** One experiment went all the way from a question chosen by the machine to a recorded mathematical answer. A second part of the system could price the available tests. A third could keep an honest account of which claims still depended on assumptions. I would bring those three parts together.

I tried the idea on III itself. It found a seven-letter correction to a headline theorem, a ten-letter answer to a problem the first eight tests all missed, and a way to turn the Wilson ledger's last surviving positivity conjecture into a counterexample. The new searches and proofs are work from this review. They are not discoveries I am attributing to the historical resident.

| Where I would put the effort | What earns the place | What was left |
|---|---|---|
| **Build on the resident's choice of experiments** | EIDĒSIS proposed a real comparison before the deciding code existed. PORISTES priced the cost of separating pairs. | Find out whether the choices improve the rate of verified discoveries at equal cost. |
| **Extract the graph results** | III shipped the raw twins, a generator and a negative result about simultaneous similarity. | Correct T-364. There is a theorem about how short tests work generically and how long tests must get in the worst case. |
| **Write up the Wilson sign** | OMOSEMON kept both a negative pair and 357 positive controls. | Separate the loops physically. The negative sign survives even when they have no common vertex. |
| **Keep the Lean work useful on its own** | A four-dimensional boundary extension theorem already stands independently of the main conclusion. | Extract its exact hypotheses, estimates and proof dependencies as a small reusable result. |

## 1. The first time the machine asked a good question

In the [May baseline](https://github.com/edwinboston1-svg/III/commit/99a6cbe2f43dc7cadd6bc50d95f436b2f71b41d3) the compiler was about to move its data model from C to `.iii`. By June the [build record](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-SOVEREIGN-BUILD-LIVE.md#L16-L26) showed III's own assembler and linker taking a SAT program to a running Windows executable, while listing the modules in other builds that still used outside assembly. The [build driver](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/sovtc/run_sovbuild.sh#L1-L26) also shows where host tools still enter the bootstrap. That distinction between what can be reproduced and what must be trusted was already precise.

The more consequential design decision appears in [the June 3 determinism note](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-BEYOND-DETERMINISM-CONTEMPLATION.md#L31-L46). Search could vary. A successful result had to remain checkable after the searcher changed. The [July PERIPATOS rules](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-PERIPATOS-THE-STANDING-INQUIRY.md#L47-L75) added a second demand. Before taking a proposal seriously, specify what observation would defeat it.

On August 19 the project put those ideas to work. [EIDĒSIS](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/scripts/eidesis.sh#L96-L108) looked for two theorems whose declared limitations pointed at one another, checked for a direct link or common neighbor, and ranked available pairs by summed interaction degree. The [journal](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-AUTOKYKLOS-THE-CLOSED-LOOP-PREREGISTRATION.md#L13-L24) records T-63 × T-72 as a proposal before the testing code existed. It asked whether one reading of a quantum state determined another on the same family.

Someone still had to implement the comparison. [DIOPSIS](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/diopsis.iii#L185-L235) composed the two existing readers. On eight graph states, three summaries distinguished the same 27 of 28 pairs. They all missed states 2 and 6. The full labelled entanglement data distinguished them. The machine had selected a question with a concrete counterexample. The [original report](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-DIOPSIS-THE-SEEING-THROUGH-PREREGISTRATION.md#L75-L91) also kept the failed expectation that two of the summaries would be ordered differently.

The [August 25 correction](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-AUTOKYKLOS-THE-CLOSED-LOOP-PREREGISTRATION.md#L63-L78) records why ingestion stalled and how the answer became [T-317](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-EVERY-THEOREM-AND-THE-MODEL-THAT-UNIFIES-THEM.md#L15108-L15134). What I wanted to see next was already specified in [the same preregistration](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-AUTOKYKLOS-THE-CLOSED-LOOP-PREREGISTRATION.md#L47-L58). Compare ranked questions to a lottery drawn from the identical eligible population. I found the first success, later proposals and a [November regression run](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/build/runs/eidesis_gate.2026-11-22_iw1.run#L1-L9). I did not find a matched discovery-yield result in the records reviewed. That experiment is my strongest candidate for unfinished work.

## 2. The archive says exactly where to look

I decoded `day.book.1` through `day.book.37` and `day.book` at the pinned [PARAMONE snapshot](https://github.com/edwinboston1-svg/III/tree/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/build/paramone). The [writer](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/paramone.iii#L780-L786) emits four 64-bit fields. I used little-endian order, [the record identifiers](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/sympnoia.iii#L98-L117) and [the outcome constants](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/hairesis.iii#L58-L64). The verification kit includes a per-volume manifest with the Git blob identifiers.

| What the bytes record | Count |
|---|---:|
| Total rows in 38 volumes | 155,644 |
| Sensor records | 16,085 |
| Sensor records with zero residue | 0 |
| PICK records | 16,067 |
| PICK records with outcome 3 and index 64, meaning escalation without selection | 16,067 |
| PICK records choosing a winner or drawing lots | 0 |

The [implementation](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/sympnoia.iii#L302-L320) explains this exactly. With zero residue the caller supplies three equal options. With positive residue it supplies a cheaper act with greater exposure and a costlier act with greater excitation. Under [the actual comparison rule](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/hairesis.iii#L109-L120) neither dominates. **The caller gives this chooser no opportunity to select a unique winner.** The [self-test](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/sympnoia.iii#L478-L500) exercises both intended branches. The archive reaches only the second. These are records of software behavior. They do not count independent decisions or human interventions.

That is only one path. [The same resident](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/paramone.iii#L1219-L1242) can also call `prm_turn`. The [November recovery](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-ARTIOSIS-THE-SETTING-IN-JOINT-PREREGISTRATION.md#L234-L236) preserved 4,016 records and added a repair at row 4,017 of the last volume. There is a small, telling sequence immediately afterward. Rows 4,019, 4,024 and 4,030 are `BUY` entries for 644, 58,247 and 23 newly distinguished pairs on the canon and wiring ports. I found no `MINT` entries across these books under [the recorded tag definitions](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/paramone.iii#L1555-L1591). These counts cannot establish how often later code ran elsewhere.

The [purchase path](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/paramone.iii#L1998-L2056) tries a greedy solution, tries the exact optimum where affordable, and can request a new measurement for an unresolved pair. [PORISTES](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/poristes.iii#L680-L714) implements that last act by finding the first coordinate where two stored rows differ. That works when coordinates have a shared meaning. On graphs, a difference between vertex labels might reflect nothing more than a renaming. **Make it search for the cheapest invariant distinction.** I tested that change below.

There is also a separate use for the chooser's refusal. I reproduced [SYSTATIKON's transition table](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-SYSTATIKON-THE-UNION-OF-THE-FREE-ENERGY-PRINCIPLE-WITH-THE-CHAIN.md#L47-L116) over all 13,824 nonempty ordered three-action agendas. The fourth criterion reduces decisions made without escalation from 8,154 to 4,788. Since the entire rank grid is swept, permuting the rank names leaves those totals unchanged. The number alone says little about a deployed resident.

The more useful finding is that **234 of the 9,036 four-criterion escalations have agreement on every pair of criteria and no agreement overall**. For instance, the best actions for three criteria might be AB, AC and BC, with a fourth tied on ABC. On a finite agenda, intersect the per-criterion best sets. A singleton selects, a larger intersection ties, and an empty intersection requires a tradeoff under the stated rule. This is equivalent to the Pareto calculation because every action lies below a maximal one. When the intersection is empty, one excluding criterion per action already certifies the conflict. The resident can tell a human exactly which requirements collide.

## 3. A test the original resident could have chosen

[Corollaries 8 and 15](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-THE-BOSTON-CONJECTURE.md#L965-L989) turn a tie into a search for a measurement. The [self-repair discussion](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-THE-BOSTON-CONJECTURE.md#L1017-L1041) already warns that running out of visible failures is an unsafe stopping condition. This is the part of the Boston framework I would carry forward. The broader empirical claims deserve separate tests. For example, [DIAKOMIDE](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-DIAKOMIDE-THE-CONVEYANCE-PREREGISTRATION.md#L138-L163) reports an association reversing sign between code reuse and theorem citations. Only 388 of 633 theorem entries entered the latter analysis, and the citation sign was explicitly left unpredicted.

For the new experiment, a test was the trace $T_{p,q}=\operatorname{tr}(A^pDA^qD)$. It survives any vertex renaming. I used III's [seven-vertex construction](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/choane.iii#L5-L28), generating sphere triangulations by legal flips, classifying marked triangular faces up to symmetry and taking one pair of opposite casts for each mark without a reflection. The checker recovers the faces from the graph, compares unrooted canonical codes and checks the exported 13-vertex and embedded 14-vertex lists. These are **designated cast pairs**. They do not exhaust every possible kind of cospectral pair.

I used an explicit proxy for price, the total number of letters $p+q+2$ summed over purchased tests. This is an exploratory reconstruction of the resident's set-cover idea in Python. It does not measure runtime or claim a preregistered holdout. The initial eight tests were $(4,1),(5,1),(6,1),(7,1),(4,2),(5,2),(6,2),(5,3)$. I also examined $(6,4),(7,3),(8,2),(8,4),(8,6),(8,8)$.

| Cast vertices | Pairs generated | Separated by $T_{4,1}$ | Missed by all initial eight |
|---:|---:|---:|---:|
| 13 | 1 | 1 | 0 |
| 14 | 8 | 6 | 0 |
| 15 | 55 | 43 | 0 |
| 16 | 389 | 286 | 0 |
| 17 | 2,723 | 1,921 | 0 |
| 18 | 19,438 | 13,688 | 1 |

On the 3,176 pairs through 17 vertices, exhaustively pricing all subsets of the 14 tests gave three cheapest solutions. Each used one 12-letter word. At 18 vertices those three solutions missed 2, 4 and 3 pairs respectively. On all 22,614 pairs the cheapest solution **in that menu** became $T_{8,4}$ at price 14.

Then I took the one pair missed by all eight initial tests and removed the menu. The program searched ordered words by length, identifying cyclic rotations. It found

$$
 \operatorname{tr}(A^4 D A^2 D A D)=89{,}011{,}859\quad\text{versus}\quad89{,}011{,}858.
$$

**The repair was to check degree a third time.** The shortest answer for this pair has ten letters. Making the original pair of walk segments longer was unnecessary. On a mirror-symmetric control the span closes with no separating word.

The small search has a complete fallback. Start from $(I,I)$ and append $A$ or $D$ to each graph's word matrix on the right. Keep a rational basis of the resulting matrix pairs in breadth-first order. If a candidate is dependent, every continuation of it is a linear combination of the same continuations of earlier words. Skipping its descendants cannot hide a shortest trace difference. At most $2v^2$ independent pairs can enter. If the span closes and the trace difference vanishes on the basis, no such word distinguishes the pair. This only decides the stated family of tests. It is not a graph-isomorphism oracle.

The appendix gives the original 13-vertex correction, its local formula and two complementary theorems. A short witness works on almost every sphere against a suitable mate. Yet the necessary walk length on certain pairs grows without bound. That last theorem is why I would invest in discovering tests instead of enlarging a fixed menu.

## 4. The Wilson result I would take off the shelf

[OMOSEMON](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-OMOSEMON-THE-SAME-SIGN-PREREGISTRATION.md#L67-L73) found two simple decagons with covariance $-\beta/8+O(\beta^2)$ for the SU(2) Wilson law on a free box. Eight links were shared. A natural response was to ask whether deleting all common links restored positivity. The [final ledger](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-OMOSEMON-THE-SAME-SIGN-PREREGISTRATION.md#L195-L203) reports 357 out of 357 edge-disjoint pairs positive on that box at each of $\beta=1,2.2,3$. It leaves the general restriction conjectural.

The geometry matters more than a larger sample. Put the two loops one time step apart and extend their two long arms. At length 14 they have no shared vertex. Filling the loops separately takes at least 9 and 8 plaquettes. Filling them together needs just 15, in exactly two ways. Each joined surface transports one loop onto the other's slice and restores the old sign. The exact coefficient for ordinary traces is

$$
 \operatorname{Cov}_\beta(W(X),W(Y))
 =-\frac{\beta^{15}}{2^{30}}+O(\beta^{16}).
$$

The accompanying research note gives the coordinates, the all-length construction, the proof of minimality, the Haar calculation and a finite-neighborhood argument under Wilson Gibbs conditionals. The program separately counts minimal fillings and contracts the matrix indices. This is a paper result of the review. It is distinct from the [Lean theorem for an edge-sharing quaternion-group model](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/LEAN/aperanton/Aperanton/NonAbelian4DRefuter.lean#L867-L883). Related literature already discusses negative non-Abelian correlations, so priority would require a separate comparison.

This is worth pursuing precisely because [the main proof did not need it](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-THE-CROSSING-CAMPAIGN-OF-THE-YANG-MILLS-GAP.md#L1481). The conjecture could have a definite answer even if the larger construction remained open. The result concerns small positive $\beta$ at fixed lattice spacing. It gives no estimate for the continuum mass gap.

## 5. Where the old vision is still alive in Lean

On October 17 a [resident comparison](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/build/paramone/embed.2026-10-17b.txt) revisited a canon that had grown from 558 to 658 entries. Every one of 2,066 old interaction pairs and 114 old blind pairs survived. Four statement texts changed. **T-364 was one of the four.** The record does not say the edit introduced the error above. It does show why a surviving connection cannot certify the claim on either end.

In November the [Claim Map design](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/app/RELATIONS.md#L7-L24) explicitly credited the earlier work on dependencies, ranking questions, fixing denominators and designing falsifiers. On November 26, repairing a misread `let` in a binder [raised the hard-leaf count from 68 to 94](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/app/RELATIONS.md#L264-L279) while all 38,108 tracked statement hashes stayed put. On November 27 [224 of 332 attempted generated goals elaborated on the first pass](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/app/RELATIONS.md#L317-L342) after a word-level screen had passed all 336. Those were checks of statement formation using a deliberate placeholder. They were never 224 proofs. The mistakes were investigated and the reader revised. The [current source](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/app/lib/relations.mjs#L15-L24) states its limitations, and the [December bench](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/app/BENCH.md#L186-L210) adds hypothesis-specific evidence and prior refutations.

One concrete opportunity is to track what each proof still **assumes** across revisions. Compare the actual elaborated propositions, parameters, argument substitutions and proof dependencies. For every route that appears to need one fewer hypothesis, either supply a Lean derivation from the surviving hypotheses or mark the change for review. Keep the exact reasons for changed and uncheckable judgments. The older [embedding check](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/scripts/lib/eidesis_embed.awk#L15-L60) deliberately reduces relationships to undirected pairs. The Lean version needs direction and context. A proof of a narrowed claim cannot silently retire a broader one.

### An independent theorem worth preserving

The [four-dimensional cube extension](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/LEAN/aperanton/Aperanton/AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.lean#L1789-L1796) imports Mathlib directly. For a unit-quaternion field with rim plaquette defect at most $\eta/L^2$, $0\le\eta\le\eta_0$, in four active directions it gives an extension agreeing on every rim link with every interior defect at most $C(\eta_0)\eta/L^2$. The [stronger quantifier order](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/LEAN/aperanton/Aperanton/AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.lean#L1911-L1932) supplies one extension that works for all admissible sizes with a monotone bound. The two-dimensional version requires extra boundary control.

There are $6L^2(L+1)^2$ unoriented plaquettes in a four-cube. For $L\ge1$ the bound immediately gives a sum of squared defects at most $24C(\eta_0)^2\eta^2$, independent of side length. That simple consequence explains why the scaling is interesting. The [build receipt](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/build/aperanton/exothen2/unify/hand_20261210b/build_set1224kc.verdict.txt) reports a successful module build and 95 axiom queries. The full root was not rebuilt in that run. A nearby [flat repair](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/LEAN/aperanton/Aperanton/RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D.lean#L1345-L1368) suggests a separate question about constructing a continuous, gauge-equivariant choice with the exact rim constraint and the same scale. An existence proof alone does not provide those properties.

The [December SU(2) end theorem](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1326-L1395) still takes substantial premises. These include a cold schedule, pair estimates, joint excess variance, reflection at curvature channels, rotations, Ward identities, charge and expansion assumptions. I cannot infer how close the Clay problem is to completion from that implication. I would present the cube theorem on its own merits.

## 6. The experiment I would run next

Give III a fixed budget and ask it to choose which unresolved distinction to test next. Freeze an eligible set of questions before generating answers. Each must specify the objects, permitted information, cost, a separating witness or proof of equivalence, and a result that would count against the proposal. Keep an untouched set of later instances to check transfer. The graphs in this report have already been examined and cannot serve as fresh validation.

Compare three strategies on the same information and equal compute and human review budgets.

1. The original EIDĒSIS ranking by interaction degree.
2. The resident's coverage-per-cost approach with the option to construct a new invariant when the menu fails.
3. Random choice from the same eligible questions, repeated with recorded seeds.

Score independently verified, previously unresolved answers per unit cost. Count proved equivalences and counterexamples. Give no credit for renamings, graph edges alone, circular prerequisites or proposals that never ran. Report human effort separately, along with unrun cases, false closures and transferable results. When two candidates trade off cost and coverage, show which requirements conflict. If the second strategy cannot beat the other two on fresh instances, retire its claim to better question selection. The independent checker will still be useful.

**My verdict.** Keep the old demand that every question have a way to lose. Give the resident real alternatives. Give the Lean layer the last word on formal claims. The best evidence for this direction is already in the tree, including the occasions when III had to revise itself.

---

**Scope.** I reviewed selected history and primary artifacts on GitHub from the May baseline to the pinned December 27 snapshot. I inspected the source, decoded the books and ran independent Python checks. I did not read every file or branch, run the Windows resident, rebuild the Lean library, or change the repository. Experimental claims are scoped to the populations shown. No publication priority, prize assessment or external peer review is implied.

## Mathematical appendix · How long must a graph test look?

This appendix develops the consequence of a disagreement between [T-123](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-EVERY-THEOREM-AND-THE-MODEL-THAT-UNIFIES-THEM.md#L4932-L4942), [T-343](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-EVERY-THEOREM-AND-THE-MODEL-THAT-UNIFIES-THEM.md#L15680-L15696) and [T-364](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-EVERY-THEOREM-AND-THE-MODEL-THAT-UNIFIES-THEM.md#L16737-L16743). The same conflict occurs in [P3, P4 and P10](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-THE-BREAKTHROUGHS.md#L29-L43). The results below are paper arguments and exact computations using III's construction. They are not Lean proofs or priority claims.

### A. What survives the correction

Let $A$ denote adjacency and $D$ the diagonal degree matrix. Take the [two exported face lists](https://github.com/edwinboston1-svg/III/tree/beb73b709b5385f133e6d0223728818fc8977e0a/EXPORT/dioskouroi). For their 13 vertices I computed $\det(xI+A+tD)$ on the entire $14\times14$ integer grid $0\le x,t\le13$. Fraction-free elimination gives 196 equal pairs. The polynomial has degree at most 13 in each variable, so interpolation and homogeneity give equal $\det(aI+bA+cD)$ everywhere. A cofactor of $D-A$ gives 8,482,752 spanning trees in each.

Every nonempty ordered trace word in $A,D$ of length at most six agrees. Of the 128 length-seven words, precisely the seven rotations of each of the following two words differ.

| Trace | 35538 | 35630 | Difference |
|---|---:|---:|---:|
| $\operatorname{tr}(A^4 D A D)$ | 287,672 | 287,670 | +2 |
| $\operatorname{tr}(A^3 D A^2 D)$ | 300,312 | 300,314 | −2 |

This is an exact finite proof by enumeration in `graphs.py`. Both groups of seven contribute to the same coefficient of $\operatorname{tr}((A+tD)^7)$, so their differences cancel. A simultaneous similarity of $A$ and $D$ would preserve every ordered trace, contradicting either row. The shortest claim here counts **letters in a single trace word**, not matrix polynomial degree for a test that also takes its entire spectrum.

The relevant switch involves three vertices of total degree four and three of degree three. The six degrees are unequal. The adjacency switching argument may stand. The asserted commutation with $D$ cannot. A repaired statement can say that all linear pencils have the same spectrum and that the ordered trace test above separates the pair. General examples of graphs with equal generalized characteristic polynomial but no simultaneous similarity are already known. See [Godsil and Sun](https://doi.org/10.37236/13199) and [Degree-Similar Graphs and Cospectral Graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i2p62). The question worth extracting from III concerns sphere triangulations, explicit witnesses and how far a walk needs to go.

### B. A local formula for the difference

Use [the casting routine](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/STDLIB/iii/aether/choane.iii#L472-L531). For a core graph $C$ with marked triangle, cycle its corners in a fixed direction. For each cyclic edge $i\to j$, put a new vertex $s$ next to both endpoints and a satellite $t$ next to $s$ and either $j$ in the plus version or $i$ in the minus version. A new hub joins all nine other vertices of this patch, including the three terminals. The marked triangle's edges remain. Write $d_i$ for the old degrees and $m_{ij}$ for the number of common neighbors in the core. Write $\Delta f=f_+-f_-$.

**For every such core** the two pencils agree and

$$
 \Delta\operatorname{tr}(A^4DAD)
 = 2\sum_{i\to j}(d_i-d_j)m_{ij}.
$$

For the exported pair, orient the triangle $3\to4\to5\to3$. Degrees are $(5,4,3)$ and common-neighbor counts are $(3,2,2)$, giving $2(3+2-4)=2$.

**Proof.** Write the adjacency matrix in blocks $A=\left(\begin{smallmatrix}C&B\\B^\top&H\end{smallmatrix}\right)$, where $H$ is on the seven interior vertices. Write $D=\operatorname{diag}(X,Y)$. Only the three terminal rows of $B$ are nonzero. Both orientations give the same core block and add four to each terminal degree. In the Schur complement of the cap block $aI+bH+cY$, the correction is proportional to $B(aI+bH+cY)^{-1}B^\top$. On the three terminals it is symmetric and invariant under cyclic permutation. All its diagonal entries coincide and all off-diagonal entries coincide, so reflecting the cap leaves it unchanged. The cap determinants agree too. Working over rational functions proves the polynomial identity, including the singular specializations.

For the trace, introduce the formal series

$$
 R=(I-uH)^{-1}, \qquad P=(I-uC-u^2BRB^\top)^{-1}.
$$

The matrix $P$ is common to both casts. Block inversion and cyclicity of the trace give

$$
\begin{aligned}
\operatorname{tr}((I-uA)^{-1}DAD)
={}&\operatorname{tr}(PXCX)+\operatorname{tr}(RYHY)\\
 &+u^2\operatorname{tr}(PBRYHYRB^\top)
 +2u\operatorname{tr}(PXBYRB^\top).
\end{aligned}
$$

The first three terms agree, again by symmetry and cyclic invariance at the terminals. For the last term, $K(u)=\Delta(BYRB^\top)$ is a skew circulant supported there, since reflection transposes a three-by-three circulant. Its constant term vanishes. Its linear coefficient $K$ has $K_{ij}=1$ along the cycle, since the small-to-satellite contribution has weight $4$ in one orientation and $3$ in the other. The hub contributions cancel. For any such skew circulant $L$,

$$
 \operatorname{tr}(XL)=\operatorname{tr}(CXL)=\operatorname{tr}(BB^\top XL)=0
$$

by the zero diagonal and zero row sums of $L$ and the constant off-diagonal entries of the respective symmetric terminal blocks. Now $P=I+uC+u^2(C^2+BB^\top)+O(u^3)$. The $u^4$ coefficient of the difference is $2\operatorname{tr}(C^2XK)$, which expands to the stated formula. If the three terminal degrees coincide, symmetry of $P$ against skew $K(u)$ in fact makes **every** $\operatorname{tr}(A^kDAD)$ agree. That is a reason to change the test family.

### C. A short test works generically

Here is a strengthening along the lines of [T-556](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-EVERY-THEOREM-AND-THE-MODEL-THAT-UNIFIES-THEM.md#L22574-L22588). Among unlabelled simplicial sphere triangulations on $v$ vertices, the fraction admitting a mate with the same entire pencil and a difference of exactly two in absolute value in $\operatorname{tr}(A^4DAD)$ tends to one.

Remove the open face $012$ from twin 35538. The resulting triangular patch has ten interior vertices. Its marked triangle $345$ is disjoint from the attaching vertices $012$. Gluing a larger triangulation along $012$ leaves the degrees and common-neighbor data of $345$ in the core unchanged. Toggling the cap therefore still gives the difference two. This certifies nonisomorphism directly.

Here is the counting argument, including the multiplicity issue. Root a sphere by ordering a triangular face. Fixing the root fixes all faces by propagation across adjacent edges. Let $R_v$ count rooted objects and $B_v$ count those avoiding the patch in either orientation. For $v>23$, insert copies into $j$ distinct nonroot faces of an avoiding object, using any fixed deterministic choice of gluing from the rooted labelling. The only ten-interior-vertex copies in the result are the inserted ones. Indeed, a triangle using an inserted interior vertex lies within that disk. A proper subdisk has fewer than ten interior vertices, and its other side is too large. For an old triangle either side gains ten interior vertices per insertion on it. A side ending with ten therefore either was unchanged and would have been a pre-existing copy, or began empty and was a selected face. Removing all copies recovers the rooted object and the selected faces. Thus

$$
 B_v \binom{2v-5}{j}\le R_{v+10j}.
$$

[Tutte's rooted count](https://igm.univ-mlv.fr/~fusy/Talks/PlanarMaps2.pdf#page=87) is $R_v=2(4v-11)!/((v-2)!(3v-7)!)$. Its successive ratio is less than $\lambda=256/27$ by direct cancellation. Set $j=\lfloor (v-3)\lambda^{-10}\rfloor$. For $j>0$ use $\binom{N}{j}\ge(N/j)^j$ to obtain $B_v/R_v\le2^{-j}$. An unrooted sphere has between one and $12v-24$ different rootings. Thus the unrooted avoidance fraction is at most $(12v-24)2^{-j}$, which tends to zero. The finite bound is weak. It gives no numerical prediction for the small censuses.

### D. No fixed walk length works in the worst case

For every $L\ge1$ there is a pencil-tied pair on $13+6L$ vertices where the first possible distinguishing trace word uses exactly $2L+4$ occurrences of $A$, allowing arbitrarily many $D$ factors. This measure of cost differs from the total-letter count in section A.

Use the six-vertex core of 35538 on vertices 0 through 5, opened along $345$. Its exposed triangle is $T_L$. Stack $L$ triangular-prism strips to a new triangle $T_0$, joining corresponding corners vertically and placing a degree-four center joined to all four corners in each square wall. Cap $T_0$ in the two orientations above. The far corners have degrees $6,7,8$ in the order $5,4,3$, intermediate corners degree eight, near corners degree nine. The only other nine is the hub. The six and seven are unique. Section B gives pencil equality.

A trace word counts closed walks weighted by degrees at the prescribed stops. A walk avoiding the cap interior sees the same graph. For a walk entering the cap and visiting at most one distinct far corner, reflect the cap and the strips about the axis fixing that corner, using any one fixed axis if it never reaches the far triangle. Keep any far-core excursions through the fixed corner unchanged. This is a weight-preserving bijection. A walk entering the cap and visiting two distinct far corners spends at least $2L+1$ steps outside the cap excursions. Reaching the far triangle and coming back takes $2L$, and equality allows only straight vertical edges with no change of column. One may assign each wall center its half-integer height to see this.

Below $2L+4$ steps there is therefore room for only one two-step cap excursion. An excursion through the hub or a small vertex is identical in both casts. A satellite excursion must return to its starting terminal, and each terminal has exactly one satellite of degree three. All these contributions match, including arbitrary degree weights.

Let $P_j$ project onto degree $j$, a polynomial in $D$ by interpolation over the finite degree set. Choose the ordering on $T_0$ corresponding to $6\to7\to8$. The trace

$$
 \operatorname{tr}(P_6 A^L P_9 A P_4 A P_3 A P_9 A^L P_7 A)
$$

is one in the plus cast and zero in the minus cast. The two straight runs of length $L$ are forced by the degree-nine stops and the unique endpoints. Between their near terminals a $4,3$ bridge exists in exactly one orientation. A wall center has no degree-three neighbor. Expanding the projectors therefore exhibits at least one separating word with precisely $2L+4$ adjacency letters. The verifier constructs depths one through eight and checks the projector traces.

**The distinction matters.** A fixed short measurement is almost always sufficient to exhibit a difference from a specially chosen mate. A test intended to handle every cast pair must be able to extend its reach. These quantifiers explain why the next larger census can surprise a very successful finite test.
