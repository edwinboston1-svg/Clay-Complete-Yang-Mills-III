# When the straight Wilson reference changes under one repair

III/master, 27 December 2026. Integrated Ring. Paper proof. Read with [the all-offset estimate](AllOffsetsOfTheRepairedWilsonRowAndOrdinaryCostsOfTiltedRecords4D.md) at 130071c35e. All source line numbers below are relative to Aperanton/ at 7713c15e41. A counterexample concerns a change of reference in a forward conditional estimate. It does not refute the Wilson annulus claim.

## 1. Exact rate ledger

For a set of distinct positive coarse links \(T\), let \(v'\) be the straight two steps in the repaired finer field, \(v\) the straight two steps before repair, \(u\) the repaired 384-path mean and \(C_e=2(|u_e|-u_e\cdot q_e)\) the noise at the fresh draw. Use \(\mathcal E_F\) for the ordered sum of squared face chords, including both orientations and zero diagonal. This is four times the unordered half-trace deficit. Use the same hypotheses as the all-offset estimate §§1–2. In particular use doubled sides with the fine periods greater than 51, cubesOf 24 74, a supported mark and the clean inequality of HealingNumbers with nonnegative energy allowance. Let \(F\) contain the actual swept bases. The pre-repair and post-repair descriptions here specify which action appears on the right.

* On the repaired action the coefficient is \(c_0=(126/71)(53/100)=6678/7100\). The reference is \(v'\). The paths have weights \(1/384\). For each axis there are \(48,144,144,48\) terms of fill length \(0,2,4,6\), respectively. The step weights are proportional to \(200,65,36\) restricted to the transverse list. Each pair splits \(2:1\) at even versus odd longitudinal bases. No multiplicity is discarded.
* At ranks \(0,1,2\) the exact orientation loads before splitting are \(53/150,137/390,301/864\). For one unordered plane and base, the two orientations have total splitting factor at most three. In the independent enumeration over 96 plane–parity pairs the maximum integer numerator is 19049472 with denominator \(2\cdot384\cdot23400\). Dividing again by two for the ordered action gives exactly \(53/100\).
* Each changed cell at \(z\) costs at most \((1+h)e_z+(1+2^{33})/(2^{66}127^4)\sum_{d_\infty(z,y)\le26}e_y\), \(h=2^{-33}\). Indeed the changed incident link needs a rough face base within 25 of its own base and therefore within 26 of \(z\). Use the additive chord allowance \(42501r'\) in each of sixteen ordered slots and absorb \(16(42501r')^2\) by that roughness, using the clean inequality. At most \(53^4\) terms hit any \(y\). On the original action on the union buffer use
\[
  1+h+(h+h^2)(53/127)^4\ \le\ M=(1+h)^2 .
\]
There is no free-standing repair constant left. The unabsorbed term is \(2\sum_{e\in T} C_e\). No additive price for low norm is needed. The uniform deterministic conclusion is
\[
 \sum_T |q_e-v'_e|^2 \le 2\sum_T C_e+c_0 M\,\mathcal E_{F^{+26}}(U).
\]
* The strict comparison follows by integer cross multiplication.
\[
 M-1=\frac{17179869185}{73786976294838206464}
 <\frac{17}{22260000000}=\frac{940563381/10^9}{c_0}-1,\qquad
 c_0M=\frac{246374713905828354592011}{261943765846675632947200}.
\]
The exact slack below \(940563381/10^9\) is \(10218219245556439569/20464356706771533824000000000\). Both decimal round-ups coincide. Dropping the multiplier would still be an incorrect derivation.

The equal-edge quartic check has a distinct scope. With \(S=\sum|\Delta_i|^2\), Cauchy on the \(m-1\) adjacent sums of squares gives a penalty at least \(S^2/(4(m-1))\) for \(m\ge2\), since each end counts once and every internal index twice. For \(m=0\) both sides with denominator \(4(M_{\max}-1)\) are zero. A singleton step in general has no penalty. Averaging with nonnegative normalized weights gives at least \((E S)^2/(4(M_{\max}-1))\) in the absence of nonzero singletons. On the actual paths \(D=1-|u|^2\le A=E|p-v'|^2\le6 E S\) and there are no singletons. At \(|u|<3/7\) this gives a saving of at least \((40/49)/(4\cdot6\cdot5)=1/147\) times \(E S\) against the **equal-edge** bound \(E[m S]\). It cannot be added to the separate unequal-weight penalty in the proof of \(c_0\).

## 2. A temporal column in the actual rule

Use a periodic fine box of side 128 and its coarse side 64. The construction also works on any doubled sides greater than 51. All coordinates in the following local description are signed lifts. Put \(U_{(0,0)}=-1\) on the single temporal link at the origin and every other positive link equal to one. The six incident faces have word \(-1\), the others have word \(1\). Hence \(\mathcal E_{\rm all}=48\). Take \(0<r'\le r<2\), including the small parameters in the positive healing regime. The threshold conditions of RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D.lean (R) 584–588 force both flags on precisely those six faces. The normalized Bernoulli product of KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D.lean 535–538 has mass one on this mark. Both sets of marked bases are
\[
       \{0,-\hat1,-\hat2,-\hat3\}.
\]
By R 216–260 each is isolated and has this same set of friends. In particular the image defining centres is a singleton, regardless of the common choice (extensionality of the predicates). R 549–570 therefore performs exactly one repair about \(c\) in this set with lower corner \(c-25{\bf1}\) and side 50. Its time range is \([-25,25]\).

Write \(G(z)\) for cubeTurn in RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D.lean 289–292, 372–378, 574–577, 831–852. In the interior below the top the transport runs on the bottom slice and then up the temporal line of the site. The bottom is trivial. On absolute times \(1,\ldots,24\) the result is \(-1\) exactly at spatial location zero, and one elsewhere. On the top interior the path instead rises at the spatial corner and crosses the top, giving one. These claims hold for every allowed \(c\). Every link with both ends in the cube becomes \(G(z)^{-1}G(z+\hat\mu)\).

For each even time \(2,4,\ldots,24\) and spatial axis \(\mu=1,2,3\) take the two positive coarse links with doubled bases \((t,0)\) and \((t,-2\hat\mu)\), respectively. These 72 distinct links use no original temporal edge in their straight paths. All 384 paths per link in CovariantStapledBlockGauge4D.lean 320–348 and TheEnergyOfAChainOfBlockAveragesPaysForItsCoarsestFieldWithANumberFreeOfTheLevels4D.lean 1021–1034 are contained in the repair cube. Their spatial coordinates are between \(-2\) and 3, their times between 2 and 25. Even a path reaching the top has a telescoping gauge product. Exactly one endpoint lies on the rotated column. Thus at every one of the 72 rows
\[
               v=1,\qquad v'=u=-1,\qquad |v-v'|^2=4 .
\]
Their discrepancy is \(288=6\mathcal E_{\rm all}\). The corresponding rows fit in the all-link selection and in a fixed sufficiently wide cone after translating the center. This instance is for the row comparison without a small incoming energy premise. It makes no assertion about rows selected only when the repaired region is never read or about a prescribed small-energy event excluding the example.

An independent check evaluated the six-face energy from the four candidate bases including the reverse orientations and then all \(4\cdot72\cdot384=110592\) words. For each center use relative coordinates modulo 128, test both ends by InsideLink and apply the preceding cubeTurn. Multiply the selected steps of each permutation at the doubled base, multiply the two longitudinal steps, then invert the selected steps from the translated end. The word check gave \(-1\) throughout. The analytic argument above does not require a particular output of the noncomputable center choice.

## 3. The normalized comparison actually fails

The full fresh coarse field, given this finer field and mark at sharpness \(a\ge0\), has probability density
\[
 \prod_e \frac{\exp(2a u_e\cdot q_e)}{\mathcal Z(2a|u_e|)}
\]
against product probability Haar. Unselected rows integrate to one. Here \(C_e=|q_e+1|^2\), so the original-reference error on \(T\) is \(288-\sum_T C_e\). A bound by \(2\sum_T C_e+c\mathcal E_{F^{+26}}(U)\) with **any** \(c\le1\) and any such buffer forces \(\sum_T C_e\ge80\). By the normalized half-sharpness bound in the all-offset paper §3 its probability is at most
\[
                  (2\sqrt2)^{72}\exp(-40a).
\]
In particular the error cannot be covered by the old forward exponential test with \(v\) in place of \(v'\). This also follows by testing \(\sum C_e<40\), of probability at least \(1-(2\sqrt2)^{72}e^{-20a}\), on which the excess over \(c\mathcal E\) exceeds 200.

For fixed thresholds these deterministic failures hold on open sets of positive Wilson mass. For example take every fine link within chord \(\delta\) of the indicated value, \(4\delta<\min(r'/2,2-r)\). Marks are identical. A cubeTurn contains at most 200 original factors, thus \(v'\) and each repaired word on \(T\) differ from \(-1\) by at most \(400\delta\) by telescoping at the endpoints. The same bound holds for \(u+1\). The original straight product is within \(2\delta\) of one. Hence the per-link change in \(|q-v|^2+C_e\) from 4 is at most \(8\delta+1600\delta\) uniformly in \(q\). With \(P=6\cdot128^4\) unordered faces, the total ordered action is at most \(48+32P\delta\) by telescoping. Taking \(72\cdot1608\delta+32P\delta<3\) gives the same probability bound with \(80\) replaced by \(79\). The ordinary fine Wilson mass is at least \(\exp(-4|\beta|P)\operatorname{Haar}(B_\delta)^{4\cdot128^4}\), with \(B_\delta\) the unit-sphere chord cap, and any additional bounded positive exponential tilt loses at most its oscillation in log mass. This bound is strictly positive at finite parameters and may be tiny. There is no uniform typical-history counterclaim.

## 4. What can be transferred

For fixed pairs of paths with common weights the telescoping test in the question follows by Jensen followed by pathwise Cauchy, with multiplicity \(K_e=\sum_j w_j L_j m_{j,e}\) including inversions. Here \(v\) and \(v'\) each have just one two-step path. For distinct positive coarse links these paths have disjoint fine edges by parity and injectivity of doubling from the coarse torus. Thus \(K_e\le2\). There is no sufficiently small changed-edge energy bound of that kind. The raw discrepancy by itself forces \(d\ge6\) for a comparison to the same original energy. In Young's bound the action coefficient optimizes to \((\sqrt c+\sqrt d)^2\) but **the noise term is multiplied by \(1+\varepsilon\) as well**. The original threshold on \(d\) is far below 6.

Even allowing a common gauge of one coarse field, consider instead the four sides of the coarse \(01\) square based at zero. Its straight original loop is \(-1\) and its repaired loop is \(1\), since it lies inside the repair cube. Conjugation does not change these two elements. Telescoping and Cauchy force the sum of squared errors of these four sides to be at least 1. Thus even the gauge-optimized uniform mismatch bill on this larger selection requires \(d\ge1/48\). This last test alone does not refute a direct comparison with coefficient near one in a quotient.

For a valid positive replacement let \(J\) count the selected rows with a straight path meeting the inside links of a repair cube. Use (4) of the all-offset paper on the **other** rows. The result uses the original reference, the same \(2\sum_T C_e\), the same \(c_0M\) on the original buffered region and an additive \(4J\). For distinct links \(J\le4\cdot26^4\) times the number of repair centers meeting those paths. In each direction the doubled base must fall in an interval of 51 consecutive integers in each coordinate, including the possible one-step backward displacement in the longitudinal direction. Each interval has at most 26 even residues. Count a union if cubes overlap. On a finite list of revisits use multiplicities. The count can be kept **inside** the signed compensator before mark averaging, conditional Jensen or stopping as in §3 of the all-offset paper. Freezing different charges at arbitrary future records is not justified. An unconditional estimate at physical scale still needs the actual marked-center price or a proof that the required observable uses only the repaired reference. This argument does not bound the regular signed contact component of F112 or F123.
