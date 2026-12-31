# Many changes of the straight reference in a signed Wilson annulus

27 December 2026, III/master. Paper proof. Source cut a8c324fa0f in LEAN/aperanton/. See [the column calculation](WhenTheStraightWilsonReferenceChangesUnderOneRepair4D.md), [the all-offset estimates](AllOffsetsOfTheRepairedWilsonRowAndOrdinaryCostsOfTiltedRecords4D.md) and [the contact experiment](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md). Root numbers refer to the lines of Aperanton.lean on this cut.

A uniform pointwise failure might have been harmless if the offending rows collectively had an exponentially small probability. In fact many of them occur on a typical input. The conclusion below rules out two **positive** charges, the total squared change of reference and the number of changed rows, at absolute order \(n\) on the specified supports. It also rules out a uniform change of reference in the repaired link comparison on finer-field-selected subsets. These tests concern the corner experiment of 384 paths. The normalized signed prediction on the original field has a different observable.

## 1. A probability bound at every exterior, independent of the core tilt

Use full trace \(\chi\), log weight \(\beta\sum_p\chi(U_p)\), probability Haar and positive links. The half-trace quaternion chord satisfies \(|1-U_p|^2=2-\chi(U_p)\). Fix
\[
 d=1/4,\qquad 0<r'\le r\le1/8,\qquad \delta=\min(r'/4,10^{-7}).
\]
The mark probabilities satisfy Thresholds of RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D.lean (R) 584–588 and take values in \([0,1]\). Both thresholds are fixed before taking the physical limit. Require the additional numerical hypotheses of the buffered upper bound only when using that upper bound.

Use root 2927, ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean 419–431, at deficit \(\delta^2\). Call its constants \(L,C\). Use blocks of sup radius \(B=L+100\) in **fine link bases**, centered at even sites \(z\), with every period even and greater than \(2B+4\). All links of the block are free. The full product density may be multiplied by any continuous positive function independent of these links. The same conditional assertion holds under exterior restrictions wherever their conditional law is defined, by conditioning on the full exterior first.

Let \(G_z\) require chord less than \(\delta\) on every unordered face based within 80 of \(z\). The InnerOf and BallLink of AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D.lean 506–507, 552, 567–568 are contained in the required block. Use the ordinary conditional Wilson measure, coefficient zero on the auxiliary coarse observation and \(b=0\) in 2927. Its integral bound at every held complement implies
\[
 \Pr(G_z\mid\text{outside})\ge
 1-6\cdot161^4 C e^{-\beta\delta^2/4}\ge1/2
\]
for \(\beta\ge0\) with the last cost at most \(1/2\). The onset can be very large.

Fix a unit quaternion \(g\) with \(|1-g|=d\). Left multiply just the positive temporal link based at \(z\) by \(g\). This bijection \(T_z\) preserves product Haar at the same exterior. The six incident face words change by exactly chord \(d\) since each uses that link once, possibly inverted. Their new deficits are at most \((d+\delta)^2\) on \(G_z\). Every other face and each extra density factor is unchanged. Comparing the two unnormalized integrals in the **same** conditional partition function shows
\[
 \Pr(A_z\mid\text{outside})\ge
 p=\tfrac12\exp[-6\beta(d+\delta)^2],\qquad A_z=T_zG_z.               \tag{1}
\]
This uses the changed action and the fixed Haar Jacobian. There is no relative weight assumption on the competing cores. The event is measurable from links of the block.

## 2. The deterministic effect on every supported repair

Work in coordinates relative to \(z\). On \(A_z\) the six affected chords are at least \(d-\delta>r\). Everywhere else with face base within 80, the chord is below \(r'/2\). Thus the four marked bases within 80 are exactly \(0,-\hat1,-\hat2,-\hat3\), with both kinds present. Each of these sites has all its radius-74 neighbors of interest inside this region. Each is isolated and all four have identical friends by R 216–260. There is one chosen center \(c\) in that set. No other center can affect any link of its cube, by R centres_far and repairAt_inside, 330ff. R 564–570 specifies the corner \(c-25\mathbf1\) and side 50. Marks outside the region are unrestricted.

Use the 72 straight spatial rows at even times \(2,\ldots,24\), with doubled spatial bases \(0,-2\hat\mu\) in each spatial direction \(\mu\). All their paths lie inside this cube as in the column calculation. In particular on every such row \(u_e=v'_e\) has unit norm, with \(u_e\) the repaired 384-path mean and \(v'_e\) the repaired straight reference. Write \(v_e\) for the original straight reference of the **changed fine field** \(T_z U\), \(U\in G_z\).

Here the background \(U\) need not be close to identity in any given gauge. For both endpoints of a selected row, cubeTurn before the change follows the bottom paths and the final temporal column, by RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D.lean 289–292, 372–378, 574–577, 839–852. Append the two spatial steps to the start transport. Commute each of these steps left to its place in the ordered path \(1,2,3,0\). At most \(2\cdot200\) adjacent transpositions are needed. Every swap costs at most \(\delta\) by the plaquette identity, since all intermediate paths are monotone inside the cube. External factors are isometries. The resulting word is the end transport. Thus the original straight step differs from the **old** pure-gauge comparison by at most \(400\delta\). The change \(T_z\) alters exactly one of the two column transports by chord \(d\), and does not alter either original spatial link. Hence
\[
   |v'_e-v_e|\ge d-400\delta\ge0.99d.
\]
This argument works for all choices of \(c\), without the assertion that a repair would have been selected before the change.

The swept bases and their radius-26 buffer lie inside distance 52 of \(z\). For the actual union of these bases \(F_z\),
\[
  \mathcal E_{F_z^{+26}}(T_zU)
  \le12(d+\delta)^2+16\cdot105^4\delta^2 <13d^2.                     \tag{2}
\]
All six incident faces are allowed whether or not the buffer contains them. Every selected row has changed. The sum of squared straight-reference changes is at least \(72(0.99d)^2>70d^2\).

## 3. Packing and the physical cutoff

Fix \(n\ge1\), labels and a strictly positive physical separation. Use the late regime of the contact paper §1, with side \(M>8R+8\), \(4\mid M\), torus sup distances between distinct origins greater than \(4R+4\) and
\[
 \beta=\frac{11}{6\pi^2}\log R+\frac{51}{121}\frac{11}{6\pi^2}\log\log R+O(1).
\]
Use the same fixed \(c_{112},c_{123}>0\) and any signs. In each box place blocks in the translated positive-coordinate window \([3R/5,7R/10]^4\). On each axis start at the first even residue at least \(B+2\) inside the window, then use stride \(2B+4\) leaving a margin \(B+2\) at the other end. Once \(R\ge1000(B+2)\) this gives at least \(\lfloor R/(20(2B+4))\rfloor^4\) blocks per origin. The window interpretation uses the absolute even fine sublattice, well defined across periodic joins. All blocks are disjoint and miss all source stencils (their positive-link bases have distance at most \(\lfloor R/2\rfloor+2\) from the corresponding origin). They also miss the crossing terms of the held ball of radius \(\lfloor4R/5\rfloor\).

Thus (1) holds with the same constants for

* the original periodic Wilson probability \(P\), and \(Q_t=e^{tS}P/P(e^{tS})\) with \(S\) the **whole** source of WilsonAngularCurrentsAtOnePinnedTrial4D.lean 54–79, at every \(t\in[0,1]\). Its coefficient on the centered sum per core is \(\pm32R/c_b\), with \(b\) either F112 or F123.
* the fixed exterior interpolation of SixStapleRows §1, \(d\nu_t\propto e^{(1-t)S+tD_y}\,d\nu_{y_*}\) at each fixed pair of exteriors. Here \(D_y=B_y-B_{y_*}\) changes only the crossing log weights. This includes the choice of a maximizing exterior for each head and sign. For several disjoint held balls use their product given the joint exterior.

Write \(m\) for the number of blocks and \(K=\sum_z1_{A_z}\). Order the fixed centers in any deterministic list and reveal only the indicators \(1_{A_z}\). Each \(A_z\) reads links based within 81, including the preimage test on the changed link. These sets lie in disjoint blocks. In particular all preceding indicators are measurable off the whole next free block. Conditioning (1) down to this filtration gives probability at least \(p\) at each step. Equivalently the conditional multiplier for \(\exp(-1_{A_z})\) is at most \(1-p+p/e\). Therefore
\[
  \Pr(K<mp/2)\le e^{mp/2}(1-p+p/e)^m\le e^{-mp/8}.                \tag{3}
\]
Here \(1/2-1/e>1/8\). This does not require independent Wilson blocks. It holds at arbitrary outside pins leaving every block free. Since \(6(d+\delta)^2\,11/(6\pi^2)<1/10\), eventually \(p\ge R^{-1/10}/2\). For fixed thresholds \(mp\) is bounded below by a fixed positive multiple of \(nR^{39/10}\). The same proof on a single slab of blocks of fixed normal coordinate gives order \(nR^{29/10}\) for (3), without the record transfer below. Neither family is asserted to be the exact single layer of contact rows of equation (5).

For deterministic nonnegative weights with total \(W>0\), \(S_w=\sum w_z1_{A_z}\), the direct expectation argument indeed gives
\[
 \Pr(S_w\ge\theta W)\ge(p-\theta)/(1-\theta),\qquad 0\le\theta<p .
\]
Use the bound \(W\) above threshold and \(\theta W\) below it. At \(\theta=p/2\) this is \(p/(2-p)\), with no multiplicity gain. Here the filtration gives the sharper failure bound \(\Pr(S_w<pW/2)\le e^{-pW/(8w_{\max})}\). Use \(1-e^{-v}\ge(1-e^{-1})v\) on \(0\le v=w_z/w_{\max}\le1\) in the conditional multipliers. With predictable weights bounded by a fixed \(w_*>0\), iteration instead gives the same bound on the intersection with \(W\ge W_0\), with exponent \(-pW_0/(8w_*)\). Predictability here refers to the patch-indicator filtration or data fixed off all patches. It excludes a choice seeing the current pulse.

## 4. One ordinary event even for forecasts

The map \(T_z\) of (1) preserves all pins used **in (1)**. It need not preserve an observed row inside a block. No such change of variables is made in the posterior after disclosure. Instead start from the probability of \(F\) under the full normalized prior in (3).

For the periodic experiment at any increasing raw record of links outside the union of the radius-\((\lfloor R/2\rfloor+2)\) cores, the density ratio of observed \(P\) to observed \(Q_t\) is bounded by \(e^H\), with
\[
 H=8\beta J,\qquad J\le 6n[(2l+3)^4-(2l-1)^4],\quad l=\lfloor R/2\rfloor+2.
\]
Indeed exchange the hidden cores in two independent copies as in the all-offset paper (6), retaining both integrated divisors. Crossing faces must have base in the indicated two-shell band. The event of any crossing of a record process is observed on the same exterior, also for adaptive choices determined solely by previously read values. Use a common filtration for the laws. In particular selection must not use hidden links. The graph of any deterministic raw prefix, its values and any stop determined from those values are all unchanged by the core exchange. The pulse blocks are not exchanged. In the held experiment compare instead to the ordinary filling at the specified \(y\). The extra interpolation of boundary weights costs at most \(8\beta J_b\) by oscillation, with the same shell count at \(b=\lfloor4R/5\rfloor\). Take \(H=8\beta(J+J_b)\) there. The core exchange uses the same ordinary conditional action at \(y\) first. These record comparisons do not require that any block remain unobserved.

Let \(F=\{K<mp/2\}\). For one tilt, Doob on the posterior of \(F\) and (3) give
\[
 P\left\{\sup_i Q_t(F\mid\mathcal F_i)>e^{-mp/16}\right\}
 \le e^{H-mp/16}.
\]
Use the corresponding notation in the held case. For the grid in \(t\), a bound on the oscillation of the full interpolating exponent derivative is
\[
  L_* = 32(\lfloor R/2\rfloor+1)^4\sum_j (32R/c_{b_j}) + 8\beta J_b ,
\]
omitting the last summand for periodic tilts. Use its maximum over labels, and grid intervals \(k=\max(1,\lceil L_*\rceil)\). At the same record any posterior event probability changes by at most a factor \(e\) between adjacent grid values or an intervening point, by bounding numerator and divisor against each other. Use canonical versions formed by weighting the ordinary conditional law. For countably many increasing records the versions and bounds hold simultaneously off a common null set by first fixing an ordinary disintegration at each record and then varying the bounded weights.

Union over the \(4^n\) choices of signs and labels and \(k+1\) grid points. The ordinary exceptional probability is at most \(4^n(k+1)e^{H-mp/16}\), eventually at most \(e^{-mp/32}\) since \(H=O(n\beta R^3)\). Off this event the posterior mass of \(F\) is at most \(e^{1-mp/16}\) for all those choices, all \(t\) and all prefix indices or stops. On a fixed placement this also includes any polynomial number of predetermined filtrations by paying their count. It includes arbitrary lengths of a single filtration. For held laws the ordinary event is at each fixed exterior \(y\), uniform in the constants. It can be integrated against the ordinary exterior marginal. No union over arbitrary hindsight choices of records or pointwise simultaneous claim over different held exteriors is used.

For a fixed weighted test replace \(m\) throughout §4 by \(W/w_{\max}\). The record transfer is informative only if the resulting exponent pays the actual \(H\) and mesh. One cannot conclude it from the expectation bound alone. These arguments concern exact raw exterior records. A retained likelihood reading both the cores and the pulse blocks, coarse repair data among the pins, or a restriction removing the image of the pulse would require a new comparison.

## 5. A selected-row failure and its limits

Select the 72 rows per success before the fresh coarse draw. For \(K\ge1\) the sets are disjoint. By (2) the ordered action in the union buffer is at most \(13Kd^2\). The squared change of reference exceeds \(70Kd^2\). Since \(u_e=v'_e\), \(C_e=|q_e-v'_e|^2\). Half the squared reference change is bounded by \(C_e+|q_e-v_e|^2\). Thus
\[
 \sum|q_e-v_e|^2\le2\sum C_e+\mathcal E_{\rm buffer}
 \quad\Longrightarrow\quad \sum C_e\ge7Kd^2.
\]
At every fixed finer field and supported mark the success probability for this inequality under the entire normalized product of the fresh 384-path rows is bounded by
\[
     \exp\!\left(K[72\log(2\sqrt2)-7ad^2/2]\right).
\]
This is the radial moment at half sharpness, integrating every unselected link. It holds before the marks by their unit mass. For \(a\to\infty\) the bracket eventually falls below \(-1\). Even at the tilted raw records of §4 the conditional probability of \(F\) or success on its complement is then at most \(e^{1-mp/16}+e^{-mp/2}\), on the common ordinary event. These are forecasts **before** the coarse rows. Pins on the coarse outcomes can change the comparison.

The two positive costs already grow on the full specified sets, by nonnegativity. The inequality with the original reference is disproved on an allowed selected subset, without asserting failure on the entire torus when unrelated cells pay for it. The counterexample requires fixed thresholds. Shrinking thresholds would need a new quantitative estimate of the constants from 2927. The comparison with repaired straight products survives. Here the input is a single finer Wilson field. This is no assertion about the law of a depth-dependent intermediate field in a repair tower. A rough count or squared mismatch cannot be inserted in place of a centered signed coefficient. In particular (3) is neither a lower bound for the signed current nor a disproof of the annulus estimate.

## 6. The complementary upper bound on the actual additive cost

Here the universe \(\mathcal T\) is a deterministic family of distinct positive coarse rows. Use the union of the windows in §3, for instance, and keep all doubled bases buffered from core and boundary as follows. Apply 2927 at deficit \(r^2/4\), with constants \(L_1,C_1\), and require radius \(b_1=L_1+28\) about each doubled base free of all changed log weights. This holds on those windows eventually. Take fine periods greater than \(2b_1+4\). We may increase the previous \(B\) to \(\max(B,b_1+2)\) throughout. Write \(N_T=|\mathcal T|\).

Use the local event \(B_e\) that there is an input face of chord greater than \(r/2\) within 26 of the doubled base. It reads link bases within 27. R drawn_eq_of_far, lines 630–638, implies that every changed straight product on a supported mark lies in \(B_e\). For the broader count of straight paths touching repair interiors the same implication follows from the existence of a marked request at the center within 25 of the affected link base. Root 2927 and the union bound at every complement of the radius-\(b_1\) block give
\[
  \Pr(B_e\mid\text{outside})\le q=\min(1,6\cdot53^4 C_1 e^{-\beta r^2/16}).
\]
Greedily color the rows at sup distances at most \(2b_1\) between doubled bases with \(D=4(4b_1+1)^4\) colors. This bounds one plus the degree, including the other directions at a base. On each color the previous indicators are outside the next block. Its exponential moment at one is at most \(\exp((e-1)q N_{\rm color})\), by the conditional Bernoulli bound. Consequently in each full law
\[
 \Pr\{\sum_{\mathcal T}1_{B_e}>(e-1)qN_T+D x\}\le D e^{-x},\qquad x\ge0.
\]
No events concerning the unobserved marks were conditioned on.

Use the same grid and record transfer as §4 with \(x=2(H+\log(4^n(k+1)D)+2\gamma R)\), \(\gamma>0\). The ordinary exceptional mass is at most \(e^{-2\gamma R}\). At every retained record and interpolation value the conditional probability of exceeding this threshold is at most \(e^{1-x/2}\). Therefore the forecast of the actual affected-row charge \(4J\) is bounded by
\[
      4[(e-1)qN_T+D x+N_T e^{1-x/2}].
\]
The unscreened prior also obeys the stronger expectation bound \(4qN_T\). For \(N_T=O(n R^4)\) and fixed thresholds the record upper bound is \(o(nR^4)\) uniformly after the stated onset, with an explicit surface term of order \(D n\beta R^3\). In the same thick windows §4 gives a lower bound of order \(nR^{39/10}\) on typical forecasts of the count if \(\mathcal T\) contains the constructed rows. There is no order-\(n\) additive estimate. Taking both conclusions uses the union of the two ordinary exceptions. This is a statement about the actual affected paths, separate from the signed ring comparison.
