# Ordered Wilson contacts with one long member

III/master, 2026-12-27. Paper calculation at 615c4ab5cb2ede9106458465a810b7eafc3e7b18.

**Result on the numerical inputs below.** At every $\beta\in[.48890,.48892]$ on the original SU(2) spatial slice of side four,

$$
 m_{\rm far}<.005750,\qquad
 \sum_{\min(|a|,|b|)\ge6,\ \max(|a|,|b|)\ge12}
 \|\operatorname{Cov}_\pi(F_a,F_b)\|_{\rm HS}^2 <.014092 .
$$

The first bound also covers the whole ordered sum with both degrees at least six and one at least fourteen. Both bounds allow every spin, overlap, winding and total degree. The corresponding estimates using only the uncentered raised bound in place of the improved raised bound are $.005963$ and $.014658$. A separate direct estimate gives $.031174$ or $.031776$ for the squared centered norm of the entire degree-six-and-higher kernel. This last estimate supplies the numerical premise of root 2851 without using the high conditional sum. It does not evaluate that sum in (11).

These are implications from prior paper and numerical inputs. The calculation uses no new enumeration. No project programs, Lean checks or builds were run here. The raised partition estimate uses floating point and the low fees rely on the cited inventories. The signed comparison $\Delta\le .029$ remains undecided.

## 1. The law and the ordered sum

Use the notation of [the raised time weight, §§1–2](RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md) and [the four responses, §§5–7](SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md). On the 192 spatial bonds let $\pi$ have density proportional to $\exp(\beta\sum_p\operatorname{Re}\operatorname{tr}U_p)$ relative to product probability Haar. Set $Q=1-|1\rangle\langle1|$ on $L^2(\pi)$. For bond indices $a=(a_e)$ let $F_a$ be the column of orthonormal gauge invariant Haar spin networks of these indices, scaled by $(\prod_e R_{a_e}(\beta))^{1/2}$. Write

$$
 A_a=QJ_aQ,\quad J_a(X,Y)=\langle F_a(Y),F_a(X)\rangle,\quad
 K_i=\sum_{|a|=i}A_a,\qquad |a|=\sum_e a_e .
$$

All these operators are positive. The Hilbert space of self-adjoint Hilbert–Schmidt operators uses $\langle A,B\rangle=\operatorname{Tr}(AB)$. Factoring the Gram kernels through the centered columns gives

$$
 \langle A_a,A_b\rangle
 =\left\|\int (F_a-\pi F_a)(F_b-\pi F_b)^*\,d\pi\right\|_{\rm HS}^2
 \ge0 . \tag{1}
$$

In particular the inequality applies to each ordered assignment pair separately. All common links have their original values in both columns. At an occupied binary link the product uses both channels of the defining representation tensor its dual, including the adjoint. For an explicit check, conditioned on all other bonds a link quaternion $x$ has density proportional to $\exp(2\beta x\cdot H)$ where $H$ is the sum of the four spatial staples. At $H=0$, two copies of the same trace $2x\cdot v$, $|v|=1$, have product mean one. Redrawing that link would give zero. Formula (1) also keeps the full Wilson drift when $H\ne0$. It involves no new conditional independence assumption.

Multiplying the links across a periodic cut by the central sign leaves $\pi$ unchanged and multiplies the two columns by their respective winding characters. Unequal winding sectors therefore give zero. Odd total degree vanishes by applying the central vertex sign on one bipartition class. Through degree six the nonconstant possibilities are fundamental simple cycles of lengths four or six. Indeed a surviving invariant matching decomposes into nonreversing closed walks of length at least four, and a nonsimple one has length at least eight. See [the two-sided calculation, §2](TwoSidedConditionalCovariancesOfAllWilsonSpinsThroughDegreeEight4D.md). Thus the residual list after removing the constant and 240 four-cycles starts at degree six.

The sums may first be taken over finite cutoffs. The Wilson character coefficients have factorial decay at fixed coupling and there are finitely many bonds. For example the absolute kernel sum after a factor $z^{|a|}$ is bounded by $(\sum_{j\ge0}(j+1)^2z^j R_j(\beta))^{192}$. The centered series converge in Hilbert–Schmidt norm, and (1) allows monotone passage for the double sums.

## 2. A bound by projection onto the high degrees

Fix $z=1.4875$, $P=\sum_{i\ge0}z^iK_i$ and $\|P\|_{\rm HS}\le c$. All norms below are Hilbert–Schmidt unless marked otherwise. For even $D\ge12$ put

$$
 L=\sum_{6\le i<D}K_i,\qquad H=\sum_{i\ge D}K_i,\qquad
 M_D=2\langle L,H\rangle+\|H\|^2 .
$$

Here $M_D$ is the ordered sum with both degrees at least six and one at least $D$. The factor two counts the two mixed orders. The square counts each diagonal once and each off-diagonal pair in both orders. Hence $m_{\rm far}\le M_{14}$, including disconnected symmetric differences and every shared-path multiplicity. We can discard the restrictions on contact, equal winding, symmetric difference and total degree because each summand in (1) is nonnegative.

For any real $0<p<2z^D$, let

$$
 B_p=\sum_{6\le i<D}(1-z^i/p)_+K_i,\qquad \|B_p\|\le b .
$$

Since every inner product with $H$ is nonnegative for the individual kernels in $P$,

$$
 \langle L,H\rangle\le\langle B_p,H\rangle+p^{-1}\langle P,H\rangle
                         -p^{-1}z^D\|H\|^2 .
$$

With $w=\|H\|$, Cauchy–Schwarz and completion of the square give

$$
 \boxed{\quad M_D\le 2(b+c/p)w-(2z^D/p-1)w^2
           \le\frac{(b+c/p)^2}{2z^D/p-1}.\quad} \tag{2}
$$

The subtraction keeps the contribution of the high degrees already included in $\langle P,H\rangle$. It requires no simultaneous diagonalization. At $H=0$ the first bound gives zero. The denominator restriction is needed for the second inequality.

**Simpler input option.** If the only low bound used is $\|\sum_{6\le i\le10}K_i\|\le .13534$, take $z^6<p\le z^{12}$ and $b=(1-z^6/p)\cdot.13534$ in (2). In this range each positive coefficient of $B_p$ is at most $1-z^6/p$ and occurs at a degree at most ten. Equivalently set $t=.13534$, $u=z^D$, $v=(c-z^6t)/u$ and $p=uv/(t+v)$. In these four cases $z^6<p<z^{12}$. The result is $M_D\le 2tv+v^2$.

| $c$ | $M_{12}$ upper | $M_{14}$ upper |
|---:|---:|---:|
| 7.867 | .017740 | .007281 |
| 8.0661 | .018387 | .007527 |

The raised paper §8 supplies this one low input. The smaller bounds below use the split by degree.

## 3. Inputs and their scope

**Raised norm.** The [raised paper, §§2, 7](RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md) gives $\|\sum_a z^{|a|}J_a\|^2\le65.0613$. Compression gives $c=8.0661$. The spatial probability stays $\pi$. In particular $z$ does not replace $\beta$ by a different spatial coupling. For $c=7.867$ also use the constant matrix entry lower bound $1+.13z^4+.00610 z^8$ in [the four responses, §§6.1–6.2](SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md). Hilbert–Schmidt orthogonality of the four blocks for constants and their complement gives

$$
 \|P\|^2\le65.0613-(1+.13z^4+.00610 z^8)^2<7.867^2.
$$

The two versions use the same raised partition input. The larger constant dispenses with the estimate of the constant matrix entry.

**Low norms.** Write $T_j=\sum_{6\le i\le j}K_i$. In each row the ordered sharing charge is $m$ and the Euclidean norm of the eight sector sums of exterior conditional variances is at most $s$. The values in the middle columns are prior upper bounds or sums of such bounds.

| $j$ | $m$ | $s$ | $t_j$ with $\|T_j\|\le t_j$ |
|---:|---:|---:|---:|
| 6 | .001186 | .039272 | .059280 |
| 8 | .005526 | .068268 | .115934 |
| 10 | .008239 | .074452 | .135333 |

For clarity, for a disjoint partner of $a$ its feature is measurable on the exterior of $a$. Its covariance with the centered column of $a$ therefore uses the conditional mean of that same column on this exterior. For fixed $a$, sum the resulting squared inner products over all disjoint partners of equal winding. Enlarging this last sum to the whole sector bounds it by the sector operator norm times the expected squared conditional mean. Cauchy over sectors bounds the whole disjoint part by $s\|T_j\|$. No conditional law for one pair is reused as the underlying probability of another. This proves $\|T_j\|^2\le m+s\|T_j\|$. Each last column satisfies $t_j^2-st_j-m>0$.

Here are the inputs for each split.

* The [degree-ten enumeration, §§4, 6](SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md) uses one fee in both accumulators when at least one member through eight lies outside the standalone fundamental six- and eight-cycles. The stored difference $.00552564749412-.00434040598421<.001186$ pays all pairs within those cycles, hence also degree six alone. The same enumeration supplies $.005526$, $.002713$ for maximum degree ten and $.074452$ for the conditional norm through ten.
* The [star calculation, §§3, 5](StarChargeOfTheSimpleCyclesAndTheOddWindingsAtTheSecondRung4D.md) has the degree-six row $(37781375019555275072661028864,18549618153831777540726162432,0,0)$ at scale $10^{30}$ in its stored short table. Grouping by number of winding axes and using permutation symmetry gives $s_6^2\le .037782^2+.01855^2/3<.039272^2$.
* For six- and eight-cycles together [the spectrum calculation, §8](SecondRungWilsonSpectrumAndFullBoxCredit4D.md) gives $.0462$ from the grouped row $(.043423,.026894,.000539,0)$. The [two-sided calculation, §3](TwoSidedConditionalCovariancesOfAllWilsonSpinsThroughDegreeEight4D.md) supplies $.022068$ for all other assignments through eight. The triangle inequality gives $.068268$. These conditional estimates can be combined with separate near charges because they bound distinct quantities under the same law.

For identification the files under III root in the next table are relative to

    STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/

| input | SHA-256 read during this calculation |
|---|---|
| level0_1226/cycles_with_stars.short.json | 7ED942B091A4CC6398EE7A69508E673EE06BB77A8B3B721375A55A39E29FCB6C |
| threshold_1226/signedTenFinalResults.txt | 93FA6BAB319BFED1BBFFEAC35764641A642DFD8F65DE967797FF65183D841ECC |
| LEAN/aperanton/SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md, from III root | 67799BD31EFE200098E5DEABD14010C3C9206278B6BB18483CA9F910BB0FB1B6 |

## 4. Evaluation and checks

For $z^8<p<z^{10}$ the only coefficients of $B_p$ are those of $K_6,K_8$. Use

$$
 p B_p=(z^8-z^6)T_6+(p-z^8)T_8,\qquad
 p b=(z^8-z^6)t_6+(p-z^8)t_8 .
$$

The rational check in each row is $(p b+c)^2 < U p(2z^D-p)$.

| $c$ | $D$ | $p$ | upper $U$ on $M_D$ | attainable above in the scalar relaxation |
|---:|---:|---:|---:|---:|
| 7.867 | 12 | 35.36 | .014092 | .0140915 |
| 7.867 | 14 | 42.35 | .005750 | .0057495 |
| 8.0661 | 12 | 36.19 | .014658 | .0146575 |
| 8.0661 | 14 | 43.55 | .005963 | .0059625 |

**Sharpness of the relaxation.** Use a unit rank-one projection $E$ orthogonal to constants in the centered space. Put $K_6=t_6 E$, $K_8=(t_8-t_6)E$ and $K_D=wE$ with

$$
 w=\frac{c-z^6t_6-z^8(t_8-t_6)}{z^D}.
$$

Set all other $K_i$ to zero. This meets the three norm caps and the raised cap, and $M_D=2t_8w+w^2$ exceeds the last entry of each row. The example tests only positivity and these four scalar caps. It makes no claim that a Wilson covariance has this form. An improvement by more than the displayed rounding gaps requires additional information beyond those caps.

**The full degree-six-and-higher norm.** Coefficientwise positivity gives

$$
 0\le\sum_{i\ge6} K_i \le
 z^{-12}\big[P+(z^8-z^6)T_6+(z^{10}-z^8)T_8+(z^{12}-z^{10})T_{10}\big].
$$

Taking Hilbert–Schmidt norms by (1) and applying the triangle inequality yields

| $c$ | norm upper | squared norm upper | margin below $.042025$ exceeds |
|---:|---:|---:|---:|
| 7.867 | .176561 | .031174 | .010851 |
| 8.0661 | .178257 | .031776 | .010249 |

The rightmost comparison is to the premise hoth in [the raised paper, §8](RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md). Restricting the ordered sum to any per-link cutoff only lowers it. With unnormalized slice total $q$, multiply the squared bound by $q^4$. This argument involves neither a spatial limit nor a first-power estimate for the high conditional variances.

## 5. What remains in the literal binary test

The [binary handoff, §3](HandoffK1WilsonDegreeTwelveAndGrowingTransfers4347C43039.md) gives the combined contribution through degree ten below $.015077$ and the degree-twelve conditional norm below $.005650$. The [star and relative transfer note, §6.2](WilsonStarBoundsAndRelativeTransferComparison0B88CC92D3.md) gives $.006109$ starting at degree 32. Use $M_{12}$ for the entire near sum with one member of degree at least twelve. This replaces the handoff's degree-twelve near fee, the degree-at-least-thirty pair charge and every difference-size charge from §7 of the four responses. Adding any of them again would duplicate pairs.

With $s_{\rm mid}$ the conditional norm from binary degrees 14 to 30,

$$
 m'+.2428s_2
 \le .015077+M_{12}+.2428(.005650+s_{\rm mid}+.006109).
$$

It suffices that $s_{\rm mid}\le.04595$ with $c=7.867$, or $s_{\rm mid}\le.04362$ with $c=8.0661$. The resulting upper bounds are $.0431807452$ and $.0431810212$, both below $.04318248$. The same $M_{12}$ applies to the [all-spin star test for $K_6$, §3](StarChargeOfTheSimpleCyclesAndTheOddWindingsAtTheSecondRung4D.md). There the allowance for its own nonseparated conditional norm from degree twelve is $.04741$ or $.04508$ since the total budget there is $.025604$.

**Why an independent conditional estimate matters.** On a finite product of fair signs $\xi_i$, take $N$ centered columns $\xi_i/\sqrt N$. Put a second copy of each sign outside its designated support. Every column then equals its exterior conditional mean, so the sum of conditional variances is one. The squared centered Gram norm is only $1/N$. This example concerns the inference from a squared norm alone. The Wilson first-power sum requires its own argument. The direct bound for hoth above and this open condition in (11) have different conclusions.

## 6. Optional full-kernel consequence

Use the four-cycle estimates and completion of the square from [the four responses, §6.3 (8)](SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md). Put $b_i=1-z^{i-12}$ for $i=4,6,8,10$. For the weighted low residual $\sum_{i=6,8,10}b_i K_i$ the charges can be taken as

$$
 \begin{aligned}
 m&=.001186 b_6^2+.004341 b_6b_8+.002427 b_6b_{10}+.000287 b_{10}^2,\\
 s&=.039272(b_6-b_8)+.068268(b_8-b_{10})+.074452 b_{10}.
 \end{aligned}
$$

Indeed every pair through eight outside the standalone cycles has at least one degree-eight member. The degree-ten accumulator in §3 has one mixed order $.00121313162927$ and total $.00271215669358$, with equal transposed fees checked before summation. The two mixed orders cost less than $.002427$, leaving a fee below $.000287$ for degree ten against itself from the same table. The conditional line uses positive differences of weights on the nested lists.

With $b_4K_4$ as the first block, (8) and the raised term give

$$
 \left\|\sum_i K_i\right\|
 \le\sqrt{.0061 b_4^2+.045 b_4 s+s^2/4}
       +\sqrt{m+s^2/4}+c z^{-12}.
$$

The two radicals sum to less than $.17596313$. For $c=7.867,8.0661$ respectively the total is below $.243002,.244699$. Using $a_0>1.1362$ from the four responses §6.1 gives $A_0(2)<.08946,.09068$ respectively by $2\log(1+(\|\sum_iK_i\|/a_0)^2)$. For a rational check on an upper target $u$ it suffices to compare the squared ratio to $u/2+(u/2)^2/2+(u/2)^3/6$. Both values still rely on the four-cycle and normalization estimates. Neither settles the signed difference between levels.
