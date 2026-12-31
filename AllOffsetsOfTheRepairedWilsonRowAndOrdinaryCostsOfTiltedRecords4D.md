# All offsets of the repaired Wilson row and ordinary costs of tilted records

27 December 2026 · III/master · Integrated Ring. Paper proof, including the sharper geometric constants. Source references are relative to `LEAN/aperanton/` at `29cc17d09a`. The concentration statements below refer to particular experiments. We keep their conditioning separate.

## 1. A bound including collapsed path averages

Use probability Haar on unit quaternions and the real scalar product in four dimensions. Double each coarse period, with no divisibility premise on the coarse periods. At a positive coarse link $(x,\mu)$ let $v$ be the two longitudinal steps from $2x$ in a *single* finer field $U'$. Take all $16\cdot24$ paths $p$ of `Aperanton/CovariantStapledBlockGauge4D.lean:320–350`. Use uniform mass, including repetitions. Specifically, follow the selected offset bits in the given permutation, take two positive $\mu$ steps, then return along the inverse translated offset path. This is `cornerAverage` in `Aperanton/TheEnergyOfAChainOfBlockAveragesPaysForItsCoarsestFieldWithANumberFreeOfTheLevels4D.lean:1021–1034` (E). `stapledLinkAct` at line 352 of the first file uses a different 192-term set.

Write $u=E_p p$, $x_u=|u|\le1$, $D=1-x_u^2$, $A=E_p|p-v|^2$ and $C(q)=2(x_u-u\cdot q)$. Then
\[
 A=D+|u-v|^2=2-2u\cdot v,\qquad
 D=\tfrac12 E_{p,p'}|p-p'|^2
\]
for independent paths at this fixed field. All offsets with no transverse bit give exactly $v$, including the pure longitudinal detour whose last step cancels. Thus $P(p=v)\ge1/8$. Cauchy applied on the other seven eighths gives $|u-v|^2\le7A/8$ and $A\le8D$.

For a fine site $y$, put $d_{\mu\nu}(y)=|1-U'_{\mu\nu}(y)|$, using the oriented square of E, with $d_{\mu\mu}=0$. For a set $F$ use
\[
 E_F(U')=\sum_{y\in F}\sum_{\mu,\nu} d_{\mu\nu}(y)^2.
\]
This is the **ordered** cell energy, four times the unordered sum of $1-\operatorname{Re} U'_p$. For any coarse link set $T$ and $F$ containing the bases of its swept squares,
\[
 \sum_{e\in T}\left(A_e+\frac4{63}A_e^2\right)
       \le\frac{53}{100} E_F(U'),                                      \tag{1}
\]
\[
 \sum_{e\in T}|q_e-v_e|^2
       \le 2\sum_{e\in T} C_e(q_e)+\frac{6678}{7100}E_F(U') .              \tag{2}
\]
In particular there is no lower bound on $|u|$ in (2). The coefficient is relative to the specified energy. The left side is squared error of links relative to straight products. This does not iterate as contraction of the plaquette energy.

### The filling and the nonlinear term

Let the number of selected transverse bits be $d$. Suppress a longitudinal step in counting $d$ but include it in the current base. A transverse displacement $\nu$ from base $y$ replaces the longitudinal word $L$ by the transported word $L'$. With positive-link orientation,
\[
 L'L^{-1}=U'_{\mu\nu}(y)^{-1}
  \left[U'_\mu(y) U'_{\mu\nu}(y+\hat\mu)^{-1}U'_\mu(y)^{-1}\right].
\]
This follows by cancellation, as in E lines 888–921. The offset transports already applied conjugate this comparison. If $\nu=\mu$, the two words are equal. Inserting one factor at a time joins $v$ to $p$ through unit quaternions with exactly $2d$ chord lengths equal to the indicated $d_{\mu\nu}$, counted with multiplicity. Both left and right multiplication preserve chords. The computation holds in the covering lattice and descends at the periodic seams. There is no choice of a logarithm, abelian rearrangement or assumption on winding holonomy.

For $d>0$ use $w=(200,65,36)$, $W_d=\sum_{r<d} w_r$. Number transverse moves from $r=0$. Divide mass $w_r/W_d$ between their two squares, two thirds for the square with even $\mu$ base coordinate and one third for the odd one. Every doubled period is even. The resulting edge masses $\lambda_i$ sum to one, each at most $2/3$. Use the even square **first in the first nontrivial move**. For a product $ab$ the two decompositions $a b$ and $b (b^{-1}ab)$ allow either chord first, since conjugation preserves length and factors act by left multiplication in reverse chronological order. The resulting first mass $s=2w_0/(3W_d)$ lies in $[400/903,2/3]$. The bound on the maximum mass alone would not justify the existence of a vertex in the middle third.

With $z$ this first intermediate unit vertex and $Y=|p-v|^2$, weighted Cauchy separately on both pieces gives
\[
 \sum_i |\Delta_i|^2/\lambda_i \ \ge\
 \frac{|z-v|^2}s+\frac{|p-z|^2}{1-s}
 = Y+\frac{|z-(1-s)v-sp|^2}{s(1-s)}
 \ \ge\ Y+\frac{Y^2}{18}.                                            \tag{3}
\]
Indeed the chord interpolant has squared norm $1-s(1-s)Y$, so its distance from $z$ is at least $s(1-s)Y/2$. Also $s(1-s)\ge2/9$. This includes zero chords, the antipode, and the two-edge case. For $d=0$ the required lower bound is zero. Averaging (3) and using $E_p Y^2\ge8A^2/7$ gives the left side of (1). For equal weights the identity $m\sum|\Delta_i|^2-|\sum\Delta_i|^2=\sum_{i<j}|\Delta_i-\Delta_j|^2$ gives a separate check. At vertex $z_i$, $z_i\cdot(\Delta_i-\Delta_{i+1})=(|\Delta_i|^2+|\Delta_{i+1}|^2)/2$. This equal-weight argument alone does not give the incidence-weighted estimate used here.

### Exact loads of the squares

Fix $\mu\ne\nu$ and the fine base $y$. A contribution with longitudinal axis $\mu$ requires $y_\nu$ even. The odd coordinates among the two axes different from $\mu,\nu$ specify exactly the set of transverse steps preceding $\nu$. Write $r$ for their count. For a specified offset and permutation satisfying this pattern, write $\xi$ for the displacement before the step, including any longitudinal bit. Solve
\[
                 y=2x+\xi+k\hat\mu,\qquad k\in\{0,1\}.
\]
The parity at $\mu$ fixes $k$, and each doubled coordinate then fixes at most one coarse residue. Omitting links can only lower the load. This argument works across the join and is independent of the order used to insert the two group factors.

Conditional on $d$, the ordered transverse list is a uniform ordered sample without replacement from three axes. If $d>r$, the probability of $\nu$ at rank $r$ with this exact preceding set is $1/[3\binom2r]$. Otherwise it is zero. Hence before the within-pair division the load is bounded by
\[
 b_r=\frac{\sum_{d=r+1}^3\binom3d W_d}{8\cdot 3\binom2r w_r}
       \in\left\{\frac{53}{150},\frac{137}{390},\frac{301}{864}\right\}
\]
in rank order. These are at most $53/150$. The multipliers after division are $3/2$ for an even longitudinal coordinate and $3$ for an odd one. At fixed unordered plane and base, if both coordinates are odd neither orientation contributes. If one is odd, only its use as the longitudinal coordinate contributes. If both are even, add two contributions each with multiplier $3/2$. Thus the total is at most $3\cdot53/150$. Reverse orientation inverts the group word at the same base, so the ordered energy counts the same square twice. This proves (1).

An independent integer enumeration uses the following loops. For each longitudinal axis, each four-bit offset and each of the 24 permutations, start with parity zero and transverse rank zero. For each selected axis flip its parity after the step. At a selected transverse step, for the two base parities before and after toggling the longitudinal bit, add $3 W_d(23400/w_r)$ times one for even or two for odd, and increment rank. Use denominator $2\cdot384\cdot23400$. After adding the reverse orientation the 96 plane-parity numerators have frequencies

| numerator | 0 | 18782400 | 18938880 | 19049472 |
|---|---:|---:|---:|---:|
| frequency | 24 | 18 | 36 | 18 |

The maximum divided by twice that denominator is $53/100$. This calculation checks the load count. The proof for every volume is the parity argument.

### Absorbing low norms

Writing $x=x_u$ temporarily, the exact radial relation $|q-u|^2=C(q)+(1-x)^2$ gives
\[
 |q-v|^2\le2C(q)+2A-4x(1-x).
\]
To absorb the last two terms into $(126/71)(A+4A^2/63)$ it suffices that
$8 A(2-A)\le284x(1-x)$. For $A\ge2$ this holds. Otherwise $A\le2$ and $2-A=2u\cdot v\le2x$ suffice up to $x=63/71$. For $x\ge32/39$ use $A\le8(1-x^2)$ and $2-A\le2$, since $128(1+x)\le284x$. These intervals overlap and include $x=0,1$. Multiply (1) by $126/71$ to obtain (2). The indicator estimate $1_{x<3/7}\le49D/40$ is true. A separate payment for a count of low rows is unnecessary in (2).

## 2. Returning to the field before repair

Use the mark law in `Aperanton/KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D.lean:535–540` with the two Bernoulli probabilities applied to $|1-U_p|$. Sum over the entire mark set with both products, including misses. Use `Thresholds` and `cubesOf 24 74` in `Aperanton/RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D.lean:550–637` (R), and `HealingNumbers` at `Aperanton/AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D.lean:879–911` (H) at $(1,24,3,k,r,r',42501r',\varepsilon)$, $\varepsilon\ge0$, finer sides $>51$. Either the clipped ramp or its square obeys the thresholds when $r,r'>0$. All estimates are for every supported mark vector, with $U'$ the repair of $U$.

For ordered faces at $z$, R `repairedField_le` bounds $d'_{\mu\nu}\le d_{\mu\nu}+42501r'$ (we increased the additive coefficient $17\cdot50^2$ by one). The reversed and equal axes follow by inversion and the identity. If any of the relevant links changes, R `drawn_eq_of_far` requires a place with an input face of chord $>r/2$ at distance at most $25$ from its base. Every incident base is within one of $z$. Put $e_z$ for the ordered energy at $z$ and $F^{+26}$ for the union of periodic radius-26 balls. Then either the cell is unchanged or $\sum_{y:d_\infty(y,z)\le26} e_y>(r/2)^2$. The clean inequality in H gives
\[
  2^{66}127^4\cdot16(42501r')^2\le(r/2)^2.
\]
Young with $h=2^{-33}$ on all sixteen ordered slots gives
\[
 e'_z\le(1+h)e_z+
    \frac{1+2^{33}}{2^{66}127^4}\sum_{y:d_\infty(y,z)\le26} e_y .
\]
Each $y$ occurs at most $53^4$ times even with wrapping, so $E_F(U')\le(1+h)^2 E_{F^{+26}}(U)$. In E lines 1389–1395, for all coarse bases of distance plus five at most $6\cdot2^j$, use the fine cone of distance plus six at most $6\cdot2^{j+1}$. Doubling and adding at most two to the distance puts all swept bases inside it. For an arbitrary selected set use the actual union of swept bases, or a deterministic containing set. New visits to the same coarse link are new charges.

Consequently the energy coefficient in (2) on the buffered **original** field is
\[
                 \alpha=\frac{6678}{7100}(1+2^{-33})^2<0.941 .           \tag{4}
\]
This step is about $U$ in the action term. The reference $v$ is still the straight path of $U'$. Changing that path is a separate comparison.

## 3. Predictability, posterior projections and the terminal energy test

At a coarse draw of sharpness $a$ the normalized product law given the entire finer field and supported mark vector has factors
\[
 k_a(q)=\frac{\exp(2a u\cdot q)}{\mathcal Z(2a|u|)},\qquad
 \mathcal Z(s)=\int_{S^3}\exp(sq_0)\,dq.
\]
This uses the full trace of $p q^{-1}$, weight $a/384$ per path in the action. The same formula holds with the inverse order by the trace and inversion symmetries. For a fixed arbitrary quaternion $v$ the exact square transform is $e^{t(1+|v|^2)}\mathcal Z(|2au-2tv|)/\mathcal Z(2a|u|)$.

With $m=\mathcal Z'/\mathcal Z$ we have $s(1-m(s))\le3/2$ for $s\ge0$. Indeed $s(\mathcal Z-\mathcal Z'')=3\mathcal Z'$ by integrating the derivative of $(1-z^2)^{3/2}e^{sz}$ against $dz$ on $[-1,1]$ with zero endpoint values. The marginal Haar factor is $2\sqrt{1-z^2}/\pi$. Consequently the derivative of $e^s[s\mathcal Z'-(s-3/2)\mathcal Z]$ is $e^s(\mathcal Z-\mathcal Z')/2\ge0$, and its initial value is $3/2$. Integrate the logarithmic derivative of $e^{-s}\mathcal Z(s)$ between $2(a-t)|u|$ and $2a|u|$ to obtain
\[
 E_{k_a} e^{tC(q)}\le[a/(a-t)]^{3/2},\qquad 0\le t<a .
\]
At $u=0$ the left side is one. For any fixed $v$, $A=1-|u|^2+|u-v|^2$, hence
$\log E e^{t|q-v|^2}\le 2tA+(3/2)\log(a/(a-2t))$ for $0\le t<a/2$. The stronger (2) uses the straight repaired path and uniform corner weights.

Run the finite chain from fine to coarse. At a transition allow any set $T$ of distinct rows chosen from the history including its mark, before those draws. Unpriced rows integrate to one. By (2)–(4) the charge
\[
 Z_j=\frac{a_j}{4}
  \left(\sum_{e\in T}|q_e-v_e|^2-\alpha E_{F^{+26}}(U)\right)
        -|T|\log(2\sqrt2)
\]
satisfies $E[e^{Z_j}\mid\text{past, mark}]\le1$, also for $a_j=0$. The earlier definition of $F$ can use all possible offsets. Summing the normalized mark law gives the same guarantee before marks. Within a level a predictable selection of fresh distinct rows is also allowed by using the individual costs $(a_j/2)C_e-\log(2\sqrt2)$ as the supermartingale increments, then (2) on the realized selected set, at any prefix. New radii using the same realized draw must be combined as a union or charged with their actual multiplicity. For multiple weights one can integrate the nested sets $\{e:w_e\ge t\}$ over $t\ge0$ in (2), charging each fine site its maximum covering weight. The exponential argument still requires its coefficient at each draw to stay within the row budget.

**Two different projection rules.** Let $\mathcal F_i$ be the full history to the current transition or individual noise draw. For $\mathcal H_i\subseteq\mathcal F_i$ increasing, $Z_i$ adapted and $E(e^{Z_i}\mid\mathcal F_{i-1})\le1$, conditional Jensen gives
\[
 E[\exp(E[Z_i\mid\mathcal H_i])\mid\mathcal H_{i-1}]\le1.
\]
Thus the frozen sum of these signed posterior charges crosses $z$ with probability at most $e^{-z}$. The cost and reference are inside the **same** posterior. In particular one may use the single-row charges with reference $v$ and conditional cost $2A$ before applying the actual field bound to a whole level. For the level charge use one posterior per transition. One cannot group forecasts frozen at different records by a pointwise sum inequality that holds at a single field.

For arbitrary increasing observation fields $\mathcal G_i$ of the full finite experiment, including future pins, let $Z^*$ be the maximum of the full partial sums and zero. At ordinary mass $p$ of an event $E$, $\int_E Z^*\le p(1+\log(1/p))$ by integrating $\min(p,e^{-x})$ on the positive half line. Apply this at first passage of $E[Z^*\mid\mathcal G_i]$ above $1+y$. The union event has probability at most $e^{-y}$. This prices all forecasts of all **complete partial sums at one record** on each remaining history. It does not freeze different increments at different future records.

### Removing the fine premise with a buffer

Use H at $A_0\ge74$, delay $k\ne0$, $m\ge n_0+6+k$, with $\varepsilon>0$ and $c_j$ successive doubled centers. Condition on any input with ordered energy at most $\varepsilon$ on
$2^{n_0}<d_\infty(y,c_m)$, $d_\infty(y,c_m)+37\le A_0 2^m$.
Put
\[
 K=(2A_0 2^m+1)^4,\qquad
 J=\sum_{j<m}4[2(A_0 2^j+1-37)+1]^4.
\]
The failure probability for a specified coarsest oriented chord $>r/2$ at the center is at most $(2\sqrt2)^J e^{-b\varepsilon/2}$ when all $a_j\ge b\ge0$. In fact the norm of the path mean is at most one, and every individual path is within the spread of E of that mean. Thus $1-|u|^2$ is at most the squared spread, by averaging squared deviations. Use $\sqrt{C}$ as the square noise where required by H. The radial identity gives $|q-u|\le\sqrt C+(1-|u|)\le\sqrt C+\mathrm{spread}^2$, the deterministic noise premise. Set the other noise values to zero outside the required cone. H lines 911ff and 1323ff apply if the total charge over the cone is $\le\varepsilon$. Count all positive-link rows at radius plus 37 at most $A_0 2^j+1$, and use the moment at half sharpness. This last proof uses the radial charge directly and needs no iteration of (4).

Now integrate the actual finest Wilson law under **any** fixed complement. Put $\delta=\varepsilon/(16K)$. Take $\ell,C_\delta$ from `Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean:419–432`, `su2_rough_chance_le`. Require each fine period $>2\ell$, all test balls of that radius free, and the positive continuous multiplier of Wilson weight to have log oscillation $\le h$ on each such ball at fixed complement. For either growing sign of the electric-magnetic source this cost is zero if its full stencil misses these balls. By a union over at most $6K$ faces the resulting bound is
\[
         (2\sqrt2)^J e^{-b\varepsilon/2}
           +6K C_\delta e^{h-\beta\varepsilon/(64K)}.                    \tag{5}
\]
Indeed if all those full deficits $2-\operatorname{tr} U_p$ are below $\delta$ the energy premise holds by the sixteen ordered slots. No estimate inside the excluded hole is used.

Here is the separate check for *coarsest exterior* pins on this forward experiment. At fixed finer input the mark dependence of a repaired fine link is within $25+24+74=123$ of its base. A possible repair center is within 25. Its isolated friends are within 24, and their isolation tests use 74. The shared choice function is applied to the same finite friend set by R `friends_eq`, `centres` and `choice_mem_friends`. Relevant cubes are disjoint, the repair reads its own box within 50 of this link by R `repairAt_near`, `repairAt_off` and the box construction. The 384 words use repaired links at distance at most three from the doubled base. Computing mark probabilities adds at most one. Thus the normalized marginal on any set uses only the union of balls of radius 128 about the doubled bases. For two sets with disjoint such balls the joint marginal factors, by the independent mark bits, conditional product rows and unit integrals on all unused rows. This checks the local mechanism in the concurrent drafts `LocalRepairsAndExteriorMarginals4D.lean`, `CornerAverageReadsAndSupportedHealing4D.lean`, `BufferedRepairTower4D.lean` under `Aperanton/`. No compiled result of a draft is presumed.

A central face starts at radius at most one in link bases. For any coarsest pins at radii strictly above $d\ge258$, after $i$ pullbacks the two read sets lie respectively within $129\cdot2^i-128$ and strictly beyond $(d-128)2^i+128$. The recursion is $a\mapsto2a+128$ and $d'\mapsto2d'-128$, since doubling scales periodic sup distance exactly. Their separation suffices at each step, even if the outer set becomes empty. By induction the pullback of central test times pin likelihood is their product at fixed finest input. All marginal pin densities are positive. If
\[
             A_0 2^m+\ell\le(d-128)2^m+128
\]
then the extra likelihood is constant on the tested fine balls. This proves (5) for the corresponding normalized ratio at **every** coarsest exterior value by using that likelihood as an additional finest multiplier. It does not cover pins in the intervening levels or pins in the central cone. One may first fix depth and choose $d$ large enough. No fixed-distance or depth-uniform rate is implicit. At fixed $m,A_0$ with $b$ proportional to $\beta\sim c_1\log R$, the displayed prices give powers of $R$, not $e^{-\gamma R}$.

## 4. The cost of tilted predictions on ordinary raw records

This part is on the original periodic torus. It involves neither repairs nor marks. Use `Aperanton/WilsonAngularCurrentsAtOnePinnedTrial4D.lean:54–87,245–289`. Let $M$ be the period, $M\ge2$, $R\ge12$, $M>R/2$. Fix $n$ sites $x_j$, allowing overlap. With $b_j$ selecting F112 or F123 and $\sigma_j=\pm1$, use
\[
  S=\sum_j a_j\sum_{z\in x_j+[0,\lfloor R/2\rfloor]^4}
      (E_{b_j}(z)-P E_{b_j}(0)),\qquad
 a_j=\sigma_j32R/c_{b_j}.
\]
Here $E_b$ is exactly the selected electric-magnetic observable, $P$ the original probability of density $e^{\beta\sum_p\chi_p}/Z_P$ against link Haar with $\beta\ge0$, $\chi_p=2\operatorname{Re} U_p$, and $Q_t=e^{tS}P/P(e^{tS})$ for $0\le t\le1$. For the physical interpretation fix both $c_b>0$. The labels and all repetitions are held fixed within each experiment. We use `abs_raw` of `Aperanton/TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D.lean:1111–1130` for $|E_b|\le16$.

**Exterior comparison.** For one common set of interior links containing all the stencils, write $U=(c,e)$ and $U'=(c',e')$ with the same domains for the two copies. Let $B(c,e)$ be the ordinary log weight. Write $Z_P(e),Z_Q(e)$ for the interior integrals of $e^B,e^{B+tS}$ at fixed exterior. At fixed $e,e'$ the product $P_e\otimes Q_{e'}$ with cores exchanged has density against $Q_e\otimes P_{e'}$ equal to
\[
 \frac{\exp\Delta}{E_{Q_e\otimes P_{e'}}\exp\Delta},\quad
 \Delta=B(c',e)+B(c,e')-B(c,e)-B(c',e'),\qquad
 E\exp\Delta=\frac{Z_P(e)Z_Q(e')}{Z_Q(e)Z_P(e')}.
\]
Indeed the coordinate transposition preserves the two identical product Haar factors. The same source on the tilted core occurs on both sides. It would be wrong to drop the denominator. Nothing requires a transformation of an observed link.

Only faces touching links on both sides contribute. If their number is $J_*$, then $|\Delta|\le8\beta J_*$. Thus $Z_P(e)Z_Q(e')\le e^{8\beta J_*}Z_Q(e)Z_P(e')$. Integrating in $e'$ and then against a nonnegative exterior test proves
\[
             P(B_*)\le e^{8\beta J_*}Q_t(B_*)                           \tag{6}
\]
for every exterior event $B_*$. This is a **single** factor from comparing partition products. The fully normalized conditional replica density itself can cost two factors. The unnormalized derivation also works with common fixed pins when all exchanged coordinates remain free and identical in both copies. For arbitrary records we apply (6) to an event on one deterministic exterior. Applying it to postselected conditional laws without a retention divisor would change the statement.

**One cut.** Use periodic maximum distance of positive link bases. Take the interior to be the union of radius-$l$ balls, with $l=\lfloor R/2\rfloor+2+2i$, $0\le i\le\lfloor R/8\rfloor$. Each whole stencil lies inside. For any crossing face choose an inner link and one center covering it. Its base plane origin has distance at most $l+1$ from that center. There is also an exterior link, forcing the base distance to be at least $l$. This uses only the bases $y,y+\hat\mu,y+\hat\nu$ of positive link variables in a face, and the periodic triangle inequality. For a fixed center these pairs of radii are disjoint and within $R$. Therefore some $l$ satisfies
\[
 (\lfloor R/8\rfloor+1)J_* \le 6 n(2R+1)^4 .                            \tag{7}
\]
There is no assumption that different boxes are independent. Using a union counts any overlap safely.

**Posterior price.** Disclose raw links at bases of distance $>R$ from *every* center. Include every unpriced disclosure and match pins, seed and actual read order. For a charged fresh row $i$ let $a=\beta\sum_{\rm six} p$, the oriented unit detours at the full complement. The full log weight depending on its value $q$ is $2a\cdot q$ up to an additive constant. The six terms and source are independent of the proposed value at fixed complement. Define
\[
 Y_i=|a|-a\cdot q,\qquad
 F_i(t)=E_{Q_t}[Y_i\mid\mathcal H_i]
\]
at the enlarged record. At the preceding prefix the conditional row is the **mixture of normalized** $k_a(q)=e^{2a\cdot q}/\mathcal Z(2|a|)$. For a single-link enlargement, the reading is $E_-[Y_i(q) k_a(q)]/E_-k_a(q)$ under that same $Q_t$. Freshness is required before the draw. The observed set persists if all unread values change. For predictable choices, condition on the seed and decompose the record by Borel decision cylinders. Before the draw neither the choice nor any earlier observation reads the charged link. Under these conditions the radial estimate at half sharpness gives $E_{Q_t}(e^{Y_i}\mid\mathcal H_{i-1})\le2\sqrt2$ by averaging the free-row integral. Jensen and the tower law give the same bound for $F_i(t)$. There is no requirement that $a$ be observed.

On a bounded horizon the first crossing of
$\sum_{i\le j}F_i(t)-j\log(2\sqrt2)\ge x$ has $Q_t$-probability at most $e^{-x}$. Use the paid count for $j$, no charge for skipped steps. This follows by stopping the nonnegative exponential supermartingale. A fixed list with total count $m$ can also use the larger threshold $m\log(2\sqrt2)+x$ at every prefix. The event uses only the exterior values, so (6) costs $8\beta J_*$ in the log. An adaptive observation argument here requires the raw readout, with any invertible frame reconstructed from the observed data. A rule using hidden trial outcomes does not qualify.

For a **common ordinary event**, put
\[
 K_{b,\sigma}=32(\lfloor R/2\rfloor+1)^4\sum_j |a_j|,\qquad
 g=1+\left\lceil\sum_{b,\sigma} K_{b,\sigma}\right\rceil,\qquad
 N_* =4^n(g+1).
\]
The oscillation of $S$ is at most $K_{b,\sigma}$. Use nodes $k/g$, $0\le k\le g$. At any common raw prefix the conditional tilt densities at $t$ and the preceding node differ by a ratio at most $e$ in both directions, by division by the same-record mass and the oscillation estimate. Thus $F_i(t)\le e F_i(k/g)$, also when the conditional mean is zero. The order must agree, or be padded through a common order before applying this argument. With any $\gamma>0$, outside **one** ordinary event of probability at most $e^{-\gamma R}$ we have simultaneously at every prefix
\[
 \sum_{i\le j}F_i(t)
    \le e\left[j\log(2\sqrt2)+8\beta J_*+\gamma R+\log N_*\right].          \tag{8}
\]
Indeed use $x=8\beta J_*+\gamma R+\log N_*$ at the nodes and sum (6) over the $N_*$ possibilities. For prescribed finitely many separate record experiments add their log count, or split their error probabilities. The common event is for fixed placements. No limit of an uncountable union is taken.

For a fixed list at the physical cutoff $R=\lfloor\delta_{\rm phys}/(16a_m)\rfloor$, $\beta=(11/(6\pi^2))(\log R+(51/121)\log\log R)+O_{\delta_{\rm phys}}(1)$, the surface surcharge is $O(nR^3\log R)$ and $\log N_*=O_{n,c}(1+\log R)$. Thus the forward charge count on $O(nR^4)$ raw annular disclosures and the extra terms together are $O(nR^4)$, with leading constants fixed before the list and onset allowed to depend on it. At a single thin layer the displayed upper price still contains the logarithmic surcharge. One must pay (6) once for a full compatible run, or account for each separate use. This is an ordinary probability result even though the forecasts are tilted. It does not condition the prior on the complement of the exceptional event.

## 5. What transfers to a signed derivative

For the single fresh raw row use the three orthonormal unit-quaternion tangents at $q$, and let $J$ be the three derivatives of $2a\cdot q$. At every completion
\[
 |J|^2=4(|a|^2-(a\cdot q)^2)\le48\beta Y_i .
\]
Thus the actual derivative of the log predictive density $G_i(t)=E_{Q_t}[J\mid\mathcal H_i]$ satisfies $|G_i(t)|^2\le48\beta F_i(t)$ at the drawn child. This statement takes the child immediately after the fresh link with the earlier frame fixed. Differentiate the positive compact integral at that child. There is no derivative of an optimized order or of an outcome-dependent threshold. For the `site` statistic $X=(\lfloor R/2\rfloor+1)^4\sum_j a_j(E_{b_j}(x_j)-P E_{b_j}(0))$ the exact signed angular derivative after subtracting the log likelihood derivative is
\[
 C_i=\operatorname{Cov}_{P}(X,J\mid\mathcal H_i)+G_i(0)-G_i(1).
\]
The means in the covariance are the child means. Computing the site term by a centered numerator without differentiating the child divisor would lose this cancellation. With $V_i=\operatorname{Var}_P(X\mid\mathcal H_i)$, conditional Cauchy gives
\[
 |C_i|^2\le144\beta\big[(V_i+1)F_i(0)+F_i(1)\big].                        \tag{9}
\]
Likewise $\partial_tG_i(t)=\operatorname{Cov}_{Q_t}(S,J\mid\mathcal H_i)$. These are equalities for the normalized raw experiment with the charged link missing the source. Equation (8) applies to the nonnegative factors. The crude $V_i\le K_{b,\sigma}^2/4$ is far too expensive. Neither the values at the drawn child nor the positive factors alone bound the signed trial suprema.

For comparison, `SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md` (1)–(7) uses the different fixed-exterior interpolation $\nu_t\propto e^{(1-t)S+tD_y}\nu_{y_*}$. The global statistic is $X_t=D_y-S-E_t(D_y-S)$. At fixed parameters and exterior its empty raw prefix on $C_j$ is trivial. The further screen $H=C_{j+1}$ is used for projection estimates and is **not** part of that prefix. If additional random variables are present at the start, for the unmasked increments the sum of squared norms is exactly
$\|E[X_t\mid\mathcal F_m]-E[X_t\mid\mathcal F_0]\|_2^2$.
The missing initial square is $\|E[X_t\mid\mathcal F_0]\|_2^2$. This follows by orthogonality, and the same statement for the full derivative requires adding the two masks before squaring. The clean increment uses $E_-[X_t1_{\rm clean}(k_i-p_i)]/p_i$ with $p_i=E_-k_i$. Equation (8) uses a different tilt path and (9) does not control that scalar. It would be necessary to bound the conditional signed covariance with the angular row after the retained observations, or to control the regular projected variations as in `ObservationVariancesAtTheDrawnWilsonChildAndThePriceAtEveryTrial4D.md` (6)–(7). No fixed signed $O(n)$ bound, mass gap or continuum conclusion follows here.
