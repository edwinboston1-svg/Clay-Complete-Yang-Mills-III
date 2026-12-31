# Signed occupation, Wilson time limits and the one-lag test

The two calculations meet at a cold box. The [first interval](Aperanton/CommonWilsonSeedAndColdDoublings4D.lean) supplies such a box unconditionally. On the full two-loop sequence the signed test remains open.

## One base and one step

Use the normalization of [the signed occupation note](SignedOccupiedWilsonExchangeAndSixCouplingContact_B75A.md) and [the Ward paper](../../DOCS/WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md). Fix $M=2^{22+j}$ once. At height $i$ put $N=2^iM$, $c=11/(6\pi^2)$ and
\[
 t_{-1}=0.32957,\qquad
 t_i=c(2+i\log 2+(51/121)\log(2+i\log 2)).
\]
The entire step has width at most $0.157$, and $t_i\le0.19\log N$. The first follows from $0.185\le c\le0.186$, $\log 2<0.694$ and $\log(1+v)\le v$ with $v=\log 2/(2+i\log 2)$. For the second use the tangent bound for $\log$ at 32.

Use $H=Z(N,2N,2N,2N)$, $F=Z(2N,2N,2N,2N)$, $A=2\log H-\log F$. The density for either box is $e^{t\mathcal S}/Z$ on product probability Haar of positive links, with one $\chi=2\operatorname{Re}$ per plaquette. At the central positive link in direction $\mu$, start each incident face at that link, inverting the face if needed. The six traces sum to $T_e=2X\cdot S_e$ with the inverse returns in the local frame. The two boxes have separate integration variables and normalizers.

For $X=H,F$ let $p_{X,a}=E_{X,t}[e^{-tT_e}(tT_e)^{2a}/(2a)!]$. The insertion includes the link, and the flip and integrated identities in [the star module](Aperanton/OccupiedWilsonStarAndItsSignedExchange4D.lean) keep it there. Write $P,Q$ for the short and long generating polynomials up to and including $\lceil5\log N\rceil$. Let $R_P$ multiply each coefficient by $a(a+1)$, including the top one, and likewise for $R_Q$. At the common $z=(s/t)^2$ use
\[
 D_\mu=R_PQ-PR_Q,\qquad B_\mu=zPQ.
\]
Each $z$ integral of $D_\mu$ is the finite signed exchange in that direction. On the retained slab the complete changed laws would compare $E_H[DWd]/E_H[DW]$ and $E_H[Wd]/E_H[W]$, with $D=HJ/(FL)$ on the two endpoints, the joint bridge divided by $L$, $W=e^{(s-t)T_e}$ and $d=36-|S_e|^2$. Here $L=K^{N/2}$ and $J=K^{3N/2}$ in the kernel notation of the Ward paper. The Lean polynomial comparison uses the full boxes directly. It requires no factorization across cuts, gauge choice or common link between boxes.

### A larger signed contact budget

[The directional comparison](Aperanton/DirectionalCancellationOfTheWilsonContactOnOneStep4D.lean) is sufficient on the strip $0.035\le A\le0.10$ if, at each $t$, there exists $\delta\ge0$ such that
\[
 \delta\min(t/2,7/12)\le 7/640,\qquad
 \sum_\mu D_\mu(z)\le {t^2\delta\over N^4}\sum_\mu B_\mu(z)
 \quad(0\le z\le1).
\]
This allows $\delta=0.01875$ throughout, or $\delta=7/(320t)$ for $t\le7/6$. It permits opposite signs across directions. The weight integrates to at most $1/2$ by the two mass bounds, and to at most $7/(12t)$ by the Wilson kernel estimate. The complete signed moment identity has multiplier $8N^4/t$. Each omitted signed row costs at most $30t/(16N^7)$. Consequently
\[
 A'(t)\le32\delta\min(t/2,7/12)+60/N^3\le0.350001.
\]
Thus from $A(l)=0.035$ the change over at most $0.157$ is at most $0.054950157$. Since $A(u)\le0.09$, the previously proved angular comparison with the signed cutoff retained gives
\[
 \int_l^u {N^4\sum_\mu\int_0^1D_\mu(z)\,dz\over
 4t\sqrt{\exp(A(t)/2)-1}}\,dt <0.009907<0.0099975.
\]
This is the wider-strip test (8). The separate worst-history test (11) is unused.

[The schedule proof](Aperanton/PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D.lean) selects the first upper hit and the last preceding lower hit. A complete crossing costs more than $0.01132249$. The signed estimate on these candidates excludes all first hits. The initial estimate is uniform at $N=512$ and its dyadic multiples. Each step ending strictly below $0.10$ gives at most $0.035$ at the doubled size. Two doublings give $A(4N)\le49/6250$, hence a cold schedule of base $4M$ with the defining carrier, intercept $2c$ and zero correction. The conclusion includes the signed windows of the raw totals. No proof of the displayed joint contact condition or of (8) on all candidates is supplied.

### Using the concurrent torus estimate

Let $T(t)$ be the upper bound on $A(t)$ given by [the three nested twist averages](Aperanton/DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D.lean), with twice the log of the half-box bound minus $\log F$. It suffices to check the constant contact comparison only where
\[
 T(t)+0.350001(t_i-t)>0.09 .
\]
Indeed $A(t)+0.350001(t_i-t)$ starts below $0.09$ at $l$ and ends above it at any complete hit. After its last contact with $0.09$, the mean value theorem supplies an interior point with $A'>0.350001$. At this same point the twist inequality above is strict and the joint contact comparison fails. This is the theorem `simultaneous_failure`. It permits switching between the two estimates within a step.

## Exact transfer at fixed spacing

[The Gram limit](Aperanton/WilsonGramVacuumAndTheExactExcitedTrace4D.lean) and [spatial interpolation](Aperanton/ExactWilsonTemporalTraceBetweenDyadicBoxes4D.lean) implement the trace argument of [the transfer note, §§4.2–4.3](../../DOCS/WILSON_TRANSFER_FROM_PERIODIC_TRACES_TO_PHYSICAL_ENERGY_2026-12-27_C51D01_6F42.md) using the polynomial transfer matrices. At fixed spatial extents $S$, write $f=\inf_{n\ge1}n^{-1}\log Z(n;S)$. For the cutoff partition $P_k(n)$ let $a_k(n)=n^{-1}\log P_k(n)$. Its largest Gram eigenvalue satisfies
\[
 2a_k(2n)-a_k(n)\le\log\lambda_{0,k}\le a_k(n).
\]
Indeed the normalized power sums are at least one and decrease on doubling. At fixed $n$, $a_k(n)$ tends to $n^{-1}\log Z(n;S)+6(\prod S_j)\beta(d+1)$. The two sides then approach the same shifted $f$ for large $n$. The shift cancels exactly in the normalized power sum, whose excited part converges to
\[
 R_n=Z(n;S)e^{-nf}-1.
\]
For $p\ge n$ the finite power comparison passes to $R_p\le R_n^{p/n}$. With $\eta=e^{D_n}-1$ for the time defect, $(1+R_n)^2=(1+\eta)(1+R_{2n})$ and $R_{2n}\le R_n^2$, $R_n\le\eta$ imply $2R_n\le\eta(1+\eta^2)$.

Use any $A(B)\le1/80$, $0<q<1$ and $(32/5)A(B)\le q$. For a spatial cube of side $2H$, $H\ge B$, keep time $L=2^k B\le H<2L$ fixed through all three side changes. For $x\le3/50$ the step costs at most $2(x+(e^x-1)^2)\le(43/20)x$. All three inputs qualify and the final defect is at most $10 A(L)\le1/8$. The half-factor gives
\[
 R_L\le6 A(L)\le(15/16)q^{2^k}<q^{2^k}.
\]
Hence all sufficiently large cutoffs at this fixed slice have a single vacuum and every other eigenvalue ratio has $B$th power strictly below $q$. One cutoff threshold works for every $p\ge H$ and the exact excited trace also satisfies $R_p\le q^{p/B}$.

## A common vacuum and the long return limit

[The common-vacuum proof](Aperanton/CommonVacuumForAllPeriodsOfAWilsonSlab4D.lean) and [the limit proof](Aperanton/WilsonSlabLimitAndOneLagOnTheSignedSchedule4D.lean) treat any finite real combination of reflected Wilson slab monomials of the same width $w+1$. Let $W(g,b)$ be the reflected connected correlation on the torus of time period $2(w+1)+g+b$ with forward gap $g$ and return gap $b$. The subtracted mean uses this very period. Put $C=\sum_i |a_i|\operatorname{slabC}_i$.

For one large Gram cutoff, choose the vacuum before both gaps. The normalized vacuum column with the vacuum entry removed gives one nonnegative $V_k(g)$ with $V_k(g+h)\le q^{h/B}V_k(g)$. The connected two-block estimate controls the difference from this column divided by the normalized partition. If $r=q^{(b+1)/B}$ and $b+1\ge H$, the three excited traces in that estimate are at most $r$. Thus $r+2r+2r+r^2\le6r$. Removing the remaining denominator costs at most another $r$ by the column square bound. The total is $7C^2 r$.

Compare any two periods through the same $V_k(g)$ and then take the cutoff limit. This proves a Cauchy estimate for the exact $W(g,b)$, so the limit $V(g)$ exists as $b\to\infty$ and
\[
 |W(g,b)-V(g)|\le7C^2q^{(b+1)/B},\qquad
 0\le V(g+h)\le q^{h/B}V(g).
\]
The error estimate needs $b+1\ge H$. The limit inequality holds for all natural $g,h$. At $0\le\beta\le0.32957$ this holds **unconditionally** for $B=512$, $q=(28/125)^2$ on every spatial cube of even side at least 1024. The lattice rate is $\log(125/28)/256$.

On the signed schedule use $B=4N$ and the same $q$. With spacing $\ell/N$, the rate is $\log(125/28)/(2\ell)$. The return-time limit comes first, so this argument needs no common bound on the word envelopes across rows. A diagonal limit with growing words would require a separate error estimate.

The conditional OS theorem assumes a Euclidean family satisfying the stated axioms and a common physical lag $\tau>0$. For each positive-time separated generator, its centered reflected correlations at $\tau$ and $2\tau$ must be matched by **one** sequence of Wilson rows at diverging heights, whose increment has physical length tending to $\tau$. This is a two-number matching condition. It alone does not identify a continuum Yang–Mills field. The [one-lag theorem](Aperanton/OneTimeWilsonContractionAndThePhysicalSizeOfColdBoxes4D.lean) then propagates the contraction to the OS Hilbert space. Construction, physical identification and nontriviality of the limiting family remain independent obligations.
