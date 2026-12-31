# First crossings and rough parts of a joint Wilson prediction

27 December 2026. Continue [One angular integral §§1–3, 6](OneAngularIntegralAndTheOptimalPairCorrectionAtAWilsonTrial4D.md) at fed776e0ae. Keep its physical regime, trial, signed insertions, head constants, deterministic weights, polynomial convention and ordinary periodic probability. In this note all estimates are finite. I bound the highly rough part of a sufficient expectation at an exponential rate, including its tilted weight. The remaining expectation on its complement is open.

## 1. Raw records

Fix a seed for the auxiliary randomness independent of the field. For the complete field $u$ let $s_i(u)$ be the set of raw links disclosed up to stage $i$. It is measurable, increasing by inclusion and satisfies
$$
 v|_{s_i(u)}=u|_{s_i(u)} \ \Longrightarrow\ s_i(v)=s_i(u).
$$
Indeed a predictable choice of a fresh link, a change by the current invariant frame, an invertible disclosure, a solve from known values and a stopping decision from known values preserve this property by induction. Include the preliminary paths and all unpriced observations and freeze after the stop. The displayed hypothesis is needed for this argument. If an item observes more than the disclosed coordinates, the raw rule must be checked again.

In this section let $w$ be the full Wilson density before normalization, $\pi$ product Haar, $w_0=\int w\,d\pi$. For fixed $s$ put
$$
 P_s f(u)=\int (wf)(u_s v_{s^c})\,d\pi(v).
$$
For every measurable $s$-cylinder $D$,
$$
 \int_D P_s f\,d\pi=\int_D wf\,d\pi.
$$
Multiply $u$ on the right by the field equal to one on $s$ and to $v$ elsewhere, average and use Haar invariance twice. This also proves the forecast identity against bounded functions of the record, by testing on cylinders for each value of $s$. In particular $P_s 1$ is the actual incoming mass with all its held factors.

For continuous nonnegative $Z$ and $b>0$, partition first crossings of $P_{s_i} Z/P_{s_i}1\ge b$ by $(i,s_i)$. Each piece is an $s_i$-cylinder, since the earlier decisions and values persist when the undisclosed links change. On each piece the integral of $wZ$ dominates $b$ times the integral of $w$. Sum over the disjoint pieces and divide by $w_0$. This proves probability at most $E_0 Z/b$ directly, including for incomplete records. For jointly measurable decisions integrate the same estimate over the seed. There is no sum of bounds over links, times or signs. Hereafter $Z$ is precisely the signed terminal maximum of One angular integral §3 and $b=\tau^2 e^{-24\beta}$.

## 2. A positive weight for the preceding boxes

Use the joint two-layer belt $Y$ at $r=\lfloor3R/4\rfloor$ and its **ordinary joint** marginal $\lambda$. The internal regions are disjoint with no face joining them, since the center distance is at least $16R/3$ in lattice units. Given $Y$, the Wilson fillings of the interiors factor by the face decomposition. Thus, for either head at each position and each sign $s$, put
$$
 v_i^s=E_0[T_i^s\mid Y]/t_i^s,\qquad
 m_i=E_0[X_i^+\mid Y]-E_0 X_i^+ .
$$
Use any deterministic $t_i^s>0$, for example $E_0 T_i^s$. Each variable reads only its own belt. Write $V_\sigma=\prod_i v_i^{\sigma_i}$. Then the two inputs to the maximum are
$$
 U_\sigma=V_\sigma/E_\lambda V_\sigma-1,\qquad
 H_\sigma=\sum_i\sigma_i m_i-U_\sigma.
$$
In particular the joint normalizer stays in the calculation. Neither independence of the belts nor unit mean for a factor under a reweighted law is used.

Take $n>0$, $0<\tau\le1/32$, $\eta=\tau/(64n)$. In the given order define
$$
 Q_i=\prod_{j<i}\max(1,v_j^+,v_j^-),\quad
 d\lambda_i=Q_i\,d\lambda/E_\lambda Q_i,\quad
 D_i=\max_{s=\pm} (|\sqrt{v_i^s}-1|-\eta)_+,\quad
 A_i=(|m_i|-\eta)_+ .
$$
This weight prices even a choice of earlier signs depending on the retained links. Only $Q_i$ appears, with first powers of earlier likelihoods. Define
$$
 B=\sum_i E_{\lambda_i}D_i^2,\qquad A=\sum_i E_\lambda A_i^2.
$$
Then
$$
 nB\le\tau^2/128^2\quad\Longrightarrow\quad
 E_0 Z\le384nB+4nA .                                               \tag{1}
$$

Indeed $\sqrt{E Q_{i+1}/E Q_i}\le1+\eta+\sqrt{E_{\lambda_i}D_i^2}$ by the triangle inequality. Consequently $E Q_i\le\exp(2n\eta+2\sqrt{nB})\le2$. For every partial sign choice let $F_i$ be its square root product through $i$, $F_0=1$. Then
$$
 |F_i-1|\le(1+\eta)|F_{i-1}-1|+\eta+\sqrt{Q_i} D_i .
$$
Iterating gives $|F_n-1|\le\tau/32+D$ simultaneously with
$D=2\sum_i\sqrt{Q_i}D_i$ and $E D^2\le8nB$. Here $(1+\eta)^n-1\le2n\eta$. By the reverse triangle inequality $|\sqrt{E V_\sigma}-1|\le\tau/16$. Therefore
$$
 |\sqrt{1+U_\sigma}-1|\le \tau/8+2D,\qquad
 |H_\sigma+U_\sigma|\le\tau/64+\sum_i A_i.
$$
Write $M=H+U$. The original numerator is $2U^2-2MU+M^2$. After forming it, its quotient by $2+U$ is bounded by
$3U^2/(2+U)+2M^2\le6(\sqrt{1+U}-1)^2+2M^2$.
This gives $Z\le48D^2+4n\sum_i A_i^2$ and proves (1). In particular the dependence on earlier wall values is integrated before taking any norm. A marginal second moment under $\lambda$ in place of $\lambda_i$ for $D_i$ would omit that cost.

## 3. A class of tails paid under both laws

Fix deficit threshold $1$, and use $\ell\ge2,C_1$ from [root 2927](Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L419), increasing the enclosing radius if needed. A rough face has $2-\chi(U_p)\ge1$. In belt $i$ take all positive faces whose four raw links are read there. There are at most $C R^3$ by the difference of the two fourth powers for the base counts, times six. Join two distinct faces in a graph if their base distance is at most $2\ell+4$ in the torus maximum norm. Put $J=6(4\ell+9)^4$, bounding the closed neighborhood size. Fix $0<\rho\le1$. Call $B_i$ either of the following occurrences, taking their union.

* There are at least $K=\lceil R^{3-1/32}\rceil$ rough faces.
* A connected set of at least $L_0=\lceil R/\log R\rceil$ faces has at least fraction $\rho$ rough.

The following three types of probability give $B_i$ mass at most
$$
 p_R=\exp[-K\log R/(160J)]+\exp[-\rho R/(100J)]                  \tag{2}
$$
eventually. They are $\lambda$, $\lambda_i$, and $v_i^s\lambda_i/E_{\lambda_i}v_i^s$ for either sign. For the last one lift to the **full** Wilson density multiplied by $Q_i T_i^s$ and divide by $E_0[Q_i T_i^s]$ in ordinary probability notation. This gives exactly the stated marginal by conditional integration. The other lifts use multipliers $1,Q_i$. In particular there is no estimate of the relative density by a bound on the bulk exponential.

For any selected face its ball of raw links in root 2927 stays clear of the core of $T_i^s$ and every earlier belt, eventually. The periods exceed $2\ell$. Take the decidable set of free links to be BallLink at radius $\ell$ (base offsets from $-\ell$ through $\ell-1$ longitudinally and strictly between $-\ell$ and $\ell$ transversely), the auxiliary period equal to the fine period and the auxiliary field identically one. This contains the required ball and all four links of the tested face. The auxiliary link kernel with zero parameters in the root is constant. Condition on every link off that ball. The extra multiplier is continuous, positive and fixed, so the oscillation parameter is zero. The exterior may contain any outcomes of other selected faces with disjoint closed neighborhoods of links. In particular a graph independent set of $k$ faces is simultaneously rough with probability at most
$(C_1 e^{-\beta/4})^k\le R^{-k/24}$ by successive conditioning. The last inequality uses $11/(24\pi^2)>1/24$. No independence of face events is asserted.

Greedy deletion from $K$ rough faces gives at least $k=\lceil K/J\rceil$ graph independent faces. The union cost is at most
$(e C R^3/k)^kR^{-k/24}\le R^{-k/160}$ eventually. For a connected set of size $l$ there is a spanning tree traversal of length $2(l-1)$, so at most $C R^3 J^{2l}$ sets suffice. Enumerate at most $2^l$ marked subsets and select a graph independent subset of at least $\rho l/J$ among the marks. The resulting sum is bounded by
$C R^3\sum_{l\ge L_0}(2J^2R^{-\rho/(24J)})^l\le e^{-\rho R/(100J)}$ eventually. These counts are uniform in the placement. The graph degree and the rate precede the tuple.

## 4. Absorbing the normalizers and summing the prices

Write $B_g=\sum_i E_{\lambda_i}[1_{B_i^c}D_i^2]$, $A_g=\sum_i E_\lambda[1_{B_i^c}A_i^2]$. The tilted normalization in (2) matters. In fact
$$
 E_{\lambda_i}[1_{B_i} D_i^2]\le
 p_R(1+E_{\lambda_i}v_i^++E_{\lambda_i}v_i^-)
 \le p_R(7+4E_{\lambda_i}D_i^2).
$$
Here $D_i^2\le1+v_i^++v_i^-$ and $v_i^s\le2(1+\eta)^2+2D_i^2$. This absorbs even a possible large change in mean under the earlier weight. In particular
$$
 B\le 2 B_g+14 n p_R,\qquad A\le A_g+n A_X^2 p_R                 \tag{3}
$$
eventually. No rough-belt event has been added to the exceptional histories. Its contribution is priced inside the original expectation.

For a desired $\gamma>0$ one may replace $L_0$ by $\lceil gR/\log R\rceil$ with $g\ge1$ fixed so $\rho g/(100J)>2\gamma$. The same proof multiplies the second exponent in (2) by $g$. Use $a=\min(1,\sqrt{C_{\rm tar}})$ and $\tau=a/(2^{18}\beta R^2)$. It would now suffice to prove
$$
 n(B_g+A_g)\le C_{n,h,\delta}\,\tau^2 e^{-24\beta-\gamma R}.      \tag{4}
$$
Indeed $A_X=O_{n,h}(R^5)$ and $\beta=O_\delta(\log R)$, so (3) gives the onset of (1) and the rough term
$$
 \frac{e^{24\beta}}{\tau^2}\,(5376+4A_X^2)n^2p_R
$$
is at most $e^{-\gamma R}$ eventually. The remaining contribution to the one ordinary event is at most $768 C_{n,h,\delta}e^{-\gamma R}$ by (1). The site test in (4) is only under the ordinary law. The likelihood test retains the actual joint dependence via $\lambda_i$. Equation (4) on the complement is **unproved**. Bounds on the number of rough faces give no such estimate on a scalar transmitted through an otherwise regular belt.

For clarity, on the success set of §1 the actual trial probability is $w_z/a_z$ and the other is $w_z T/b_z$, with incoming normalizations $A_0,B_0$ as in One angular integral. The prediction of $T$ is divided by its full periodic mean in $Z$ and by $b_z/a_z$ in the child likelihood. The corresponding incoming divisor is $B_0/A_0$. These changes give the two true squared bounds $3(96\beta\tau)^2$ by that paper's (2)–(3) and following calculation. At the polynomial tolerance of CG418 (13), Young with parameter one gives a common price
$$
 K_*=6(96\beta\tau)^2+2R^{-32}.
$$
Explicitly $\operatorname{Gram}_\phi(J_L)$ and
$\operatorname{Gram}_\phi(J_G)+\operatorname{Gram}_\phi(J_L)-2\operatorname{Mixed}_\phi(J_G,J_L)$
are each bounded by $K_* \int\phi^2\widetilde H^2 dz$ with the original common argument, numerator convention and test degree. This includes a null square. Use the exact $\omega_i,\omega_i^2$ from §6 of that paper, all residual supports and all shells. For $R^{-28}\le(a/2^{12})^2$,
$$
 \sum_i(\omega_i+\omega_i^2)K_*
 \le 4608n[6(96a/2^{18})^2+2(a/2^{12})^2]\le a^2n/64 .
$$
No supremum over trials or over test polynomials precedes formation of the signed difference. The separate moving-cut corrections and deletion event of One angular integral §6 are unchanged. The argument does not prove (4), the required probability for CG418 (51), or a continuum conclusion.
