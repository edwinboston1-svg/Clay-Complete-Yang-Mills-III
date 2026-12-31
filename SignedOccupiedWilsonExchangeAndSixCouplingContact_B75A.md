# Signed occupation exchange with six couplings varied together

27 December 2026, b75a. Finite-volume SU(2) Wilson calculation.

The wider-strip exchange ceiling is **0.0099975**. I get a positive comparison kernel whose integrated mass times the coupling is at most **7/12**, uniformly in volume and coupling. A sufficient comparison of ordinary six-staple deficits at a common changed coupling has coefficient **0.013368**. A complete crossing would force a positive difference above **0.015139** somewhere. I do not prove the sufficient comparison or the absence of crossings.

The source conventions are those of [W §§1,3,6,7](../../DOCS/WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md). The exchange (8) discussed here is the occupied-moment test from the question. W's own equation (8) concerns a scalar response. The finite history test in §5 below uses [T §§1–3,6,8](../../DOCS/WILSON_TWO_REAL_TILTS_AND_THE_SIGNED_HISTORY_TEST_20261227_01A2B685.md) and [the later analysis of the bands](../../DOCS/WILSON_SIGNED_BANDS_BEYOND_THE_SHORT_HISTORIES_20261227_01A2B685.md).

## 1. Boxes, local rule and occupation

Fix one dyadic $M\ge2^{22}$, every integer $i\ge0$, $N=2^iM$ and
$$
 t_{-1}=.32957,\qquad t_i=\frac{11}{6\pi^2}
 (2+i\log2+\tfrac{51}{121}\log(2+i\log2)).
$$
Keep $N$ fixed as $t$ varies in $I=[l,u]\subset[t_{i-1},t_i]$. The bounds used below are $.32957\le l\le u\le .19\log N$, $w=u-l\le1/6$. For the logarithm bound put $y=2+i\log2$, use $\log y\le\log 20+(y-20)/20$ for small $y$ or maximize $(11/(6\pi^2)-.19)y+(11/(6\pi^2))(51/121)\log y$ at its stationary point below 19. Its value is below .24, while $.19(22\log2-2)>2$. The initial width is below .10. Subsequently the width is at most $(11/(6\pi^2))(\log2+(51/121)\log(1+\log2/2))<1/6$.

Let $H,F$ denote the raw partitions of periods $(N,2N,2N,2N)$ and $(2N)^4$. Use product probability Haar on positive links, one copy per plaquette of $\chi=2\operatorname{Re}$, $\mathcal S=\sum_p\chi(U_p)$, weight $\exp(t\mathcal S)$. Let $A=2\log H-\log F$, $\sigma=\sqrt{\exp(A/2)-1}$. Assume $.035\le A\le .10$ throughout $I$, so $\sigma>.13$. A complete upward crossing also has $A(l)=.035,A(u)=.10$.

For a marked positive link $e$, cyclically start each incident plaquette at that link, reversing the plaquette first if needed. Inversion preserves $\chi$. The inverse three-link returns $u_1,\ldots,u_6$ transform like $U_e$ at the two ends. Write $S=\sum u_j,\ r=|S|,\ T_e=2U_e\cdot S$, and
$$
 d_e=36-r^2=\sum_{a<b}|u_a-u_b|^2
 =\sum_{a<b}(2-\chi(u_a u_b^{-1})).
$$
Every dot product is within one field. No frame is compared between boxes.

For $X=H,F$ the occupied masses are
$$
 p^X_j=E_{X,t}\left[e^{-tT_e}\frac{(tT_e)^{2j}}{(2j)!}\right]
 =\frac{t^{2j}}{j!(j+1)!\,X}
 \int r^{2j} e^{t(\mathcal S-T_e)}\,dU_{\ne e}.
$$
The other links retain their joint interaction. For a Haar unit quaternion the first coordinate has density $2\sqrt{1-x^2}/\pi$. Its even moments start at 1 and have ratio $(2j+1)/(2j+4)$ by parts. This gives the equality including the factor $2^{2j}$. The conditional link normalizer is $b(2tr)=\sum_j(tr)^{2j}/[j!(j+1)!]$ for $b(v)=E e^{vX_0}$. In W notation this same function is written $b(tr)$ with trace in the exponent. The normalized exterior density includes it once. At $r=0$ only level zero survives. This is a bond integration with an exterior insertion. A general link-dependent insertion has its conditional covariance in addition.

Use $m=\lceil5\log N\rceil$, $k=m+1$, $p=p^H,q=p^F$. With the same positive direction in each box set
$$
 K_k(p,q)=\sum_{0\le b<a<k}(a-b)(p_a q_b-q_a p_b),\qquad
 B_m(I)=N^4\int_I\frac{\sum_{\mu=0}^3 K_k(p_\mu,q_\mu)}{4t\sigma}\,dt.
$$
Thus the raw product denominator is $HF$ throughout. The cutoff does not redefine either law. The desired upper bound is $B_m(I)\le .0099975$.

## 2. A quantitative comparison before taking signs apart

For any $p$ put $P(z)=\sum_{j<k}p_j z^j$, $J_P=zP'$, $R_P=\sum_{j<k}j(j+1)p_j z^j$, and use $Q$ for $q$. With $z=(s/t)^2$ this scales the six incident couplings together, keeping every other coupling at $t$. Then
$$
 K_k=J_P(1)Q(1)-P(1)J_Q(1)
 =\int_0^1 (R_P Q-P R_Q)\,dz. \tag{1}
$$
Indeed $[z(J_P Q-P J_Q)]'=R_P Q-P R_Q$. The two mixed terms cancel. The $+j$ contact is required and the lower endpoint vanishes. Equivalently $[a(a+1)-b(b+1)]/(a+b+1)=a-b$ in each integrated term. A common multiple of $zP,zQ$ can be subtracted from the two contacts.

Define $\mathcal K=\int_0^1 z P Q\,dz$, $b_k(p)=\sum_{j<k}p_j/(j+1)$. Positivity, $P(1),Q(1)\le1$ and $4/(a+b+2)\le1/(a+1)+1/(b+1)$ give
$$
 4\mathcal K\le b_k(p)+b_k(q).
$$
Here is the Wilson input. Write $x=tT_e,\ c=12t,\ c_j=x^{2j}/(2j)!$ and $v=\sum_{j<k}c_j/(j+1)$. Then $|x|c_j/(j+1)\le c_j+c_{j+1}$ by the factorial ratio and a square. Consequently $|x|v\le2\cosh x$, $v\le\cosh x$, and
$$
 c v+x\sinh x\le (2+c)\cosh x
$$
by $|x|\le c$. Integrate against $e^{-x}dX_t$. Flipping the single link by the center changes $x$ to $-x$ and preserves this deleted measure. The two hyperbolic integrals give $1$ and $E_{X,t}x$, respectively for $\cosh x$ and $x\sinh x$. At the **homogeneous** coupling the [periodic plaquette mean bound](Aperanton/ReflectionPlaneGaussianDominationAndBianchi4D.lean#L2885) gives $E_{X,t}t(2-\chi_p)\le2$ for each of the six faces. Each period is even and at least four. Thus
$$
 12t b_k(p)\le2+12t-E_{H,t}x\le14,\qquad
 t\mathcal K\le 7/12. \tag{2}
$$
This also holds at infinite cutoff by monotone convergence. No homogeneous estimate was applied to an inhomogeneous conditional law.

A sufficient **finite** hypothesis is $R_PQ-PR_Q\le t^2 z P Q\,.013368/N^4$ for all $t,z,\mu$ in the stated ranges. By (1) and (2),
$$
 B_m(I)\le \frac{.013368\cdot7}{12\cdot .13\cdot6}
 =.009997435897\ldots <.0099975 . \tag{3}
$$
The four directions cancel the 4, and one $t$ is canceled in (2). This is a stronger local hypothesis than the signed integral.

There is a version directly on ordinary modified Wilson ensembles. Write $P_\infty=Z_{H,e}(s)/H$, where $Z_{H,e}(s)$ integrates $\exp(t(\mathcal S-T_e)+sT_e)$, and likewise for $Q_\infty$. Shifting $j$ down by one in $R$ gives exactly
$$
 R_{P_\infty}Q_\infty-P_\infty R_{Q_\infty}
 =t^2 z P_\infty Q_\infty
   \big(E_{F,t;s}d_e-E_{H,t;s}d_e\big). \tag{4}
$$
The two laws on the right divide by their own $Z_{X,e}(s)$. In the finite polynomial the shift stops at $m-1$ rather than $m$. More explicitly with $dP$ denoting the same coefficient sum with $d_e$ inserted and $L_P$ the level-$m$ term with $r^2$ inserted, $R_P=t^2z(36P-dP-L_P)$. The determinant retains $P L_Q-L_P Q$. Directly using (4) and the complete signed cutoff estimate below avoids any last-level approximation. The series and their differentiated series converge uniformly on the compact $z$ interval by the factorial denominators. All signs in (4) are fixed by putting H first in the occupied determinant.

For real cuts let $L=K^{N/2}$, $J=K^{3N/2}$ using the symmetric temporal transfer with the time-link gauge average and half of each endpoint spatial weight. On the slab between $-N/4,N/4$ the endpoint densities are $L^2/H,LJ/F$, the common bridge divides by $L$, and $D=HJ/(FL)$ pointwise. For $W=\exp((s-t)T_e)$ the bracket in (4) equals
$$
 \frac{E_H[DWd_e]}{E_H[DW]}-\frac{E_H[Wd_e]}{E_H[W]} .
$$
This uses both cuts jointly. For bond integration $D$ is exterior, $W$ generally is not. The exact replacement of $W$ given the other links is $b(2sr)/b(2tr)$ in both numerator and denominator since $d_e$ is exterior. In particular one cannot use $D-1$ with an unchanged denominator after varying $s$.

## 3. Precision, obstruction and the remaining estimate

The deleted even mass and first moment are $1$ and $j_X=t E_{X,t}T_e/2$ by the same flip. For $j\ge k$, multiply each coefficient by $16^j$ to obtain the series at $4x$. Since $\cosh(4x)\le e^{36t}\cosh x$ and $(4x/2)\sinh(4x)\le24t e^{36t}\cosh x$, the mass and first moment lost are bounded by $\epsilon=e^{36t}/16^k$ and $24t\epsilon$. Also $j_X\le6t$. Both losses $j_H-J_P(1)Q(1),j_F-J_Q(1)P(1)$ are in $[0,30t\epsilon]$. Subtract them before taking absolute values. Since $\epsilon\le1/(16N^7)$ by $\log16>2.77$ and $36t\le6.84\log N$, the integrated cost is bounded by $15w/N^3<10^{-18}$.

Each plaquette occurs in four stars. Translation in each box, with $8N^4$ and $16N^4$ sites, gives $8N^4\sum_\mu(j_H-j_F)=t A'$. Hence for $G(a)=4\arctan\sqrt{e^{a/2}-1}$,
$$
 \left| B_m(I)-\frac{G(A(u))-G(A(l))}{32}\right|<10^{-18}. \tag{5}
$$
This uses $G'=1/\sigma$ without assuming monotonicity along $I$. A right endpoint at most .09 gives $B_m<.009907$. A complete crossing forces $B_m>.01132249$ because $G(.10)-G(.035)>.36232$. Thus even the **ordinary** signed difference in (4) must exceed $.015139/N^4$ somewhere on a complete crossing. Otherwise (2)–(4) would bound the complete integral by $.015139\cdot7/(12\cdot .13\cdot6)<.36232/32$. This is a conditional witness, not an example of a Wilson crossing.

One sufficient remaining estimate, weaker than the pointwise test in (3), is
$$
 \int_I\frac{N^4 t}{4\sigma}\sum_\mu\int_0^1 zP_\infty Q_\infty
 (E_{F,t;s}d_e-E_{H,t;s}d_e-.013368/N^4)\,dz\,dt\le 6.4\cdot 10^{-8}.
$$
Indeed add (3) and the cutoff cost. Neither translation nor local gauge invariance gives this estimate. In an exterior of the marked link, the six opposite parallel links in the staples are distinct. With the other side links identity one can choose those links to realize six aligned staples or three of each sign. The two deficits are 0 and 36. Both have open neighborhoods of positive Wilson exterior probability in either box at every finite coupling. This refutes a uniform comparison of arbitrary separate exterior samples. It says nothing about the sign of the averaged difference.

### The scalar normalization and signed tails

For clarity, in the coordinate convention $\mu=b'/b$ satisfies $\mu'=1-\mu^2-3\mu/v$ by integrating the derivative of $(1-x^2)^{3/2}e^{vx}$ between $-1$ and $1$. It has $\mu(v)=v/4+O(v^3)$ and $\mu'$ is a variance. For $v\ge0$ let $h(v)=\mu(v)+v\mu'(v)$. It is nonnegative and $h=v(1-\mu^2)-2\mu\le1$ up to 1. Above 1 the required lower barrier for $\mu$ is $(\sqrt{v^2-v+1}-1)/v$. At 1 the difference is positive. At equality the derivative of the difference times $v$ would be $1-(2v-1)/(2\sqrt{v^2-v+1})>0$, excluding a first zero. The same argument for $v/(v+4)$ uses a positive initial difference $v^2/16+O(v^3)$ and derivative $5v/(v+4)^2$ at equality.

Thus for $D_\kappa(r)=6\mu(6\kappa)-r\mu(\kappa r)$,
$$
 \frac{\kappa(36-r^2)}{12\kappa+8}\le(6-r)\mu(6\kappa)\le D_\kappa(r)
 =\int_r^6 h(\kappa s)\,ds\le6-r.
$$
Both bounds are zero at $r=6$, taking the upper quotient by continuity. At zero coupling the deficit is zero, with derivative $(36-r^2)/4$ in the coupling. At infinite coupling tilted Haar concentrates at $1$ by comparison of any two nested caps, so $D_\kappa(r)\to6-r$. This forces uniform Lipschitz constant one. W's deficit is $2D_{2t}$. For a finite signed radial measure $\eta$, Fubini gives $\int D_\kappa\,d\eta=D_\kappa(0)\eta([0,6])-\int_0^6h(\kappa s)\eta((s,6])\,ds$. In (4) the measures from the fully normalized modified laws have equal mass, and $d=36-r^2$ instead uses derivative $-2r$. In particular the bracket in (4) is $\int_0^6 2r\,[\Pr_{H,t;s}(r_e>r)-\Pr_{F,t;s}(r_e>r)]\,dr$. This retains all signs. For an arbitrary integrable link-dependent weight the measure of the conditional weight alone omits $-\operatorname{Cov}(W,S\cdot U_e\mid U_{\ne e})$ in the coordinate deficit. In (4) the varied coupling is absorbed into the conditional density, and the deficit inserted there is exterior.

## 4. Scope of the formal statements

[Occupation](Aperanton/OccupiedWilsonStarAndItsSignedExchange4D.lean) uses the all-link formula in §1. [Strip](Aperanton/SignedOccupiedExchangeOnTheWilsonCrossingStrip4D.lean) proves (5) and the endpoint inequalities. [Contact](Aperanton/WardExchangeWithTheStarCouplingVaried4D.lean) uses finite polynomial coefficients, proves (1)–(2) and the conditional ceiling, and forces a failed local test on any complete crossing. The Haar radial reading, (4), cut disintegration, schedule arithmetic and the history discussion here are paper arguments. The occupied cutoff differs from the marked character cutoff in W. For W (18), the complete integral equals half the normalized angular integral there. Twice $.0099975+10^{-18}$, with the rounding cost doubled as well, is below $.019996$. W then pays its own filter error once.

Specifically, for the wider strip keep each $1\le s_0\le N/16$ and condition outside the ball of positive link bases of sup radius $s_0$. The two projections retain alternating two-layer collars starting immediately outside it and redraw their complements under the short law. With $C=PQP,\ B=1-C,\ d_0=\lfloor(N/4-s_0-2)/4\rfloor,\ k_0=\lfloor d_0^2/(8\log N)\rfloor$, W applies $\mathbf1_{(0,8\log N/k_0)}(B)C^{k_0}$ to the centered predictor with marked cutoff $\lceil(8/5)\log N\rceil$. The final $\Pi$ conditions jointly on the cuts, multiplies by $L/\sqrt H$, projects onto the closed span of the positive spectral projectors of the one-step transfer in Hilbert–Schmidt space, then undoes that multiplication. The signed scalar is minus its pairing with $(D-1)/\sigma$. W (18) places the integral of this scalar times $N^4$ within $2\cdot10^{-6}w$ of the complete exchange divided by **six**. The requested occupied bound would therefore give $(.0099975+10^{-18})/6+2\cdot10^{-6}/6<1/600$. The argument uses the paper's filter estimate separately. The adjoint weight of this operation has not been pulled through a bond integral.

A uniform result on all candidate intervals on one base would rule out the first failed right endpoint by W §7, using the common-size initial bound and fixed-coupling mirror doublings. At step zero the common initial bound is $49/6250$. At subsequent steps the last endpoint below $.10$ gives the next left value at most $.035$ by the stronger mirror branch. Take the first arrival at $.10$ and the last preceding visit to $.035$. Inequality (5) excludes these two endpoints under the hypothesized ceiling. Two further doublings at each fixed right coupling would give $.035$ and $(32/5)(.035)^2=49/6250<1/80$. The hypotheses here leave that failure open. Even a cold schedule would need the independent thermodynamic and continuum passage, reconstruction with a nontrivial dense vacuum complement and the identified Yang–Mills theory described in W §7.

## 5. Separate finite histories and the angular swap

Use the smaller strip $[.001,1/80]$ and T's notation. On the short field $F^*=DH$ uses the short conditional filling outside the slab. For the prescribed record $\zeta$ of disjoint length-$N$ spatial wire products on both ends, $\ell=E_H[D\mid\zeta]$, $Y=D-\ell$. The other extension is $\ell H$ with the same $F^\zeta$ marginal. The signed density is always taken against $H$. Keep the collars $1+2j<\mathrm{dist}_\infty(0,\mathrm{base})\le 3+2j$ for even $j$ in $P$, odd $j$ in $Q$, with normalized short conditionals refreshing the complement. Put $C=PQP,B=1-C$. For $n=2r+2k+1$ set
$$
 F_{n,r}(\lambda)=\sum_{j=0}^{2r}\binom nj\lambda^j(1-\lambda)^{n-j},\qquad
 V=F_{n,r}(B)P Y .
$$
The history integrates $-E_H[V h]$ on each admissible $J$, where $h=\sum_{\mathrm{cube}}\chi/48$. The mean term vanishes because $Y$ is centered and the filters preserve constants. T's accepted preparations have $s_0=1/2$, $f=h-E_Hh$, densities $q_\pm=a_{s_0}(f)e^{\pm s_0 f}/A_{s_0}$ with $a_s(f)=sf/\sinh(sf)$ and $A_s=E_H[s f\coth(sf)]$. Their difference times $A_{s_0}/(2s_0)$ is exactly $f$ before filtering. This keeps the acceptance normalization inside the integral. It is legitimate to transfer the filter to $Y$ by self-adjointness and commutation with $P$.

For each of the 32 positive cube edges let $T_e^-,T_e^+$ here denote respectively the three outside and three inside incident traces summed. Then
$$
 h=\sum_e T_e/384 + T,\qquad T=\sum_e (T_e^+-T_e^-)/384,\qquad |T|\le1 .
$$
The adjoint weight $V$ is in the range of $P$, so the link at each such edge is exterior to the weight. Conditional integration of the difference gives $2\mu(2tr)S\cdot(S_+-S_-)/r$ using the coordinate convention of §1, with value zero at $r=0$. The radial ratio alone is insufficient. Reflection through the bond in the three transverse coordinates fixes its endpoints and interchanges the two triples. Write $\tau_e$ for this action on the field with reversed links inverted. Haar and the Wilson action are preserved. The contribution of this edge to the angular pairing is exactly
$$
 -\frac{1}{768}E_H[(V-V\circ\tau_e)(T_e^+-T_e^-)] .
$$
This is the difference of the swap defects for $F^*$ and $\ell H$ after applying the same filter. The reflection fails to preserve the mask. At the origin a reflected positive transverse link of base 3 becomes a positive link of base $-4$. More generally, a signed coordinate permutation exchanging the triples while fixing the edge setwise must reverse at least one transverse axis, since the three inward signs change product. In that output axis the two corresponding cube coordinates agree at 0 or at 1. Base 3 in the first case or $-3$ in the second goes to radius 4 after positive reorientation. Other coordinates can be kept within radius one. Temporal reflections through time 1 also move the cuts. Preservation of the wire record or the prepared cube does not follow.

There is quantitative cancellation of the **sum** for short histories. Each inside face and its outside neighbor have equal mean in each physical box by translation. Thus $E_H[(D-1)T]=0$. By the propagation argument of the bands paper (2), $E_H[(D-1)C^jPT]=0$ through $d=N/16-1$. The initial support has radius at most two, with bases at radius two already retained by $P$. The free inner component touches only the first retained collar, so $3+4j$ is still a valid radius bound. The wire remainder against any contraction here costs at most $4N^{-990}$ by [the short-law wire inequality](../../DOCS/WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L57).

For any order the resulting absolute angular integral is at most
$$
 |J|\left(4N^{-990}+.08\min\{1,(2n/d)e^{-d^2/(2n)}\}\right),
$$
with the second term zero for $n\le d$. Indeed truncate the cosine series of $F_{n,r}((1-\cos\theta)/2)$ at degree $d$. On shifting by $i\rho$ its modulus is bounded by $(|\sin(\theta/2+i\rho/2)|^2+|\cos(\theta/2+i\rho/2)|^2)^n=\cosh^n\rho\le e^{n\rho^2/2}$. Shifting each Fourier coefficient optimally bounds it by $e^{-j^2/(2n)}$, and the Gaussian integral bounds the omitted two tails. The retained polynomial pairs to zero with the joined charge. This estimate does not pay the worst order in T (32). Still required for every allowed pair at $n_*$ from T (23),(25) with $\eta=10^{-15}$ is the maximum over all admissible intervals of the entire signed integral, at most $.013p_{r,k}+7.399\cdot10^{-12}(2r+1)(2r+2)/[(n_*+1)(n_*+2)]$. No averaging of histories or geometric erasure of their swap defects is justified.
