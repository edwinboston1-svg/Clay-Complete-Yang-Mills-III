# Signed Wilson bands beyond the short histories

**27 December 2026 · III · 01A2B685 · Paper proof on finite rectangular tori**

I continue [the finite test, equation (32)](WILSON_TWO_REAL_TILTS_AND_THE_SIGNED_HISTORY_TEST_20261227_01A2B685.md#L475), denoted by T, commit `3c12c98f81f30c612fba99abf971abf8e3eaceb9`. I checked the sources at `e52c5043954141dd81c97f732ff11495b869782e`. I use [the preceding slow-cutoff calculation](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md), denoted by R.

**The uniform inequality T (32) is open.** There is a larger range on which I prove its numerical budget, and there are two obstructions to natural ways to extend that proof.

* The two delayed readings carry a low-frequency endpoint term. Their **residual** has one increment on each side. Their successive dyadic differences also have both increments. Section 2 gives the exact identities, including the last time, with a stronger grid-wire estimate.
* At the minimum side, every odd order through **601774263** satisfies the signed numerical test for both orientations on all admissible intervals. The case $r=0$ extends through **1145374059**. Section 3 proves the bounds for all steps.
* At the much larger order in T (32), a block gauge integral improves the small-end cutoff (§1.3). Section 5.1 proves a signed budget for broad bands with tapered edges. The difference of a sharp reading from its local average is still needed.
* A budget proportional to the second-moment width of every adjacent band already fails on any admissible rise of $.006346$ with the proposed coefficient. This takes less than the full $.0115$ crossing. Moreover, a local budget proportional also to coupling length forces almost no motion at all. Section 6 proves the two quantitative implications. The latter uses the actual Wilson conditional spectrum at a coupling, its finite rank on the low interval and the calibrated resolution of the history test.

No existence of a strip with a specified rise is assumed in the unconditional estimates. A failure of a stronger local test need not be a failure of the cumulative test.

## 1. What the finite test measures

Fix $M=2^j,\ j\ge22$ and take every rung $i\ge0$ on this base. At fixed $N=2^iM$ let
$$
 c=\frac{11}{6\pi^2},\qquad p=\frac{51}{121},\qquad
 t_{-1}=.32957,\qquad t_i=c(2+i\log2+p\log(2+i\log2)).
$$
Use $J=[l,u]\subseteq[t_{i-1},t_i]$, $w=u-l<.153$, $U_*=t_i$. All integrals below keep the size fixed while $t$ varies. With probability Haar and $e^{t\chi}$ on every positive plaquette, $\chi=2\operatorname{Re}$ on the unit quaternions, use the raw partitions $H,F$ at periods $(N,2N,2N,2N)$ and $(2N,2N,2N,2N)$. The interval is admissible when
$$
 1/1000\le A(t)=\log(H^2/F)\le 1/80\quad(t\in J).
$$
Points give zero. Reversals inside are allowed. The [mirror reduction](WILSON_FIRST_CROSSING_STRIP_AND_SIGNED_COLLAR_SPECTRUM_20261227_01A2B685.md#L15) uses the preceding success at half the side and the same left coupling, or the seed at the initial step. It forces a complete upward crossing before a first failed endpoint. It does not force a failed endpoint from a hit. Here the [general schedule](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125) has intercept $2c$ and identically zero correction. At step zero reuse the [centered estimate inside 2882](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1542) at $.32957$ with the [side-two estimate inside 2851](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L135). This gives $A(.32957,2)\le.1549$ before passing to the existential cold coupling, with $(32/5)\cdot.1549<124/125$. The [doubling inequality](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L922) gives at side $s=M/2$ at most $(5/32)(124/125)^{s/2}<1/80$. At later first failures use the preceding success at $N/2$ instead. A final doubling gives $(32/5)(1/80)^2=1/1000$ at the left coupling. Take the last visit to the lower level before the first hit of the upper one. No coupling or side is reselected inside that interval.

For the raw symmetric transfer $K$ with both half spatial weights, set $L=K^{N/2},L'=K^{3N/2}$. Use the full spatial fields $X,X'$ at $-N/4,N/4$ and the slab through zero. The [two normalizers and endpoint densities](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L79) are
$$
 H=\operatorname{Tr}K^N,\quad F=\operatorname{Tr}K^{2N},\qquad
 L(X,X')^2/H,\quad L(X,X')L'(X,X')/F .
$$
The common bridge divides its step product by $L(X,X')$. The likelihood is $D=HL'/(FL)$ pointwise. On the entire short field $F^*=DH$ uses the long slab marginal and the short conditional filling on the remaining bridge. Here and below use the same subscripts for the normalized probabilities. Keep exactly the fixed straight spatial wire products $Z$ on both cuts, length $N$, disjoint links, at most $6(2N)^3$ products, including the coarse grid and its loops. Define
$$
 \ell=\mathbb E_H[D\mid Z],\quad Y=D-\ell,\quad Y_0=D-1,\quad Y_V=\ell-1 .
$$
For the forgotten reading compare $F^*$ with $\ell H$ over the common long marginal $F^Z$ using conditional ratio $D/\ell$. Do not give either continuation a second initial factor $D$.

Use the [24-face cube](../LEAN/aperanton/Aperanton/ContinuumO4Restoration4D.lean#L644) $h=\sum\chi_p/48$, $f=h-\mathbb E_Hh$. Put $U=\mathbb E_H[Yh], V=\mathbb E_H[Y_Vh]$. Every plaquette occurs in four translates, so the physical score on each torus is $12\sum_x h_x$. The derivative of the [log ratio](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L64) is $-192N^4(U+V)$ by the two volumes. For the [two real preparations of T](WILSON_TWO_REAL_TILTS_AND_THE_SIGNED_HISTORY_TEST_20261227_01A2B685.md#L79), keep $s=1/2$,
$$
 Z_\pm=\mathbb E_H e^{\pm sf},\quad a_s(f)=sf/\sinh(sf),\quad
 A_s=\mathbb E_H[sf\coth(sf)],\qquad q_\pm=a_s(f)e^{\pm sf}/A_s .
$$
Use continuous values at zero. On the two tilted laws $e^{\pm sf}/Z_\pm$, the acceptance fractions are $A_s/Z_\pm\ge1/\sinh(1)>.85$. The even and odd parts give $A_s(q_+-q_-)/(2s)=f$ exactly since $\mathbb E_H f=0$. This is a local shift $\pm1/96$ per cell face followed by the same acceptance rule, with $A_s$ inside the $t$ integral.

Let $P,Q$ keep the even and odd collars $1+2j<r\le1+2j+2$ of periodic sup radius of the link base, respectively, using the original normalized short conditional densities. See [the mask](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L173) and [the cycle](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L762), adapted on paper to the rectangle. Set
$$
 C=PQP,\quad B=I-C,\quad S=Pf,\quad E_z={\bf1}_{[0,z]}(B),\qquad
 d=N/16-1,\quad \beta=(3072\log N/N)^2<.000125 .
$$
Here $C$ is a positive reversible Markov contraction. Equality of the two projection norms at a fixed vector forces measurability on disjoint retained sets. Equivalence with Haar implies it is constant. For $R=Y,Y_0,Y_V$ use
$$
 \nu_R(I)=-\int_J\langle R,{\bf1}_{I}(B)S\rangle_H\,dt,\quad
 S_R(z)=\nu_R([0,z]),\quad m_R=S_R(1).
$$
Then $\nu_{Y_0}=\nu_Y+\nu_{Y_V}$ and
$$
 m_{Y_0}=\frac{A(u)-A(l)}{192N^4},\qquad
 m_Y=m_{Y_0}+\int_J V\,dt,\qquad |m_{Y_0}|\le J_0/N^4,\quad J_0=23/384000 .
 \tag{1}
$$
Use $K_{R,J}^\epsilon=\sup_{0<z\le\beta}(\epsilon S_R(z))_+/z^2$ with $\epsilon=\pm1$. The original question asks about $\epsilon=+1,R=Y$. Both spectral and coupling integrations precede the sign test.

The trace calculation $\mathbb E_H D^2=H\operatorname{Tr}K^{3N}/F^2\le e^{A/2}$ gives $\|R\|_2<.08$ by orthogonal splitting. Indeed squaring the likelihood against the short density cancels both copies of $L$, leaving the integral of $(L')^2$ times $H/F^2$. Use $\operatorname{Tr}K^{3N}\le F^{3/2}$ by the power sum inequality. Also $\|S\|_2\le1$, so $\|\nu_R\|_{\rm TV}<.013$. The wire error satisfies $|V|\le4N^{-990}$. For each $t$, the signed spectral pairing has the same moments as its total mass at zero through degree $d$. A contacted free component in one update needs at most one more collar because the bases in a face are within one sup step. The reduced update fixes the cut test. The bounding radius after $j$ cycles is $3+4j\le N/4-1$ through $j=d$. This proves, also after integrating,
$$
 \int p(\lambda)\,d\nu_R=m_Rp(0)\quad(\deg p\le d).
 \tag{2}
$$

### 1.1 Checking the two signed histories

For nonnegative integers $r,k$ put $n=2r+2k+1$ and
$$
 T_v=QC^k(I-vC)^rP,\quad a_{r,k}=(2r)!(2k)!/n!,\qquad
 G_{R,n,r}(J)=-\frac1{a_{r,k}}\int_J\int_0^1 v^{2k}\langle T_vR,T_v f\rangle_H\,dv\,dt .
$$
The heads share one stationary field and use independent conditional continuations. An ordinary head contracts under the conditional kernel. The signed factor $I-vC$ is a difference of readings. Centering and all normalizing factors are unchanged. For a single output law $P_\pm$ of density $C^jPq_\pm$ put $p_\pm=dP_\pm^Z/dH^Z$ and $\eta_\pm=\mathbb E_{P_\pm}[D/\ell\mid Z]$. Then the corresponding $Y,Y_V$ readings before applying the common sign and $A_s/(2s)$ are
$$
 \int p_\pm(\eta_\pm-1)\,dF^Z,\qquad \int p_\pm\,d(F^Z-H^Z).
$$
These two expressions sum to the joined reading. The sharp projection itself is not sampled as a probability.

With $c_\lambda=1-\lambda$, joining the two heads inserts **one** extra $C$ since $PQP=C$. Thus the normalized multiplier is
$$
 F_{n,r}(\lambda)=\frac1{a_{r,k}}\int_0^1 v^{2k}c_\lambda^{2k+1}(1-vc_\lambda)^{2r}\,dv
 =\sum_{j=0}^{2r}\binom nj\lambda^j c_\lambda^{n-j}.
 \tag{3}
$$
Substitute $x=1-vc_\lambda$ and differentiate the binomial sum. Expanding the first expression gives the coefficient $(-1)^j\binom{2r}j/[a_{r,k}(2k+j+1)]$ of the ordinary reading after $2k+j+1$ cycles. Hence for the probability $db_{r,k}(x)=x^{2r}(1-x)^{2k}dx/a_{r,k}$,
$$
 G_{R,n,r}=\int F_{n,r}\,d\nu_R=\int S_R\,db_{r,k},\qquad
 \mu_r=\frac{2r+1}{n+1},\quad D_r=\int x^2\,db_{r,k}=\frac{(2r+1)(2r+2)}{(n+1)(n+2)} .
$$
Put $p_r=F_{n,r}(\beta)$. Then the finite test is
$$
 L_{R,n}^\epsilon(J)=\max_r\frac{(\epsilon G_{R,n,r}(J)-.013p_r)_+}{D_r}
 \le K_{R,J}^\epsilon.
 \tag{4}
$$
The subtraction prices only the part above $\beta$. At the specified order T (32) asks for $L_{Y,n_*}^+\le7.399\cdot10^{-12}$ on the restricted indices. On each closed component of the admissible couplings, integrate the instantaneous $G$ from the left endpoint, then subtract its running minimum after multiplying by $\epsilon$. Maximizing gives exactly the largest oriented rise. This includes all ordered endpoints. When subtracting two $G$ values below, the endpoints must be identical.

### 1.2 Audit of the cutoff and the margins

Use the finite-volume lower bound of [R Proposition 1](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L98) on the centered space,
$$
 g=\frac{\exp[-36U_*(4N^3+2N^2+N+1)]}{2(8N^4)^2}\le B .
$$
Indeed a lexicographic splice of two short fields, swapping outgoing links one site at a time, cuts at most twice the sum in parentheses in edges and at most three times as many mixed faces. Delete the mixed faces. The two blocks then factor. Each deleted trace has mean zero by applying the site center transformation on one block at the far end of a crossed edge. This changes a single factor of that face and preserves undeleted faces. Jensen bounds the restoring partition below by one. The splice density relative to the true measure costs at most $e^{6t}$ per mixed face by the two block marginals and the inverse density. For $Pv=v$ a site swap either fixes $v$ or fixes $Qv$. Telescope over $8N^4$ sites and apply Cauchy, charging both splice ends against $\|v-Qv\|^2=\langle v,Bv\rangle$. This gives the displayed bound. The orthogonal complement of $P$ has $B=1$. This bound deteriorates with volume.

Here are details of the second, moving-edge estimate since the quantitative obstruction below uses its resolution. Define
$$
 a_*=96N^4,\quad \rho=1/(8a_*),\quad L_*=16e^{4U_*a_*},\quad
 m_*=\lceil16U_*/\rho\rceil,\quad b_1=0,\quad
 n_j=\lceil L_*+b_j+2\rceil,\quad b_{j+1}=b_j+3n_j+1,\quad D_*=n_{m_*}.
$$
The conditional operator from the odd to the even retained variables, conjugated to fixed Haar spaces, is $T=f_{eo}/\sqrt{f_e f_o}$ with **unnormalized** integrated weights. Remove the constant using $\psi=\sqrt{f_e/H}$. The operator $A^*=TT^{\mathsf T}-\psi\psi^{\mathsf T}$ is the centered even $C$ extended by zero on $\psi$. On each complex coupling disk of radius $\rho$ about the step or between zero and the step, every integrated weight changes relatively by at most $e^{1/8}-1$ since the action is bounded by $a_*$. With analytic roots and ordinary transpose, $\|T\|_{\rm HS}\le2e^{2U_*a_*}$ and $\|\psi\|\le2$, hence $\|A^*\|_1\le L_*/2$. At **each real coupling**, counting multiplicities, there are at most $L_*$ centered eigenvalues of $B$ below $1/2$.

For $0\le z\le\beta$ the analytic determinant $\det(I-A^*/(1-z))$ has value one at zero coupling, modulus at most $e^{L_*}$ on these disks by the exterior-power series, and modulus at most $2b$ at any real coupling with a centered $B$ value within $b<1/4$ of $z$. The latter uses that every other real factor has modulus at most one. The exterior-power terms are bounded by $L_*^j/j!$ using singular values, justifying analytic continuation by finite-rank approximation.

Divide $[0,U_*]$ into $m_*$ equal cells. The supremum on cell $j$ is at least $e^{-b_j}$. To pass to the next cell interpolate there at $n_j$ equally spaced points and evaluate on the current cell. Cauchy's derivative bound gives remainder at most $e^{L_*}8^{-n_j}<e^{-b_j}/2$, and the sum of absolute weights is at most $(4e)^{n_j-1}$ by the factorial denominators. On a fraction $v>0$ of a cell with modulus at most $2b$, choose $D_*$ points in this sublevel set separated by at least $v/(2D_*)$ of its cell length by length quantiles. The same interpolation inside the cell costs at most $(24/v)^{D_*}$ and error below $e^{-b_{m_*}}/2$. Thus $v\le96e\,b^{1/D_*}$. On the remaining couplings the projections agree on the centered space if no value lies in the window. Using $.08$ for the instantaneous variation gives
$$
 |S_R(z')-S_R(z)|\le24U_* b^{1/D_*}\qquad
 (0\le z\le\beta,\quad 0\le z'\le1,\quad |z'-z|\le b).
 \tag{5}
$$
In particular $S_R(g)=0$ and there is no integrated atom at $\beta$. This does not make the instantaneous spectrum diffuse.

Set
$$
 \eta=10^{-15},\qquad \xi=\eta g^4/100,\qquad
 \delta=\left(\frac{\xi}{40(1+U_*)}\right)^{D_*},\qquad
 n_*=2\lceil100/(\xi\delta^2)\rceil+1,\qquad
 \mathcal I=\{r:g-\delta\le\mu_r\le\beta-\delta/4\}
 \tag{6}
$$
at this order. Here $L_*\delta<N^{-1000}$ by $D_*\ge L_*,\ \delta<2^{-D_*}$ and $L_*>N^5$. Also $\xi<N^{-1000}$ and $\delta<\xi$. For $z\in[g,\beta]$ round to the largest $\mu_r\le z-\delta/4$. The spacing $2/(n_*+1)$ gives $\mu_r\ge z-3\delta/4$. The beta variance is $\mu_r(1-\mu_r)/(n_*+2)$, so the probability outside $\delta/4$ of its mean is less than $\xi$. Equation (5) on the good set and $.026$ times the remaining probability give
$$
 |G_{R,n_*,r}-S_R(z)|\le2\xi,\qquad |D_r-z^2|\le3\xi,\qquad p_r\le\xi .
 \tag{7}
$$
This works for any mean within $3\delta/4$ of $z$ in $\mathcal I$, including upward rounding when available. For means just below $g$ use $z=g$ or (5) at that mean.

For $L$ in (4) restricted to $\mathcal I$, $L\le .013/g^2$ by the gap and (4). Thus $\epsilon S_R(z)\le Lz^2+(3L+2+.013)\xi$, and the excess divided by $z^2\ge g^2$ is below $\eta$. Below $g$ the reading vanishes. This proves
$$
 L\le K_{R,J}^\epsilon\le L+\eta .
 \tag{8}
$$
Every admissible component is closed, and there are only finitely many since $A$ is analytic and $A(0)=0$. For exact extrema use $\kappa=7.399\cdot10^{-12}$ in (4), giving $\kappa+\eta=7.400\cdot10^{-12}$. An additional endpoint mesh of spacing $h_0\le\eta g^2/4$ including component endpoints costs at most $.16h_0$ before division by $D_r\ge g^2/2$, hence at most $.08\eta$ more. Deduct it from $\kappa$ if using a mesh. I use exact extrema below.

### 1.3 A stronger Wilson cutoff at the very small end

One can certify **untapered individual tests at $n_*$** on a larger initial interval by using a block gauge average in the splice. Keep exactly (6) for the test. Write $L_{\rm cut}=4N^3+2N^2+N+1$ and define
$$
 b(t)=36t-\log(2\sqrt\pi(12t)^{3/2}),\qquad
 g_1=\frac{\exp[-b(U_*) L_{\rm cut}]}{2(8N^4)^2}.
$$
Then $B\ge g_1$ on the centered space throughout the step. In particular $g_1>g$ and $S_R(z)=0$ for $0\le z<g_1$. At $M=2^{22},i=0$ the estimates for $\log_{10}g$ and $\log_{10}g_1$ are approximately $-1.965\cdot10^{21}$ and $-1.489\cdot10^{21}$. These are logarithms of lower bounds. Neither scale is close to $\beta$.

**Proof.** For one site prefix $A$, assign all outgoing links by their base. Let $m$ faces be mixed, $c_*$ their trace sum and $H_0$ the normalized law with them deleted. With $A$ also denoting its link sigma field, the splice density relative to $H$ is
$$
 \frac{\mathbb E_0(e^{tc_*}\mid A)\mathbb E_0(e^{tc_*}\mid A^c)}
      {\mathbb E_0(e^{tc_*})\,e^{tc_*}} .
$$
Consider the first numerator. Hold the $A$ links fixed and apply independent Haar site gauges just to the $A^c$ links. Every undeleted face is unchanged in trace and Haar measure is preserved. Thus we may average the gauge variables inside this conditional expectation. Around a mixed face the two links with the common outgoing base are in the same block. Hence there are exactly two changes of block along the boundary. All site gauges cancel except at the two change vertices. Integrating either remaining gauge alone makes the product Haar, with all other gauges and all original links fixed. This also proves the mean-zero assertion used in Jensen.

At a vertex let $r$ of the four incoming links have the opposite assignment from its outgoing links. As a side vertex of a positive face it contributes $3r$ changes, as a far corner it contributes $r(4-r)$, and as the starting vertex none. Thus a given gauge occurs in at most $r(7-r)\le12$ mixed trace factors. For independent variables with each variable in at most twelve factors, the expectation of their nonnegative product is bounded by the product of their $L^{12}$ norms. To see this, integrate one variable by Hölder with exponent twelve for all its incident factors and pad with ones. Continue with the resulting twelfth roots of integrals, using Fubini. No independence of the plaquette traces is asserted.

For one Haar product,
$$
 \int e^{q\chi}\,d{\rm Haar}
 =e^{2q}\frac2\pi\int_0^2 e^{-2qy}\sqrt{y(2-y)}\,dy
 \le \frac{e^{2q}}{2\sqrt\pi\,q^{3/2}}
$$
by replacing the square root by $\sqrt{2y}$ and extending the integral. Thus each numerator costs at most $(e^{24t}/[2\sqrt\pi(12t)^{3/2}])^{m/12}$, also for the other block. Charge the inverse exponential by $e^{2tm}$ and the restoring partition by Jensen. The ratio is at most $\exp[m b(t)/6]\le\exp[L_{\rm cut} b(U_*)]$ since $b$ is positive and increasing on $t\ge.32957$. Here $b'(t)=36-3/(2t)>0$ on the step. The same swap proof as in §1.2 gives $g_1$.

**Implication for the finite test.** For every restricted $i$ with $\mu_i\le g_1/2$, at order $n=n_*$,
$$
 |G_{R,n,i}|\le .013 e^{-ng_1^2/2},\qquad
 |G_{R,n,i}-G_{R,n,i-1}|\le .013 e^{-ng_1^2/2}
 \quad(i\ge1).
 \tag{8a}
$$
Indeed $2i/n<\mu_i$, so on the centered spectrum the binomial probability in (3) is bounded by the displayed exponential using the Bernoulli estimate proved in §6.3. Its adjacent difference is nonnegative and bounded by that same probability. Both $D_i$ and $D_i-D_{i-1}$ for $i\ge1$ exceed $1/n^2$ here. As $n>g^{-8}$ by (6), $ng_1^2/2>\sqrt n$ and $.013n^2e^{-\sqrt n}<10^{-15}$. Thus even the adjacent budget holds with coefficient $10^{-15}$ in this range. The improvement uses the normalized Wilson interaction and the specific outgoing-link partition. It does not presume fast mixing.

## 2. Exactly where the two increments occur

Fix a nonnegative bounded spectral multiplier $W$, for example one, a sharp cutoff or (3). Define $M_a(R)=\int W(\lambda)c_\lambda^a\,d\nu_R$, suppressing $W,J$. Conditional on the common field, two independent histories compute the product of their conditional means. For $R=Y_V$ abbreviate $M_a=M_a(Y_V)$. Then
$$
 \begin{aligned}
 M_0-2M_a+M_{2a}
 &=-\int_J\langle(I-C^a)W(B)^{1/2}Y_V,(I-C^a)W(B)^{1/2}S\rangle\,dt,\\
 H_a&=2M_a-M_{2a},\\
 H_a-H_{2a}&=\int W c_\lambda^a(2+c_\lambda^a)(1-c_\lambda^a)^2\,d\nu_{Y_V}.
 \end{aligned}
 \tag{9}
$$
The first line and the last line each have a full increment on each side. In the last line distribute the extra nonnegative multiplier by its square root, or split its two integer powers between the heads. The middle line has factor $2c_\lambda^a-c_\lambda^{2a}$ with value **one** at $\lambda=0$. It cannot have two such increments with a remainder multiplier bounded uniformly down to zero. Centering removes the stationary atom, but says nothing of this sort about nearby modes.

For $\|W\|_\infty\le1$, $a\ge1$,
$$
 H_a=\sum_{j=0}^{b-1}(H_{2^ja}-H_{2^{j+1}a})+H_{2^ba},
 \qquad |H_{2^ba}|\le .026 e^{-g2^ba}.
$$
The difference multiplier apart from $W$ lies between zero and $\min(3a^2\lambda^2,3e^{-a\lambda})$. The terminal term may be sent to zero at fixed size. A single difference $M_a-M_{a+q}$ has just one factor $1-c_\lambda^q$. For even $a$ it also has a one-path interpretation. For a stationary pair $(X_0,X_q)$ of the cycle, $\langle f_1,(I-C^q)f_2\rangle=\mathbb E[(f_1(X_0)-f_1(X_q))(f_2(X_0)-f_2(X_q))]/2$ by reversibility. Apply this with the two heads smoothed by $C^{a/2}W^{1/2}$ and keep the external minus sign. The common path is essential to that formula.

### 2.1 A longer delay on the actual grid

Write $j_0$ for the number of wires, $\alpha=\operatorname{arsinh}(1/(8U_*)),\ x=N\alpha,\ L_0=(4j_0)^{12}$. The empty record has $Y_V=0$. For general records the bound of [T (11)](WILSON_TWO_REAL_TILTS_AND_THE_SIGNED_HISTORY_TEST_20261227_01A2B685.md#L118) is
$$
 \|E_zY_V\|\le4L_0(e^{-3x}+\sqrt z\,e^{-2x})+16L_0^2e^{-4x}.
 \tag{10}
$$
For the straight two-cut grid alone, $j_0=48$, I obtain for $0<z<1$
$$
 \|E_zY_V\|
 \le20(4j_0)^8e^{-8x+16\alpha}
       +4(4j_0)^4\sqrt z\,e^{-6.5x+16\alpha}.
 \tag{11}
$$

**Proof and check of the integrations.** Given all other links the one-link law is a translate of the central law proportional to $e^{b\chi}$ with $b\le6t$. In representation index $n$ its mean matrix has norm $I_{n+1}(2b)/I_1(2b)$ by integrating $\sin((n+1)\theta)/\sin\theta$ against $2\sin^2\theta\,d\theta/\pi$ and dividing by dimension and partition. The consecutive ratio $r_k=I_{k+1}(2b)/I_k(2b)$ is the mean under $e^{2by}(1-y^2)^{k-1/2}$ on $[-1,1]$ by expansion of the exponential. Integrating the derivative of $e^{2by}(1-y^2)^{k+1/2}$ gives $(2k+1)r_k\le2b(1-r_k^2)$, hence $r_k\le e^{-\alpha}$ for $k\ge1$. The zero-field case follows by continuity. Gains multiply for links sharing no face by conditional independence, also inside ordered matrix products.

For clarity, expand the density of the actual wire products relative to product Haar on either torus. A degree vector of total index $m$ has reproducing kernel $\prod_i(n_i+1)\chi_{n_i}(Z_i\zeta_i^{-1})$ bounded by $4^m$, integrated first in the original torus. Nontrivial components must have a cycle since averaging the gauge at an endpoint kills an isolated incident representation. A cycle in a residue class modulo $N$ has two parallel disjoint wires either collinear or separated by at least $N$ transversely. Alternatively one of the six direction and transverse-parity classes has weight at least $m/6$. Each such collection has no pair of links sharing a face. The first integration therefore gives $4^m e^{-x\max(2,m/6)}$. On the second field at least half the selected link weight is free under one parity. For a unit vector $v\in E_z$ one has $Pv=v$ and $\|v-Qv\|\le\sqrt z$. Use the winning parity and pay the latter error if needed. Summing at most $j_0^m$ vectors per degree through 12 and a geometric tail of ratio $4j_0 e^{-x/6}$ gives (10), including the denominator error below.

On the grid the active degrees start at four. The vertex center forces even incident sums on the bipartite graph. The only possible degree two cycle is a fundamental winding line, killed by the center flip across a periodic transverse cut. Trim one link at each end of each active wire. All the trimmed interiors are pairwise plaquette-disjoint. At least $5N/8-2$ links per wire are free under $P$. Indeed a transverse coordinate $N$ fixes radius $N$ in an odd collar. Otherwise the radius is $N/4$ in an odd collar for one quarter and the remaining running radii include half in odd collars, before trimming.

Let $\mathcal A$ be the trimmed links kept by $P$ and $\mathcal B$ those kept by $Q$. Let $G_{\mathcal A},G_{\mathcal B}$ integrate just the respective sets given their complements under the short Wilson law. They commute and their product integrates the union by the same no-shared-face property. For a degree component $W_m$ evaluated on the second field,
$$
 \langle v,W_m\rangle=
 \langle Qv,G_{\mathcal A}G_{\mathcal B}W_m\rangle+
 \langle v-Qv,G_{\mathcal B}W_m\rangle .
$$
First use $G_{\mathcal B}v=v$, then $G_{\mathcal A}Qv=Qv$. The first term earns all trimmed links on both copies. The second earns the first copy and $\mathcal B$ on the second, with the factor $\sqrt z$. The respective exponents are at least $m\alpha(2N-4)$ and $m\alpha(13N/8-4)$. The two torus deviations sum from $m=4$ with geometric factors below two. For densities $p_F^Z,p_H^Z$ each first deviation is at most $2(4j_0)^4e^{-4\alpha(N-2)}$, or $2L_0e^{-2x}$ in the general case. In $Y_V=(p_F^Z-p_H^Z)/p_H^Z$, replacing $p_H^Z$ by one costs at most four times the square of that deviation since $p_H^Z\ge1/2$. This gives (11). Absolute convergence also justifies the expansions by matrix coefficient orthogonality.

### 2.2 The endpoint that must be paid

For general wires take $b=1.3$, for the grid take $b=3.9$. With $W={\bf1}_{[0,z]}$ and $0\le a\le e^{bx}$,
$$
 \left|S_Y(z)-\left(S_{Y_0}(z)-2M_a+M_{2a}\right)\right|< N^{-2800}z^2
 \quad (0<z<1).
 \tag{12}
$$
For $z\ge e^{-bx}$ the same error holds on dropping both delayed terms together, by directly bounding $M_0$. Indeed $\min(a^2,z^{-2})$ bounds the squared increment divided by $z^2$, and with $\sqrt z$ present the bound is $a^{3/2}$. For (10) the least remaining decay exponent is $2-1.5(1.3)=.05$. For (11) it is $\min(8-7.8,6.5-5.85)=.2$ before the trim factor. The same exponents hold in the undelayed range. Use $w<.153,\ L_0\le N^{42},\ \alpha<1$ and
$$
 x\ge N/(8U_*+1)\ge40000\log_2 N
$$
by $U_*<.43+.16i$ and doubling from $2^{22}$. In particular $.05x\ge(2000/\log 2)\log N$, sufficient even with the $N^{42}$ loss. The $L_0^2$ term has exponent $4-2.6=1.4$. Integrating (12) against the beta probability proves the same bound with $S$ replaced by $G$, $W=F_{n,r}$ and $z^2$ replaced by $D_r$. This leaves **both** delayed readings below the undelayed range. In general $g\ll e^{-bx}$. No fixed absolute error is divided by an unbounded inverse scale.

## 3. A larger unconditional range for the signed history test

**Theorem.** For every prescribed step, admissible $J$, either sign and all three readings, put $Q_0=d^2/n$. Then
$$
 |G_{R,n,r}-m_R|\le .01301
 \left(\frac{2}{\pi Q_0}+\frac{\sinh(1)}{\sqrt{Q_0}}\right)e^{-Q_0/2}.
 \tag{13}
$$
The error is zero for $n\le d$. In particular, without taking any tail credit,
$$
 \begin{array}{lll}
 r\ge1,& n\le d^2/(8\log N-7.8), & |G_{R,n,r}|/D_r<7.25\cdot10^{-12},\\
 r=0,& n+1/2\le d^2/(4\log N-1), & |G_{R,n,0}|/D_0<5.59\cdot10^{-12}.
 \end{array}
 \tag{14}
$$
These absolute values are on the final signed integrals.

**Proof.** Write $F(\theta)=F_{n,r}(\sin^2(\theta/2))$. It is an even trigonometric polynomial. Differentiate *before* translating the Fourier contour. On the line with imaginary part $y$, set $s=\sin^2(\operatorname{Re}\theta/2)$ and $v=\sinh^2(y/2)$. On a half period the absolute integral of the derivative is
$$
 \frac1{a_{r,k}}\int_0^1(s+v)^{2r}(1-s+v)^{2k}
 \sqrt{1+\frac{v(1+v)}{s(1-s)}}\,ds .
$$
Without the square-root factor it is at most $(1+2v)^n=(\cosh y)^n$ by the change to $(s+v)/(1+2v)$. Bound the square root by $1+\sinh|y|/(2\sqrt{s(1-s)})$. The other factors expand with nonnegative coefficients into $s^i(1-s)^j,\ i+j\le n-1$. For each such monomial the ratio of integrals with and without the inverse square root of $s(1-s)$ equals
$$
 \pi(i+j+1)4^{-i-j}\binom{2i}i\binom{2j}j\le\pi\sqrt n .
$$
Use $4^{-i}\binom{2i}i\le1/\sqrt{i+1}$ by induction. For frequency $1\le j\le n$, translate towards decay by $j/n$, integrate the derivative coefficient and divide by $j$. Using $\cosh y\le e^{y^2/2}$ and $\sinh y\le y\sinh1$ on $[0,1]$ gives
$$
 |\widehat F_j|\le
 \left(\frac1{\pi j}+\frac{\sinh1}{2\sqrt n}\right)e^{-j^2/(2n)}.
$$
Bound both tails after $d$ by integration, using $\int_d^\infty e^{-s^2/(2n)}ds\le(n/d)e^{-d^2/(2n)}$. The retained polynomial in $\lambda$ satisfies (2), and the error costs at most $\|\nu_R\|_{\rm TV}+|m_R|<.01301$. This proves (13).

For $r\ge1$ use $D_r\ge12/((n+1)(n+2))$. With $Q=8\log N-7.8$ the upper bound on the normalized result is
$$
 \frac1{12}\left(.000060+.01301\left(\frac2{\pi Q}+\frac{\sinh1}{\sqrt Q}\right)e^{3.9}\right)
 \left(\frac1{256Q}+\frac2{N^2}\right)^2 .
$$
Here (1) and the wire cost give $N^4 |m_R|<.000060$. The bound decreases and starts below $7.248\cdot10^{-12}$.

For $r=0$ the coefficients of $\cos^{2n}(\theta/2)$ satisfy
$$
 4^{-n}\binom{2n}{n+j}\le(\pi n)^{-1/2}\exp[-j^2/(n+1/2)] .
$$
The central bound follows from the Wallis integrals, or integrate $\cos^{2n}s\le e^{-ns^2}$ on $[0,\pi/2]$. The $j$ successive ratios have logs $-2\operatorname{artanh}((i-1/2)/(n+1/2))$ for $1\le i\le j$. Bound these by $-2(i-1/2)/(n+1/2)$. Integrating the tail on each side gives error in the multiplier at most $\sqrt{1+1/(2n)}e^{-q}/\sqrt{\pi q}$ with $q=d^2/(n+1/2)$. Thus for $n>d$ use the preceding normalized bound with denominator $2$ in place of $12$, $Q=4\log N-1$ and $\sqrt{1+1/(2d)}e/\sqrt{\pi Q}$ in place of the parenthesized Fourier price times $e^{3.9}$. It starts below $5.587\cdot10^{-12}$ and decreases. This proves (14).

### 3.1 Arithmetic and the clock convention

At $N=4194304$, $d=262143$, $\beta=0.0001247437792198\ldots$. The real order ceilings in (14) are $601774264.43\ldots$ and $1145374060.76\ldots$. The last odd orders are therefore $601774263$ and $1145374059$. For comparison the older bound [.052 times the Fourier tail in T (27)](WILSON_TWO_REAL_TILTS_AND_THE_SIGNED_HISTORY_TEST_20261227_01A2B685.md#L352) gives $n\le d^2/(14\log N)$, last odd $321884713$. Its normalized budget $.000030(1/(3584\log N)+2/N^2)^2$ is below $1.02\cdot10^{-14}$. The constants are bounds on different ranges.

For a geometric clock on $0,1,\ldots$ of mean $q$, the extra factor is $(I+qB)^{-1}$. Exact removal uses $(1+q)\widetilde M_a-q\widetilde M_{a+1}$ where the tilde includes the clock. This applies separately to each reading in (9). At $q=(N/2048)^2/25$, $0\le h_0\le\lfloor2.99\log N/\beta\rfloor$ additional fixed cycles, the check with the clock **retained** is
$$
 |\widetilde G^{[h_0]}-m_R|\le .026(2n'N^{-7}+4e^{-639}),
 \qquad n'=n+h_0\le d^2/(56\log N).
$$
Indeed the first two factors $F_{n,r}c_\lambda^{h_0}$ have contour bound $(\cosh y)^{n'}$ by binomial expansion. Truncate at $\lceil d/2\rceil$. The geometric factor has cosine series with constant $1/\sqrt{1+q}$ and coefficients $2e^{-2j\operatorname{arsinh}(1/\sqrt q)}/\sqrt{1+q}$ by geometric summation. The tail beyond $\lfloor d/2\rfloor$ costs at most $2e^{-639}$ since $(N/16)\operatorname{arsinh}(10240/N)>639$. Multiply the truncations and use (2). For $\log N\le150$, $N^4 e^{-639}\le e^{-39}$. Using $D_r\ge2/((n+1)(n+2))$ gives the stated T bound $6.4\cdot10^{-16}$ on the normalized reading there. The clock cost does not justify that number for arbitrary larger $N$. At the minimum side $q=167772.16$, the largest delay is $365510$, and $d^2/(56\log N)=80471178.50\ldots$, giving last odd undelayed order $80105667$ with that delay included.

## 4. What a local signed budget would have to control

At fixed $n=n_*$ suppress $R,n,J$ in $G_i$ and use $i$ as a history index in this section and below. Put $i_0=\min\mathcal I$, $i_1=\max\mathcal I$. For $i_0<i\le i_1$ write $\Delta G_i=G_i-G_{i-1}$, and likewise for $D,p$. Then
$$
 \Delta G_i=\int W_i\,d\nu_R,\qquad
 W_i(\lambda)=\sum_{j=2i-1}^{2i}\binom nj\lambda^j c_\lambda^{n-j},
 \qquad \Delta D_i=\frac{8i+2}{(n+1)(n+2)} .
 \tag{15}
$$
Here $D_i$ is the second moment in §1.1, distinct from the likelihood $D$. Both heads can carry an increment. For each $j$ use $B^{b_1}C^{a_1}PR$ and $B^{b_2}C^{a_2}Pf$ on the common field with $a_1+a_2=n-j$, $b_1+b_2=j$, $b_1,b_2\ge1$. The projection on $R$ is harmless because $n-j\ge1$. Include the binomial coefficient and the minus sign, then sum before testing the sign. All indices in (15) exceed one since $n_*g$ is enormous. For a general unrestricted family the $j=1$ term at $i=1$ requires the single-path form or its own separate term.

The cumulative inequality in T (32) is exactly
$$
 \epsilon G_{i_0}-.013p_{i_0}
 +\sum_{s=i_0+1}^i(\epsilon\Delta G_s-.013\Delta p_s)
 \le\kappa D_i
 \qquad(i\in\mathcal I)
 \tag{16}
$$
with $\epsilon=+1,R=Y$. The lower endpoint satisfies $|G_{i_0}|\le2\xi$ by (5) and the beta error at $\mu_{i_0}<g$. In particular $2\xi<\kappa D_{i_0}$. Thus a sufficient, stronger estimate would be
$$
 \epsilon\Delta G_i\le c_0\Delta D_i+.013\Delta p_i,\qquad c_0=\kappa .
 \tag{17}
$$
The total of the tail increments here is at most $\xi$ before its factor $.013$. Equation (5) gives an absolute budget of $5\xi$ for any consecutive group with extreme means at most $\delta$ apart by (7) at the means. This is a genuine small-window estimate, but it does not scale with the window width as in (17).

One may instead keep $r$ fixed and double the order. With $n>2r$ odd and then allowing all integer orders in the binomial definition, Pascal's rule gives
$$
 G_{R,n,r}-G_{R,2n,r}
 =\sum_{m=n}^{2n-1}\frac{2r+1}{m+1}
 \int\binom{m+1}{2r+1}\lambda^{2r+1}c_\lambda^{m-2r}\,d\nu_R .
 \tag{18}
$$
In fact crossing the binomial threshold at trial $m+1$ requires count $2r$ at $m$ and a success. These terms have both increments for $r\ge1$. If iterated $b$ times the remaining reading is $G_{R,2^bn,r}$ of modulus at most $.013 F_{2^bn,r}(g)$. It tends to zero for fixed $N,r$ by the explicit binomial sum. The second moments and the penalties telescope with their own terminal values, given by the same formulas at $2^bn$. This is another possible sufficient budget. Neither (9) nor (18) gives a sign to a cross measure.

### 4.1 Untapered bands that do pass the local test

There is an unconditional version of (17) at intermediate orders, before passing to $n_*$. For every consecutive pair at the same odd $n$, with the definitions in (15) at that $n$,
$$
 n\le\frac{d^2}{8\log N-7.28}
 \quad\Longrightarrow\quad
 |\Delta G_i|<7.37\cdot10^{-12}\Delta D_i .
 \tag{18a}
$$
This includes the $i=1$ edge, with its single-increment term. At the minimum side the last odd order is $599046411$.

Indeed the two $m_R$ terms cancel on the **same** $J$. Write $Q=8\log N-7.28$ and
$$
 E=.01301\left(\frac2{\pi Q}+\frac{\sinh1}{\sqrt Q}\right)e^{3.64}
       \left(\frac1{256Q}+\frac2{N^2}\right)^2 .
$$
By (13) each error multiplied by $(n+1)(n+2)$ costs at most $E$. For $i\ge2$ the ratio costs at most $2E/18$, starting below $7.36016\cdot10^{-12}$ and decreasing. For $i=1$ the error of $G_0$ costs less than $E/100$ by the central coefficient estimate in §3. Explicitly if $n>d$ then $d^2/(n+1/2)\ge .999Q$, and $\sqrt{1+1/(2d)}e^{-.999Q}/\sqrt{.999\pi Q}$ is less than one hundredth of the Fourier bound before the factor $.01301$ at $Q\ge114$. Thus use $1.01E/10$. If $n\le d$ all differences vanish.

The dyadic differences in (18) also satisfy the budget without a tail credit. Use (14) with the ceilings applied to **$2n$**. The Fourier and central estimates apply at even order too since the beta exponents in the derivative proof can be any nonnegative integers summing to the order minus one. For $n\ge4$ the second-moment difference is $(3-6/(n+2))D_{2n,r}\ge2D_{2n,r}$, writing both order and index in $D$. Each error about $m_R$ is below the corresponding bound in (14) times $D_{2n,r}$ by using the larger order in both tail estimates. The cases $n<4$ are exact. Neither of these local conclusions extrapolates to (6).

## 5. A signed local average at the full order

The following estimate uses the true normalized law and works even at $n_*$, without an assumption on individual slopes.

**Theorem.** Set $h=128\log N/N$. For every $i\in\mathcal I$ with $\mu_i\ge4h^2$, there are deterministic nonnegative weights of sum one, supported on
$$
 (\sqrt{\mu_i}-h)^2-\delta\le\mu_j<\mu_i,\qquad j\in\mathcal I ,
$$
such that simultaneously for all admissible endpoints and all three readings,
$$
 \left|\sum_j a_{ij}G_j-m_R\right|<10^{-6}N^{-5}.
 \tag{19}
$$
For $4096/N^2\le\mu_i\le(2943\log N/N)^2$ there are weights with the same property supported on
$$
 \mu_i<\mu_j\le(\sqrt{\mu_i}+h)^2+\delta,\qquad j\in\mathcal I .
$$
The weights on opposite sides are separate. They depend on the step and the index only.

**Proof.** Take the indicated window in $x$ before enlarging by $\delta$. In $x=\sin^2(\theta/2)$ on $[0,\pi]$ let the angular window be $[a-b,a+b]$. Then $b\ge h$ by differentiating $2\arcsin\sqrt{x}$ with respect to $\sqrt{x}$. The window lies near zero within $[0,\pi/2]$ in angle. Let $l=d-1$ and let $\mathsf T_l$ be the Chebyshev polynomial of the first kind. Define
$$
 q(x)=\sum_{\pm}\mathsf T_l\!\left(\frac{\cos((\theta\pm a)/2)}{\cos(b/2)}\right)^2 .
$$
Squaring makes the polynomial even in its argument. Adding the shifts gives a polynomial of degree at most $l$ in $\cos\theta$, hence in $x$. Outside the window $q\le2$ since the reflected window misses the interior of $[0,\pi]$. For $|\theta-a|\le b/4$ the log of the minus argument is at least $15b^2/128$ by integrating $\tan v\ge v$. Since $\log\cosh v\le v^2/2$,
$$
 q(x)\ge\tfrac14\exp(\sqrt{15}\,lb/4)
$$
there. This central part has $x$ length at least $3b^2/(8\pi)$ by $dx=\sin\theta\,d\theta/2$ and $a\ge b$. Thus after normalizing $q(x)\,dx$ to probability, the outside mass is bounded by $64\pi N^{-7.74}/(3h^2)$ using $\sqrt{15}\,lh/4\ge7.74\log N$.

Write $\omega$ for this normalized probability. The tail $\omega([\lambda,1])$ is a polynomial of degree at most $d$ with value one at zero, so
$$
 \int S_R(x)\,d\omega(x)=m_R
$$
by (2) and Fubini. Restricting and renormalizing to the window costs at most $.026$ times its outside mass, below $10^{-7}N^{-5}$ already at the minimum size and then decreasing relative to $N^{-5}$. Round each $x$ in the lower window down as in (7), and in the upper window up by between $\delta/4$ and $3\delta/4$. The stated margins place the rounded means inside $\mathcal I$, strictly to the required side. The pushforward weights give (19) since the extra cost is at most $2\xi$.

**Consequence for a possible violation.** Suppose $\epsilon G_i>.013p_i+\kappa D_i$. On the lower window one must have
$$
 \epsilon\left(G_i-\sum_j a_{ij}G_j\right)>7.398999\cdot10^{-12}D_i .
 \tag{20}
$$
On the upper window the analogous necessary difference exceeds $3.8289\cdot10^{-12}D_i$. Indeed divide $J_0/N^4+4wN^{-990}+10^{-6}N^{-5}$ by $\mu_i^2\le D_i$ using the respective lower limits. The second calculation uses $J_0/4096^2=3.5700698\ldots\cdot10^{-12}$. In the overlap the larger number works on both sides. In particular at $\mu_i\ge(2048\log N/N)^2$, some adjacent term below or ending at $i$ must satisfy
$$
 \epsilon\Delta G_j>3.25\cdot10^{-11}\Delta D_j .
$$
Otherwise telescope on the lower window. There $D_j/D_i\ge(15/16)^4-10^{-8}$ by (6), so the largest possible difference would be below (20). The upper-window test uses the opposite orientation of the increments above $i$. These statements require the same interval $J$ in all terms. They control a signed local **average** and locate the excursion needed to violate (16). They are not estimates of the excursion itself.

### 5.1 A scale-local signed budget proved at the order of T (32)

There is also a bound on whole groups of **adjacent** bands at $n_*$ with explicit edge weights. Let
$$
 \sqrt g\le a<b\le\sqrt\beta,\qquad b-a\ge3h .
$$
Then there are deterministic numbers $0\le w_i\le1$, supported on indices with both means $\mu_{i-1},\mu_i$ in $[a^2,b^2]$, such that
$$
 \left|\sum_{i_0<i\le i_1} w_i\Delta G_i\right|
 < 6.6\cdot10^{-26}\sum_{i_0<i\le i_1} w_i\Delta D_i .
 \tag{20a}
$$
The weights are one whenever $(a+h)^2+\delta\le\mu_{i-1}<\mu_i\le(b-h)^2-\delta$. This tests both orientations with no penalty, on every admissible $J$ simultaneously.

To construct the weights, repeat the polynomial proof of (19) on $[a^2,(a+h)^2]$ rounding upwards and $[(b-h)^2,b^2]$ rounding downwards. The proof of the average itself uses only angular half-width at least $h$, $a\ge\sqrt g$ and room for the indicated rounding. It does not require the lower bounds used in dividing by $D_i$ in (20). Draw a lower index $j$ and an upper index $k$ independently with these two weight lists. This is a deterministic quadrature description, independent of either Wilson field. Set $w_i=\Pr(j<i\le k)$. The weighted sum equals the upper average minus the lower one by telescoping. Both have the **same signed** $m_R$, so the difference costs less than $2\cdot10^{-6}N^{-5}$. Meanwhile
$$
 \sum_i w_i\Delta D_i=\mathbb E(D_k-D_j)
 \ge(b-h)^4-(a+h)^4-4\delta-\xi\ge h^4/2 .
$$
The ratio is below $4\cdot10^{-6}/[N(128\log N)^4]\le6.571\cdot10^{-26}$. This proves (20a) including the outermost choice $b=\sqrt\beta$.

There is a corresponding lower-end estimate. Take any upper window $[(b-h)^2,b^2]$ with $2h\le b\le\sqrt\beta$, round down and start the telescope at $i_0$ instead of a lower average. Then the sum is the upper average **minus** $G_{i_0}$. The numerator costs at most $J_0/N^4+4wN^{-990}+10^{-6}N^{-5}+2\xi$ and the second-moment width is at least $h^4-2\delta-D_{i_0}$. Thus the ratio is below $4.13\cdot10^{-18}$. The proof controls the sum with the stated tapered weights. It does not license setting every weight at the band edges equal to one.

## 6. Two quantitative obstructions to local bounds

### 6.1 Even after coupling integration, a constant adjacent slope costs more than the cumulative test

**Theorem.** Suppose (17) holds on one admissible $J$ for all consecutive indices, for either reading $Y,Y_0$, either orientation, and a common $c_0\ge0$. Then
$$
 N^4\epsilon m_R
 \le 4(2048/63)^4c_0+.052N^{-2}
       +N^4(d+1)(4.013+6c_0)\xi .
 \tag{21}
$$
Consequently on any such interval with $\epsilon(A(u)-A(l))\ge .006346$, (17) with $c_0=\kappa$ must fail for each of $Y,Y_0$. On a complete oriented change $.0115$ it must fail even for $c_0=1.3408\cdot10^{-11}$.

**Proof.** Use the monotone rounding in (7) at $g\le u'<v'\le\beta$ and sum (17) between the two rounded indices. Retain the difference of the penalties. The result is
$$
 \epsilon(S_R(v')-S_R(u'))\le c_0(v'^2-u'^2)+e_0,\qquad
 e_0=(4.013+6c_0)\xi .
$$
It extends down to zero by $S_R=0$ through $g$. Hence $\epsilon S_R(x)-c_0x^2$ is its running minimum plus a function $e(x)$ of bounded variation with $e(0)=0$ and $0\le e\le e_0$. The minimum is nonincreasing. Therefore for any polynomial $0\le W\le1$ on $[0,1]$ of degree at most $d$,
$$
 \int_{[0,\beta]} W\,d(\epsilon\nu_R)
 \le 2c_0\int_0^\beta xW(x)\,dx
       +W(\beta)e(\beta)-\int_0^\beta W'(x)e(x)\,dx
 \le 2c_0\int_0^\beta xW(x)\,dx+(d+1)e_0 .
$$
This keeps the upper boundary in integration by parts. There are at most $d$ intervals of monotonicity for a nonconstant $W$.

Take $p=N/2048$, $r=63p-1$, $T=(r+1)(r+2)$ and ordinary Legendre polynomials $L_j(1)=1$. Define
$$
 P_r(x)=\frac2T\sum_{j=0}^r (2j+1)(1-j(j+1)/T)L_j(1-2x).
$$
The coefficients are nonnegative and sum to one by summing the cubic, so $P_r(0)=1,\ |P_r|\le1$. For $0\le j\le r$ the coefficient of $L_j(1-2x)$ in $xP_r$ is $2(2j+1)/T^2$. Indeed put $u_j=1-j(j+1)/T$, so $u_{r+1}=0$. The three-term recurrence gives coefficient $((2j+1)u_j-ju_{j-1}-(j+1)u_{j+1})/T$, omitting the $j-1$ term at zero. By orthogonality with squared norms $1/(2j+1)$,
$$
 \int_0^1 xP_r^2\,dx=2/T^2 .
$$
For $0<b<1$ set
$$
 L_{p,b}(x)=
 \left[\frac{\mathsf T_p((1+b-2x)/(1-b))}
 {\mathsf T_p((1+b)/(1-b))}\right]^2 .
$$
It equals one at zero, lies in $[0,1]$ and is bounded by $4e^{-4p\sqrt b}$ on $[b,1]$, since the denominator before squaring is $\cosh(2p\operatorname{artanh}\sqrt b)$. Use $W=P_r^2L_{p,\beta}$ of degree $d-1$. Above $\beta$ the cost is at most $.013\cdot4N^{-6}$. Apply (2) to $W$ and combine the two pieces. Since $4N^4/T^2\le4(2048/63)^4$, this proves (21).

The constant is $4467016.97399\ldots$. Its product with $192\kappa$ is $.00634588004939\ldots$. Even at the minimum side the $192$ times tail, reconstruction and $4wN^{4-990}$ wire contributions together are below $10^{-12}$ for the two displayed coefficients. For the complete change $J_0/[4(2048/63)^4]=1.34084633\ldots\cdot10^{-11}$. Equation (1) gives both assertions.

This is an obstruction to the proposed **slope** proof, including its allowed penalty. The polynomial used in (21) need not decrease. Integrating it against a measure controlled only by its cumulative upper bound would wrongly discard the intervals where $W'>0$. No necessity of (17) for (16) follows.

### 6.2 An instantaneous or coupling-length budget fails under extremely small motion

Here the obstruction uses structure beyond the finite moment identities. At a single coupling the low spectrum is discrete. At the order required for the integrated sharp test, the binomial windows can resolve a union of very small total width that covers this spectrum. This remains detectable in actual integrals over subintervals.

**Theorem.** Fix either sign. If some admissible $J$ has
$$
 \epsilon(A(u)-A(l))\ge N^{-100},
$$
then there are a single index $i_0<i\le i_1$ and a nondegenerate closed $J'\subset J$ with
$$
 \epsilon\Delta G_{R,i}(J')>
 |J'|\left(N^{100}\Delta D_i+.013\Delta p_i\right)
 \qquad\text{for both } R=Y_0,Y .
 \tag{22}
$$
For the length-scaled inequality (22) the same index works for every nondegenerate subinterval of this $J'$. Thus a local proof with the entire right-hand side proportional to elapsed coupling would have to exclude even this much defect motion first. For the variant retaining a fixed, length-independent penalty, see below.

**Proof.** Use a dot for the instantaneous density of a coupling integral, holding the step parameters fixed. It is not a derivative of the spectral projector. At some interior $t_0$ the mean value theorem gives
$$
 \epsilon\dot m_{Y_0}(t_0)=\epsilon A'(t_0)/(192N^4)>N^{-105},
$$
using $w<.153$. Work temporarily on the normalized short field there, with instantaneous signed measures $\dot\nu_R$. Each has variation below $.08$. The wire estimate in the first smoothing of §2 gives $\|\dot\nu_{Y_V}\|_{\rm TV}\le\|Y_V\|_2\le 4N^{-990}$, using $p_H^Z\ge1/2$ and the exponential margin. Hence it controls the sum of absolute wire errors on any disjoint grouping of binomial counts, without a factor for their number.

Let $\Lambda$ be the centered $B$ values in $[g,3\beta/4]$. By §1.2 there are at most $L_*$ of them. Select the indices $i$ whose means are within $\delta/8$ of some member of $\Lambda$. Call the set $\mathcal B_*$. Both $i$ and $i-1$ then lie in $\mathcal I$. By the mesh $2/(n_*+1)$ and $\Delta D_i\le 2(\mu_i-\mu_{i-1})$,
$$
 \sum_{i\in\mathcal B_*}\Delta D_i\le4L_*\delta<4N^{-1000}.
 \tag{23}
$$
The full spectral variation can be large at individual selected values. We will only use a signed sum with a specific positive multiplier.

Set $\gamma=\beta/2$, $s=(d-1)/2$ and $\Phi=L_{s,\gamma}$. Its degree is $d-1$, $\Phi(0)=1$, $0\le\Phi\le1$, and it is at most $4N^{-270}$ above $\gamma$ since $4s\sqrt\gamma\ge270\log N$. Thus $\int\Phi\,d\dot\nu_R=\dot m_R$ by the instantaneous version of (2). At every point of the centered spectrum,
$$
 \left|\Phi(\lambda)-\sum_{i\in\mathcal B_*}\Phi(\mu_i)W_i(\lambda)\right|<N^{-200}.
 \tag{24}
$$
Indeed for the auxiliary binomial count $j$ with parameters $n_*,\lambda$, the probability of $|j/n_*-\lambda|>\delta/16$ is at most $64/(n_*\delta^2)<\xi$. A good count at a low value belongs to a selected pair $2i-1,2i$ since $|\mu_i-j/n_*|\le3/n_*$ and $g\gg\delta$. On this event use $|\Phi'|\le2d^2$ by Markov's polynomial inequality on $[0,1]$. For $\lambda>3\beta/4$ the actual value and any good selected value are bounded by $4N^{-270}$, even if some good counts are omitted. The total error is bounded by $2d^2\delta+8N^{-270}+\xi<N^{-200}$. There is no atom at zero in the centered measure to be approximated.

Put $a_{R,i}=\epsilon\Delta\dot G_{R,i}(t_0)$, so that (24) and the signed identity yield
$$
 \sum_{i\in\mathcal B_*}\Phi(\mu_i)\min(a_{Y_0,i},a_{Y,i})
 \ge N^{-105}-.08N^{-200}-4N^{-990}>\tfrac12 N^{-105}.
$$
Here we used $\sum_iW_i\le1$ and $a_{Y_0,i}-a_{Y,i}=a_{Y_V,i}$. This step preserves the common sign and a **common** witness for the two physical readings. If every minimum were at most $N^{100}\Delta D_i+.013\Delta p_i$, the sum would be at most $4N^{-900}+.013\xi$ by (23) and (7), an impossibility. The selected strict inequalities persist near $t_0$. Indeed these are finite polynomials in normalized conditional kernels at fixed volume, with strictly positive continuous denominators, including the conditional expectation given the fixed wires. For the last assertion one may integrate off one link per wire by Haar change of variables to its product and use compactness. Integrate on a closed interval inside that neighborhood to prove (22). The choice of witness at an instantaneous coupling is followed by a signed integral on a common actual interval. It is not an exchange of positive parts with that integral.

### 6.3 Leaving the tail allowance independent of the length

One might retain $.013\Delta p_i$ without scaling it by the length. Even this variant fails under the same hypothesis. For **one** closed interval $J'$ of length $n_*^{-7}$ in $J$ and one common selected $i$,
$$
 \epsilon\Delta G_{R,i}(J')>
 N^{100}|J'|\Delta D_i+.013\Delta p_i
 \qquad (R=Y_0,Y).
 \tag{25}
$$
This is a quantitative use of the particular normalized Wilson evolution in coupling. It also makes the small interval in (22) explicit.

**Proof.** Write $n=n_*$. In the instantaneous contradiction above we can add $n^{-2}$ to each proposed upper bound because the additional cost is at most $n^{-1}\ll N^{-105}$. We give a bound on the variation in coupling of this witness that is polynomial in $n$, even though expansion in signed histories can have enormous coefficients.

Conjugate to the fixed Haar space by the square root $w_t$ of the full normalized short density. Its logarithmic derivative is bounded by $a_*$, since both the action and its mean are bounded by $a_*$. The derivatives of the logs of normalized short and long marginal densities are bounded respectively by $2a_*,4a_*$ by integrating the centered physical scores. These estimates apply to endpoint and wire marginals alike. Thus $|\partial_tD|\le6a_* D$, $|\partial_t\ell|\le6a_*\ell$, and $\|\partial_t(w_t R)\|\le20a_*$ for $Y_0,Y$ using $\|D\|_2,\|\ell\|_2<1.01$. Also $\|\partial_t(w_tf)\|\le3a_*$. This accounts for all translates of the physical score. There is no differentiation in the local preparation strength here.

Each conjugated conditional projection is fiberwise the rank-one projection onto the square root of the conditional density on the free links. The derivative of that unit vector has norm at most $a_*$ by conditional centering. Thus each projection derivative has norm at most $2a_*$, the derivative of the conjugated $S$ has norm at most $5a_*$ and $X=2B-I$ in these coordinates satisfies $\|X'\|\le12a_*$. The Chebyshev recurrence gives
$$
 \|\partial_t\mathsf T_j(X)\|\le j^2\|X'\|.
$$
Indeed the differentiated recurrence starts with $0,X'$ and has forcing $2X'\mathsf T_k(X)$ at step $k+1$. Iterating on the left with the second-kind polynomials $U_b(X)$, of norm at most $b+1$ by the sine quotient, gives $j+2\sum_{k=1}^{j-1}(j-k)=j^2$. There is no commutation assumption on $X'$.

Since $0\le W_i\le1$, the Chebyshev coefficients of $W_i((x+1)/2)$ have modulus at most two by cosine integration. Therefore $\|\partial_t W_i(B)\|\le24a_* n^3$ in the conjugated space. The product rule bounds the Lipschitz constant of each $\Delta\dot G_{R,i}$ on $J$ by $100a_*n^3<n^4$. We can move a distance $n^{-7}$ from $t_0$ while losing at most $n^{-3}$. There is room on at least one side in $J$, since $|A'|\le192N^4\cdot.08$ throughout and the endpoint change is at least $N^{-100}$. The integrated excess over the term proportional to length is then at least $n^{-9}/2$.

For the selected index, $2i/n\le 7\beta/8$ by construction. Therefore $\Delta p_i=W_i(\beta)$ is at most $\exp(-n\beta^2/32)$ by the one-sided binomial tail bound. For completeness, the log moment generating function of a centered Bernoulli variable has zero value and slope at zero, and its second derivative is a tilted Bernoulli variance at most $1/4$. Use the quadratic upper bound and optimize the exponential estimate for a departure $\beta/8$. Since $n>N^{1000},\ \beta>N^{-2}$, the result is below $n^{-10}$. This pays even the entire fixed penalty and proves (25). For arbitrarily small subintervals the length-scaled conclusion (22) still holds.

**What these obstructions rule out.** A proof by integrating a pointwise upper bound of order $\kappa\Delta D_i$ for every adjacent band cannot tolerate even an oriented change $N^{-100}$ on the prescribed strip. The same holds for the length-scaled part of (25) even with the tail budget left intact. Neither (22) nor (25) implies that the change occurs, or that the unscaled budget (17) fails on that tiny interval. The factor $N^{100}|J'|$ in (25) can be much smaller than $\kappa$. In contrast (21) concerns the genuinely coupling-integrated slope with no length factor. None of these conclusions replaces the cumulative estimate.

## 7. The remaining physical estimate

There is a concrete form of the missing upper bound which only involves **one localized signed sum per retained index**. It uses neither a pointwise-in-coupling estimate nor a bound on every individual slope. Keep $R=Y,\ \epsilon=+1$ for the original direction, and take the same $J$ everywhere.

* Up through $\mu_i\le g_1/2$ use (8a).
* For $g_1/2<\mu_i<4096/N^2$, take $j_*$ the largest index with $\mu_{j_*}\le g_1/2$. The remaining test is
$$
 \epsilon\sum_{s=j_*+1}^i\Delta G_s
 \le\kappa D_i+.013p_i-\epsilon G_{j_*}.
 \tag{26}
$$
The endpoint is controlled by (8a), or can be retained exactly. The band differences in the sum have the physical pairing (15).
* For $4096/N^2\le\mu_i<4h^2$ use the upper weights of (19). Above and including $4h^2$ through the last restricted index use the lower weights. Define
$$
 E_i(J)=\sum_j a_{ij}G_j-m_Y,\qquad
 B_i(J)=\sum_j a_{ij}(G_i-G_j).
$$
For the upper weights the differences run **backwards**, with the minus sign on the whole band. The exact remaining requirement is
$$
 \epsilon B_i(J)\le \kappa D_i+.013p_i
 -\epsilon\left(\frac{A(u)-A(l)}{192N^4}+\int_J V\,dt+E_i(J)\right).
 \tag{27}
$$
The last error has the proved budget (19). A sufficient uniform coefficient on $D_i$ alone for the left side is $3.8289\cdot10^{-12}$ in the first range and $7.398999\cdot10^{-12}$ in the second, by (20). In the latter range one can keep the exact signed center and gain slack on decreases of $A$. If using delayed wire substitution in any difference, retain the separate $-2M_a+M_{2a}$ at **each** endpoint and the error in (12) with the corresponding moment. The exact $Y$ test used here needs no such approximation.

Equations (26) and (27) identify what is missing with the intermediate terms paid. In particular (20a) gives the signed comparison for two averaged ends, whereas (27) has a single sharp history end. One cannot deduce the latter by summing (20a). The budget for repeated adjacent increments in §6 was stronger than necessary.

For scale, at the first size the sharp target $7.4\cdot10^{-12}z^2$ is $1.15151\cdot10^{-19}$ at $\beta$ and $4.01155\cdot10^{-31}$ at $4096/N^2$. The unrestricted variation allowance $.013$ is about $1.129\cdot10^{17}$ and $3.241\cdot10^{28}$ times those values. Even a vanishing local variance without a comparable scale factor would leave a problem at the lower end. For instance [root 2927, the conditional rough plaquette estimate](../LEAN/aperanton/Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L419) gives for every fixed $0<\delta_0\le4$ constants $R_0,C_0$ depending on it. For $N>2R_0$ take the whole short torus free and the extra factor one. Then
$$
 \|S\|_2^2\le \mathbb E_H(1-h)^2
 \le\delta_0^2/4+4C_0 e^{-t\delta_0/4}.
$$
Indeed $1-h$ is the average of $(2-\chi_p)/2$ over the actual faces, so Jensen and the individual tail bounds suffice. Along any fixed base the norm tends uniformly to zero on late steps by first fixing $\delta_0$ and then decreasing it. This refines the absolute variation estimate to $.08w$ times the smaller of one and the displayed square root at the left coupling. It gives no $D_i$ rate. Applying the same root inside a thin redraw would separately require containment of the specified ball.

On a hypothetical complete upward crossing [R (14a)](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L246) has constant $7447000$, so $7447000\cdot8.04\cdot10^{-12}=.00005987388$ is below $J_0$ by more than $2.19\cdot10^{-8}$ even after the $.052N^{-2}$ and wire costs. It would follow that $K^+_{Y,J}>8.04\cdot10^{-12}$ and the finite maximum exceeds $8.039\cdot10^{-12}$ by (8). There is the same statement with signs reversed for a complete fall. These are **necessary consequences** of those stipulated endpoint changes. Neither change has been established. No failure of the endpoint target follows from the earlier prefix estimates.

### Verification and scope

I checked the arithmetic independently at the minimum size, with $\log N=22\log 2$. The first two widths are $.0962100238\ldots$ and $.1520532166\ldots$, and subsequent widths decrease by concavity. The first $\alpha=.28951727\ldots$, $x=1214323.46\ldots$. In the following integer checks there is no Wilson sampling.

| Identity checked | Inputs | Passing substitutions |
|---|---|---:|
| Alternating histories against (3) | $0\le r,k\le12$, $\lambda=j/10,\ 0\le j\le10$ | 1859 |
| Pair of adjacent counts (15) | Same, $r\ge1$ | 1716 |
| Dyadic formula (18) | Same as (3), including $r=0$ | 1859 |
| Second difference of delayed readings (9) | $c_\lambda=j/10$, $0\le j\le10$, $0\le a\le50$ | 561 |
| Legendre normalization and recurrence coefficients (21) | All degrees $0\le r\le256$ | 257 |

To reproduce the first three, replace a binomial term of order $m$ and count $v$ by $\binom mv j^v(10-j)^{m-v}$ and clear the remaining powers of ten to the maximum order. For (3) use the alternating coefficient immediately after that equation. For (9) put $p=j^a,\ q=10^a$ and compare $2pq^3-3p^2q+p^4$ with $p(2q+p)(q-p)^2$. For (21) multiply the recurrence coefficients by $T^2$ before comparison. The checks concern identities and numerical margins. No integral at the enormous order (6) was numerically evaluated.

The [two-head construction on the physical annulus](../III_WilsonCube_TheTerminalCrossMeasureAndTheConditionalInteriorMode_20261227_23797073A7F5.md#L56) likewise requires one common initial field. The [projected current at the stopped physical time](../III_WilsonCube_ProjectedCurrentAndTheTwoStoppedHeads_20261227_23797073A7F5.md) concerns a different radius and clock. Its projection obstruction is not used as a sign estimate here.

All new results above are finite-volume paper arguments. The cited Lean statements specify the source objects or earlier inputs. I have made no new kernel check and changed no build, root or queue. An expired queue gives no compiler verdict. The [all-rungs input](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125), the [charge and expansion premises of 2908](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1375), the continuum construction and a physical mass gap remain separate open requirements here.
