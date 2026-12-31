# Two real cube tilts and a test of the signed Wilson response by finite histories

**27 December 2026 · III · 01A2B685 · Finite-volume paper**

I continue [the slow-cutoff paper](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md), called R, at `fd7daf63999ff91d732f2b8907cb7530428dfd3d`. Source snapshot for this calculation is `64283a5f702518755c74177c7bdf53a94ba0af63`.

**The uniform $7.4\cdot10^{-12}$ upper bound is open.** I isolate a signed covariance of two specified Wilson histories that would decide it. The covariance uses one fixed pair of real 24-face tilts, a common local acceptance rule and the original conditional redraws. It contains no spectral projections, unknown transfer levels, derivative in the coupling or hitting-time assumption.

* Section 2 removes the tilt interpolation error for both signs at every spectral scale.
* Section 3 controls the projected wire term. Subtracting two specified delayed wire readings leaves an error below $N^{-2800}z^2$. The delayed readings must be kept in the small unresolved range.
* Sections 4–6 give an approximation uniform up to the sharp upper edge. For either sign, a family of finite-history covariances at **one explicit finite order per step** determines the answer within $10^{-15}$. The order is far too large for a practical computation. The proof uses analytic control of the Wilson conditional operator as the coupling varies.
* Section 7 certifies part of the test unconditionally for all admissible endpoints. At $N=2^{22}$ this covers every test of odd order through $321884713$, including both signs.
* Section 8 records the remaining physical inequality, its exact margin and the role of a possible complete crossing.

## 1. The two laws, endpoints and sign

Fix $M=2^j,\ j\ge22$ once and use every $i\ge0$. Write
$$
 c=\frac{11}{6\pi^2},\quad p=\frac{51}{121},\quad t_{-1}=.32957,\quad
 t_i=c[2+i\log2+p\log(2+i\log2)],\quad N=2^iM,\quad U_*=t_i .
 \tag{1}
$$
The coupling varies at this fixed $N$ on $[t_{i-1},t_i]$. Let $H,F$ denote the raw partitions and, in expectations, the associated probability laws on $(N,2N,2N,2N)$ and $(2N,2N,2N,2N)$, using probability Haar and $e^{t\chi}$ per positive face for $\chi=2\operatorname{Re}$ on unit quaternions. Set $A(t)=\log(H^2/F),\ a=1/1000,\ b=1/80$. Every closed subinterval $J=[l,u]$ with $a\le A\le b$ throughout is admitted, including points. Its width is $w<.153$. A complete crossing adds $A(l)=a,A(u)=b$. A first endpoint failure forces a complete crossing by [the mirror audit](WILSON_FIRST_CROSSING_STRIP_AND_SIGNED_COLLAR_SPECTRUM_20261227_01A2B685.md#L15). The converse would require information after the hit.

Let $K$ be the raw symmetric time transfer with both half spatial weights. At times $\pm N/4$ use the complete spatial fields $X,X'$ and the intervening slab through zero. With $L=K^{N/2},\ L'=K^{3N/2}$,
$$
 H=\operatorname{Tr}K^N,\quad F=\operatorname{Tr}K^{2N},\quad
 p_H=\frac{L^2}{H},\quad p_F=\frac{LL'}F,\quad D=\frac{HL'}{FL}.
 \tag{2}
$$
The endpoint densities and likelihood use pointwise kernel products. The common bridge divides its product of step weights by $L(X,X')$. On the full short field $F^*=DH$ means the long slab marginal with the other short bridge filled by the short conditional law, including for tests leaving the slab.

Keep the same fixed record $Z$ of disjoint-link straight spatial products of length $N$ on both ends, including the coarse grid and its loops, with at most $6(2N)^3$ products. Put
$$
 \ell=\mathbb E_H[D\mid Z],\quad Y=D-\ell,\quad Y_0=D-1,\quad Y_V=\ell-1 .
$$
The laws $F^*$ and $\ell H$ share the long wire marginal $F^Z$. Their conditional ratio is $D/\ell$. For any test with these expectations,
$$
 \mathbb E_H[Y f]=
 \int(\mathbb E_{F^*}[f\mid Z]-\mathbb E_H[f\mid Z])\,dF^Z .
 \tag{3}
$$
Use the [original cube](../LEAN/aperanton/Aperanton/ContinuumO4Restoration4D.lean#L644) $h=\sum_{p\subset[0,1]^4}\chi_p/48$, $e_t=\mathbb E_H h$, $f=h-e_t$. The [partition identity](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L64) gives
$$
 U=\mathbb E_H[Yh],\quad V=\mathbb E_H[Y_V h],\quad
 A'=-192N^4(U+V).
 \tag{4}
$$
The full score is $12\sum_x h_x$ since every positive face occurs four times. The two differentiated log partitions have matching coefficient $2\cdot12\cdot N(2N)^3$. A local tilt never replaces this global derivative.

Let $P,Q$ retain respectively the even and odd collars $1+2k<r\le1+2k+2$ of the periodic sup distance $r$ of the link **base** from zero. Each averages its complement with the normalized short conditional law. These are rectangular versions of [the masks](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L173) and [cycle](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L762). Put
$$
 C=PQP,\quad B=I-C,\quad S=Pf,\quad E_z={\bf1}_{[0,z]}(B),\quad
 \beta=(3072\log N/N)^2,\quad d=N/16-1 .
$$
All operators and probability inner products are at the same $t$. The short-field operator $C$ is stationary, self-adjoint and positive, and fixes only constants since both projections must fix a stationary vector and the retained sets are disjoint under a strictly positive density. For $R$ equal to $Y,Y_0,Y_V$ put
$$
 \nu_R(I)=-\int_J\langle R,{\bf1}_I(B)S\rangle_H\,dt,\quad
 S_R(z)=\nu_R([0,z]),\quad
 K_{R,J}^{\epsilon}=\sup_{0<z\le\beta}\frac{(\epsilon S_R(z))_+}{z^2},\quad \epsilon=\pm1.
 \tag{5}
$$
The target is $K_{Y,J}^{+}$. We retain $\nu_{Y_0}=\nu_Y+\nu_{Y_V}$ and take positive part only on the final scalar. A point interval gives zero. Write $m_R=\nu_R([0,1])$. Then
$$
 m_{Y_0}=\frac{A(u)-A(l)}{192N^4},\qquad
 m_Y=m_{Y_0}+\int_J V\,dt,\qquad J_0=\frac{23}{384000}.
 \tag{6}
$$
The sign in the middle expression is plus. On any admissible interval $|m_{Y_0}|\le J_0/N^4$.

I use three estimates from [R §§1–2](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L16). The trace second moment $H\operatorname{Tr}K^{3N}/F^2$ gives $\|R\|_2\le\sqrt{e^{1/160}-1}<.08$ by orthogonal splitting. Since $\|S\|_2\le1$ the integrated variation is below $.013$. The unfiltered absolute wire estimate gives $|V|\le4N^{-990}$. Finally on the centered space
$$
 B\ge g I,\qquad
 g=\frac{\exp[-36 U_*(4N^3+2N^2+N+1)]}{2(8N^4)^2}.
 \tag{7}
$$
This uses the independent lexicographic splice comparison of [R Proposition 1](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L98) at the top coupling. It is solely a finite-volume estimate. In particular $S_R(z)=0$ on $[0,g)$, with $g<\beta$.

## 2. Two fixed positive preparations recover the derivative exactly

Take $s=1/2$. The original two real local tilts have densities $e^{\pm sf}/Z_\pm$ relative to $H$, with $Z_\pm=\mathbb E_H e^{\pm sf}$. Centering changes no normalized law. Each of the 24 couplings changes by $\pm 1/96$, staying positive even at $.32957$.

**Proposition 1.** On each law use the same local acceptance probability
$$
 a_s(f)=\frac{s f}{\sinh(s f)},\qquad a_s(0)=1 .
$$
This uses the initial cube and the single short-law number $e_t$. Conditional on acceptance the respective densities are
$$
 q_\pm=\frac{a_s(f)e^{\pm s f}}{A_s},\qquad
 A_s=\mathbb E_H[s f\coth(s f)],\qquad
 \frac{A_s}{2s}(q_+-q_-)=f .
 \tag{8}
$$
At zero the integrand defining $A_s$ is one. The raw acceptance probabilities are $A_s/Z_+$ and $A_s/Z_-$, each at least $1/\sinh(1)>.85$.

**Proof.** The even and odd parts of $a_s(f)e^{s f}$ are $s f\coth(s f)$ and $s f$. The latter has zero short mean. Also $|s f|\le1$ and $1\le A_s\le\coth(1)<1.314$. This proves every assertion. Equivalently use the indicated weights directly in the original tilted experiments. The acceptance step changes the prepared laws. Claiming (8) for the two bare exponential tilts would omit their nonlinear remainder.

For a bounded common linear operator $T$,
$$
 -\frac{A_s}{2s}\left(\mathbb E_H[R\,Tq_+]-\mathbb E_H[R\,Tq_-]\right)
 =-\langle R,T f\rangle_H .
 \tag{9}
$$
In particular $T=E_z P$ or $E_z C^kP$ gives the exact slopes of the [finite-tilt experiment in R](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L292) without a Taylor error. The factor $A_s$ stays **inside** the coupling integral.

For $T=C^kP$ let $P_\pm$ be the output laws with densities $T q_\pm$ relative to $H$, $p_\pm=dP_\pm^Z/dH^Z$ and $\eta_\pm=\mathbb E_{P_\pm}[D/\ell\mid Z]$. Stationarity and reversibility justify these densities. Conditioning gives
$$
 \mathbb E_H[Y\,Tq_\pm]=\int p_\pm(\eta_\pm-1)\,dF^Z,\qquad
 \mathbb E_H[Y_V\,Tq_\pm]=\int p_\pm\,d(F^Z-H^Z).
 \tag{10}
$$
The tilted output marginal and the conditional denominator in $\eta_\pm$ both matter. A spectral projection is generally not a Markov kernel. Below (10) is used for ordinary nonnegative clock histories, combining their signed coefficients afterwards.

## 3. What the wire correction costs after projection

Use $j_0$ observed wires, $\alpha=\operatorname{arsinh}(1/(8U_*))$, $x=\alpha N$ and $L_0=(4j_0)^{12}$. Omit this section when $j_0=0$, in which case $Y_V=0$.

**Theorem 2.** Uniformly for $t\in J,\ 0<z<1$,
$$
 \|E_zY_V\|_2\le
 4L_0(e^{-3x}+\sqrt z\,e^{-2x})+16L_0^2e^{-4x}.
 \tag{11}
$$
For just the standard straight grid on the two cuts, $j_0=48$, the stronger bound is
$$
 \|PY_V\|_\infty\le
 4(4j_0)^4 e^{-\alpha(13N/2-16)}
 +16(4j_0)^8 e^{-8\alpha(N-2)} .
 \tag{12}
$$

**A single free link.** Given its complement the density is a translate of $e^{b'\chi}$ divided by its Haar integral, $0\le b'\le6t$ by addition of the six quaternion staples. The irreducible SU(2) representation of index $n$ has dimension $n+1$ and character $\sin((n+1)\theta)/\sin\theta$. Its normalized matrix mean for the central density is the scalar $I_{n+1}(2b')/I_1(2b')$ by class integration. Indeed Haar has angular density $2\sin^2\theta/\pi$, and integrating the sine product gives $I_n-I_{n+2}=(n+1)I_{n+1}/b'$ by parts, with $I_k(y)=\pi^{-1}\int_0^\pi e^{y\cos\theta}\cos(k\theta)\,d\theta$. Take limits at $b'=0$.

For $k\ge1$, $I_{k+1}/I_k$ at $2b'$ is the mean of $y$ under density proportional to $e^{2b'y}(1-y^2)^{k-1/2}$ on $[-1,1]$. For example expanding the exponential and integrating even powers by the beta integral gives the normalizer proportional to $(b')^{-k} I_k(2b')$, then differentiate. Integration by parts with exponent $k+1/2$ gives for this mean $r_k$,
$$
 (2k+1)r_k=2b'\mathbb E(1-y^2)\le2b'(1-r_k^2).
$$
Solving yields $r_k\le e^{-\alpha}$. Thus a translated factor or its inverse contracts the mean matrix in operator norm by $e^{-n\alpha}$ or better. A collection of free links, no two in a face, is conditionally independent given all other links, so these gains multiply through even noncommuting products.

**First smoothing.** Expand each of the true wire densities $p_H^Z,p_F^Z$ relative to product Haar into representation indices $n_i$ on the wires, with $m=\sum n_i$. The component is the expectation of the product reproducing kernel $\prod_i(n_i+1)\chi_{n_i}(Z_i\zeta_i^{-1})$ at argument $\zeta$. Its crude bound is $4^m$ by $(n+1)^2\le4^n$. This is the ordinary compact group Fourier expansion, or follows from matrix coefficient orthogonality and density of their span. The estimates below give absolute uniform convergence.

On either time slice an active vertex cannot have only one incident nontrivial wire, by integrating its independent site gauge. The active graph therefore contains a cycle. Every vertex in a connected component has fixed coordinates modulo $N$. A step toggles one of three bits on the $2N$ spatial torus. A cycle has two parallel edges, possibly the two disjoint halves of a periodic line. These are collinear disjoint or separated transversely by at least $N$, so their links are jointly plaquette-disjoint. One can thus select free links of total index at least $2N$. Alternatively color wires by direction and parity of the sum of the two transverse spatial coordinates. In each of six classes all links are plaquette-disjoint, also between the two distant ends. The heaviest class has total index at least $Nm/6$. Choose the better collection for each component of the Fourier expansion. Conditioning off its links gives
$$
 \|\text{component of degree vector }(n_i)\|_\infty
 \le4^m e^{-x\max(2,m/6)} .
 \tag{13}
$$
The gauge argument concerns wire endpoints even if a different wire passes through a vertex, since the inside gauge cancels on that wire.

**Second smoothing.** Now evaluate this same component on the short field's actual wire products. In the selected collection at least half the weighted links are free under one of $P,Q$ since the cuts are outside the central ball. Conditional averaging in that parity gives at least another $e^{-x}$ in (13). To see the multiplication of gains, keep the first-copy kernel and integrate each product matrix on the two independent fields in turn, conditioning off the chosen links in each copy. Fixed matrices between free factors have norm one. For a unit vector $v$ in the range of $E_z$ one has $Pv=v$ and $\|v-Qv\|\le\sqrt z$, by the form of $B$ on the even space. If $Q$ won, split $v=Qv+(v-Qv)$ and charge $\sqrt z$ times (13) for the second part.

There are at most $j_0^m$ index vectors with sum $m$. Through degree 12 the sum of $(4j_0)^m$ is bounded by $(4/3)L_0$ and the remaining tail after the factor $e^{-2x}$ is at most $L_0\sum_{r\ge1}[(4j_0)e^{-x/6}]^r$. Thus each first deviation has sup norm at most $2L_0 e^{-2x}$. For the difference the second smoothing gives the first term of (11). Finally
$$
 Y_V=\frac{p_F^Z-p_H^Z}{p_H^Z}
$$
at the observed products. Replacing the denominator by one costs at most $16L_0^2e^{-4x}$ in sup norm since $p_H^Z\ge1/2$. This proves (11).

For the grid, nonzero degrees start at four. Invariance under the central gauge at each vertex forces the incident sums to be even, and the graph is bipartite. At degree two the only possibility left by the vertex argument is a fundamental winding loop on a two-edge cycle. Multiplying links across a transverse periodic cut by the center element $-1$ preserves the action and negates that loop. After trimming one link at both ends of every grid wire the remaining links are all plaquette-disjoint. At least $5N/8-2$ per wire are free under $P$. If either transverse coordinate is $N$, the radius is constantly $N$. Otherwise the first or last quarter has radius $N/4$, and half the remaining radii are in odd collars. This gives the exponent $m\alpha(13N/8-4)$ after the two integrations. Sum from degree four and pay the squared first deviation as above, obtaining (12).

### 3.1 Uniform $z^2$ accounting

Let $S_V^{[k]}(z)$ denote (5) with $R=Y_V$ and multiplier $(1-\lambda)^k$ inserted. For either sign and **all** $0<z\le\beta$,
$$
 \boxed{|S_{Y_V}(z)-2S_V^{[k]}(z)+S_V^{[2k]}(z)|<N^{-2800}z^2}
 \tag{14}
$$
for any common integer $0\le k\le e^{1.3x}$, or $k\le e^{3x}$ on the grid. Also $|S_{Y_V}(z)|<N^{-2800}z^2$ for $z\ge e^{-1.3x}$, or $z\ge e^{-3x}$ on the grid.

Indeed the squared multiplier $[1-(1-\lambda)^k]^2$ costs at most $\min(k^2 z^2,1)$. After division use $\sqrt z\min(k^2,z^{-2})\le k^{3/2}$ in (11). For general wires the worst exponential is $e^{-.05x}$, multiplied by $4L_0$ and the width. On the grid use (12) and $E_z=E_zP$. For the undelayed assertion insert the indicated smallest $z$ into the decreasing quotients. To check margins,
$$
 x\ge N/(8U_*+1)\ge40000\log_2 N,\qquad L_0\le N^{42}.
$$
Use $\operatorname{arsinh} y\ge y/(1+y)$, $U_*<.43+.16i$, and double $N$ from $2^{22}$. The estimates easily absorb the fixed factors in (11)–(12).

Thus the hidden response can use $S_{Y_0}-2S_V^{[k]}+S_V^{[2k]}$ within the stated error. **The two delayed terms are still present.** The first positive cutoff $g$ in (7) is much smaller than either undelayed threshold. In that intermediate range I use exact subtraction (10) in the main test.

## 4. The physical test without a sharp projector

For nonnegative integers $r,k$ define $n=2r+2k+1$ and
$$
 a_{r,k}=\int_0^1 z^{2r}(1-z)^{2k}\,dz
 =\frac{(2r)!(2k)!}{n!},\qquad
 D_{r,k}=\frac{(2r+1)(2r+2)}{(n+1)(n+2)} .
$$
Let $b_{r,k}$ be the probability law with that integrand divided by $a_{r,k}$. Its second moment is $D_{r,k}$. Set $p_{r,k}=b_{r,k}((\beta,1])$. This last number is the explicit binomial sum $\sum_{j=0}^{2r}\binom nj\beta^j(1-\beta)^{n-j}$, by differentiation in the lower endpoint.

For $0\le v\le1$ and an initial function $G$, form the following histories of the **original** conditionals:
$$
 T_{r,k,v}G=Q C^k (I-vC)^r P G,\qquad
 H_{R,r,k}(t)=
 -\frac1{a_{r,k}}\int_0^1 v^{2k}\,
 \langle T_{r,k,v}R,T_{r,k,v} f\rangle_H\,dv .
 \tag{15}
$$
The two histories have a common odd observation and conditionally independent completions there. The initial signed source in the second can be formed by (8). The factor $I-vC$ means subtracting $v$ times one redraw cycle from the previous reading. It is a contraction in $L^2$ here. Each signed history is a finite linear combination of conditional draws. No signed density is used as a probability.

An equivalent directly observable formula uses the scalar clock readings
$$
 M_{R,j}(t)=-\langle R,C^jP f\rangle_H .
$$
Use (9)–(10) for each clock. Expanding both histories in (15), $PQP=C$ joins them, and integration in $v$ gives
$$
 H_{R,r,k}(t)=
 \frac1{a_{r,k}}\sum_{j=0}^{2r}
 \frac{(-1)^j\binom{2r}j}{2k+j+1}\,M_{R,2k+j+1}(t) .
 \tag{16}
$$
In particular even the term at zero difference order integrates an actual positive number of cycles. The alternating expansion can be numerically ill-conditioned. Equation (15) specifies the signed pairing before expansion.

**Theorem 3.** Put $\mathcal H_{R,r,k}(J)=\int_J H_{R,r,k}(t)\,dt$. Then
$$
 \mathcal H_{R,r,k}(J)=\int_0^1 S_R(z)\,db_{r,k}(z).
 \tag{17}
$$
Consequently $|H_{R,r,k}(t)|<.08$ on the strip. At every odd order the following is a lower test for the target:
$$
 L_{R,n}^{\epsilon}(J)=
 \max_{2r+2k+1=n}
 \frac{(\epsilon\mathcal H_{R,r,k}(J)-.013 p_{r,k})_+}{D_{r,k}}
 \ \le\ K_{R,J}^{\epsilon}.
 \tag{18}
$$
The proof below will give the reverse inequality to any specified accuracy at a single finite order.

**Proof.** On a mode of $B$ with value $\lambda$, the paired multiplier in (15) before normalization and with the overall sign accounted for in $\nu_R$ is
$$
 \int_0^1 v^{2k}(1-\lambda)^{2k+1}(1-v(1-\lambda))^{2r}\,dv
 =\int_\lambda^1 z^{2r}(1-z)^{2k}\,dz .
$$
This substitution proves (17) by Fubini. The normalized multiplier lies in $[0,1]$, proving the pointwise bound without paying the sum of the absolute coefficients of (16). Integrate the signed inequality $\epsilon S_R(z)\le K_{R,J}^\epsilon z^2$ below the cutoff and the unconditional variation bound above. This proves (18). The subtraction $.013p_{r,k}$ is a deterministic price only for the discarded part above $\beta$.

### 4.1 Actual geometric times

The same test can start after any fixed mean $q\ge0$ of a geometric clock supported on $0,1,\ldots$. Put
$$
 G_q=\sum_{j\ge0}\frac{q^j C^j}{(1+q)^{j+1}}=(I+qB)^{-1}.
$$
Use the same clock distribution at every coupling. If $\widetilde M_j=-\langle R,C^j G_qP f\rangle_H$, then **exactly**
$$
 M_{R,j}=(1+q)\widetilde M_j-q\widetilde M_{j+1}.
 \tag{19}
$$
This includes $q=0$, the mean $(N/2048)^2/25$ in [R (14b)](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L259), and a mean $q=1/z$ at any specified positive scale when that same choice is used for the test. It is essential to take the difference in (19). Dropping the second term, or simply carrying a bound on the averaged clock backwards, would not test the original quantity. Alternatively leave the multiplier $G_q$ in place and (17) tests the averaged signed spectrum with exactly the same normalizers. The upper estimates of §§5–6 apply to either calculation since the geometric weight is at most one. The finite-order assertion for unaveraged $M_{R,j}$ needs no infinite clock.

## 5. No missing atom at the cutoff

Pointwise reconstruction from (17) requires care at $z=\beta$. A measure with a positive atom exactly there can invalidate a reconstruction from below. I give a quantitative argument in the original Wilson coupling. It also controls concentration in a narrow moving window, uniformly over the two strip endpoints.

**Lemma 4.** There is an explicit integer $D_*$, specified below using only $N,U_*$, such that for every $0\le z\le\beta$ and $0<\delta<1/4$,
$$
 \big|\{t\in[0,U_*]: \text{a centered spectral value of }B_t
                   \text{ lies in }[z-\delta,z+\delta]\}\big|
 \le 300 U_*\,\delta^{1/D_*}.
 \tag{20}
$$
Here bars denote length. For the applications below one may take $\delta<1/4$ so the interval misses one. In particular none of the integrated measures has an atom on $[0,\beta]$. For $z'\in[0,1]$ within $\delta$ of such a $z$,
$$
 |S_R(z')-S_R(z)|\le24 U_*\,\delta^{1/D_*}.
 \tag{21}
$$
The constants are deliberately conservative. This result uses analyticity of the actual normalized conditional kernel, in addition to stationarity.

### 5.1 A function whose small values detect a slow mode

Let $a_*=96N^4$ bound the absolute short action $\Sigma$, by six positive faces per site and $|\chi|\le2$. Use $\rho=1/(8a_*)$. On the complex disk of radius $\rho$ about any real $t\in[0,U_*]$, integrate the unnormalized density $e^{s\Sigma}$ over the central links to obtain $f_{eo}(s)$ on the even and odd fields. Write $f_e,f_o$ for the two unnormalized marginals and $Z_s$ for the partition. The relative change of each from its positive value at the center of that disk is at most $e^{1/8}-1<.134$. The square roots and reciprocals below therefore have a consistent analytic branch. In fixed probability Haar spaces set
$$
 T_s(e,o)=\frac{f_{eo}(s;e,o)}{\sqrt{f_e(s;e)f_o(s;o)}},\qquad
 \psi_s(e)=\sqrt{f_e(s;e)/Z_s},\qquad
 A_s^*=T_s T_s^{\mathsf T}-\psi_s\psi_s^{\mathsf T}.
$$
The superscript in $A_s^*$ is just a label. The transpose uses **no complex conjugation** in continuation. For real $t$, conjugating by the square roots of the marginal probability densities identifies $T_t$ with conditional expectation of odd functions on the even field. Thus $A_t^*$ is $C_t$ on its centered even space and zero on the constant direction in these coordinates. Outside the even space $B_t$ has eigenvalue one.

The kernel is Hilbert–Schmidt with norm at most $2e^{2U_* a_*}$, and $\|\psi_s\|_2\le2$. Hence $A_s^*$ is trace class with trace norm at most $8e^{4U_* a_*}$. For $0\le z\le\beta<.000125$ put
$$
 d_z(s)=\det(I-A_s^*/(1-z)),\qquad L_*=16e^{4U_* a_*}.
$$
This function is analytic and $|d_z|\le e^{L_*}$. One verification is to expand the determinant in traces of exterior powers. The absolute degree-$j$ term is at most $\|A_s^*/(1-z)\|_1^j/j!$ by the elementary symmetric sum of singular values. Finite-rank approximations of the two Hilbert–Schmidt factors converge in product trace norm, locally uniformly by compactness of the analytic image on smaller disks. The expansion therefore gives the analytic determinant and, on the real line by spectral truncation, the product over eigenvalues.

At zero coupling the Haar conditional operator has only its constant mode, so $d_z(0)=1$. On the real line each factor $1-\lambda_C/(1-z)$ has modulus at most one since $0\le\lambda_C\le1$. A centered value of $B$ in the window of (20) therefore implies $|d_z(t)|\le2\delta$. This uses the parameter $z$ of the window even for its endpoints. No differentiation through eigenvalue collisions is needed.

### 5.2 An explicit real sublevel estimate

Divide $[0,U_*]$ into $m_*=\lceil16U_*/\rho\rceil$ equal intervals of length $h_*\le\rho/16$. Define
$$
 b_1=0,\quad n_j=\lceil L_*+b_j+2\rceil,\quad
 b_{j+1}=b_j+3n_j+1,\qquad D_*=n_{m_*}.
 \tag{22}
$$
The supremum of $|d_z|$ on interval $j$ is at least $e^{-b_j}$. The first case uses $d_z(0)=1$. For the induction interpolate at $n_j$ equally spaced points of the next interval and evaluate in the current one. Cauchy's bound $|d_z^{(n)}|/n!\le e^{L_*}\rho^{-n}$ and the real interpolation remainder give error at most $e^{L_*}8^{-n_j}<e^{-b_j}/2$. The sum of absolute Lagrange weights is at most $(4e)^{n_j-1}<e^{3n_j}$, by the product of the mesh spacings and $\sum_i1/(i!(n-1-i)!)=2^{n-1}/(n-1)!$. This proves the inductive assertion.

If on a fraction $v_*>0$ of a single interval $|d_z|\le2\delta$, select $n=D_*$ points in the closed sublevel set separated by $v_*h_*/(2n)$, for instance by successive length quantiles. The same interpolation estimate inside this interval costs at most $(24/v_*)^n$ in the sum of absolute weights, using $(n-1)!\ge((n-1)/e)^{n-1}$. The error is below $e^{-b_{m_*}}/2$. Thus
$$
 \tfrac12 e^{-b_{m_*}}\le2\delta (24/v_*)^n,\qquad
 v_*\le 96e\,\delta^{1/n}<300\,\delta^{1/n}.
$$
Summing proves (20). On the complementary couplings the two projections in (21) agree on the centered space. Use $.08$ times the exceptional length for their difference paired with $R,S$. This proves (21) for each $J$, including at $\beta$ from either side.

## 6. One finite order, all signs and all interval endpoints

**Theorem 5.** Fix $0<\eta\le10^{-12}$. With $g$ from (7) and $D_*$ from (22) put
$$
 \xi=\eta g^4/100,\qquad
 \delta=\left(\frac{\xi}{40(1+U_*)}\right)^{D_*},\qquad
 m_*'=\left\lceil\frac{100}{\xi\delta^2}\right\rceil,\qquad n_*=2m_*'+1 .
 \tag{23}
$$
For either sign, every admissible interval, and each of the three signed readings,
$$
 \boxed{L_{R,n_*}^\epsilon(J)\le K_{R,J}^\epsilon\le L_{R,n_*}^\epsilon(J)+\eta .}
 \tag{24}
$$
For the upper bound the maximum in (18) can be restricted at this order to
$$
 g-\delta\le \frac{2r+1}{n_*+1}\le\beta-\delta/4 .
 \tag{25}
$$
The lower bound still holds for any restriction. In particular this is a two-sided test of the original quantity. The clock, coupling interval and order are never selected by the sign of an individual spectral component.

**Proof.** Only the upper bound remains. For each $z\in[g,\beta]$ choose $r+k=m_*'$ so the mean $\bar z=(2r+1)/(n_*+1)$ lies in $[z-3\delta/4,z-\delta/4]$. The spacing $1/(m_*'+1)$ permits this since $\delta<g/4$. The variance of $b_{r,k}$ is $\bar z(1-\bar z)/(n_*+2)$. Its mass at distance at least $\delta/4$ from its mean is below $\xi$ by Chebyshev. In particular $p_{r,k}\le\xi$. Off that exceptional set it sees only points of $[0,\beta]$ within $\delta$ of $z$. Equations (17) and (21) give
$$
 |\mathcal H_{R,r,k}(J)-S_R(z)|\le\xi+.026\xi,\qquad
 |D_{r,k}-z^2|\le 2\delta+\xi\le3\xi .
$$
Write $L$ for the restricted maximum. Thus
$\epsilon S_R(z)\le L(z^2+3\xi)+2\xi$.
By (7) and (18), $L\le.013/g^2$. Divide by $z^2\ge g^2$ and use (23) to bound the excess by $\eta$. Below $g$ the reading is zero. This proves (24). It also proves the identity
$$
 K_{R,J}^{\epsilon}=\sup_{n\ {\rm odd}} L_{R,n}^\epsilon(J)
$$
by allowing $\eta$ to decrease. No nonnegative sign on the cross measure was used.

### 6.1 Exactly which endpoints have to be tested

On a step let $\mathcal A=\{t:a\le A(t)\le b\}$. This is a finite union of closed intervals and isolated points. The partitions are real analytic and positive on the real line. Neither $A-a$ nor $A-b$ vanishes identically since $A(0)=0$. For each component $[c,d']$ and each pair $r,k$ define the primitive
$$
 P_{r,k}(v)=\int_c^v H_{Y,r,k}(t)\,dt .
$$
The largest signed rise on that component for sign $\epsilon$ is exactly
$$
 R_{r,k}^{\epsilon}=
 \max_{c\le v\le d'}\left[
 \epsilon P_{r,k}(v)-\min_{c\le s\le v}\epsilon P_{r,k}(s)\right].
 \tag{26}
$$
Continuity of the primitive suffices. This tests the two oriented changes by running minima for the two signs, with endpoints included and zero change allowed. There is no summation of positive increments. Maximize (26) over components, using zero on an empty step. The supremum over admissible $J$ commutes with the finite maximum in (18), since the penalty $.013p_{r,k}$ and $D_{r,k}$ do not depend on $J$.

If a finite mesh is used with the component endpoints included and spacing at most $h_0$, rounding inward costs at most $.16h_0$ in (26), also for an interval shorter than two mesh widths. By (25), $D_{r,k}\ge(g-\delta)^2\ge g^2/2$. Taking $h_0\le\eta g^2/4$ adds less than $.08\eta$ in the normalized test. This is a deterministic estimate of the mesh error only. No values of the Wilson primitives or unknown component endpoints are being reported as computed.

## 7. A range proved on every actual strip

There is a range of (15) that one can settle without an unproved estimate on the long histories. The following uses the true propagation identity, then a separate uniform estimate for the full binomial family extending well past that identity.

**Theorem 6.** Let $n=2r+2k+1$. On every admissible interval the following inequality holds for both directions.
$$
 \left|\mathcal H_{R,r,k}(J)-m_R\right|
 \le .052 n\exp\left[-\frac{(d+1)^2}{2n}\right].
 \tag{27}
$$
The error is zero for $n\le d$. In particular for **all** $r,k$ with
$$
 n\le n_0=\frac{d^2}{14\log N},
 \qquad
 \frac{|\mathcal H_{R,r,k}(J)|}{D_{r,k}}<1.02\cdot10^{-14}.
 \tag{28}
$$
This bound is independent of $\eta$ and of the endpoint values inside the strip. The absolute value in (27)–(28) tests both signs of the final scalar after the two integrations. It does not replace the covariance by a product of two diagonal estimates.

**Proof.** The cell conditional $S$ reads only the first collar. For any $j\le d$, the identity
$\langle R,C^j S\rangle_H=\mathbb E_H[R h]$
holds by conditional propagation. In one projection only free components touching the test need to be updated. Because the bases in a plaquette are at most one sup step apart, the components factor given the kept collars and the touched prefix grows by at most one collar. The reduced update fixes the endpoint test. After $j$ cycles the bounding radius is $3+4j\le N/4-1$. The initial conditional is justified by the same separation. Thus for any polynomial $p$ of degree at most $d$, $\int p\,d\nu_R=p(0)m_R$, as in [R (8)](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L69).

Write the exact multiplier of (17) as
$$
 F_{n,r}(\lambda)=\sum_{j=0}^{2r}\binom nj\lambda^j(1-\lambda)^{n-j}.
$$
It has degree at most $n$ and value one at zero. Substitute $\lambda=\sin^2(\theta/2)$. The result is an even trigonometric polynomial of degree at most $n$. On the line of imaginary part $y$ its modulus is at most
$$
 (|\sin((\theta+iy)/2)|^2+|\cos((\theta+iy)/2)|^2)^n
 =(\cosh y)^n\le e^{ny^2/2}.
$$
Translating the Fourier coefficient integral by the signed distance $|j|/n$ bounds coefficient $j$ by $e^{-j^2/(2n)}$. Truncating at degree $d$ gives a polynomial in $\lambda$ with uniform error at most $2n e^{-(d+1)^2/(2n)}$. The true propagation identity applies to the truncation. Pay the error once against the signed measure and once at zero, each with cost at most $.013$. This proves (27) for all indices, including $r=0$ and $k=0$.

For $n\le n_0$ the exponent is at most $-7\log N$. Since $n_0=N^2(1-16/N)^2/(3584\log N)$, (6), (27) and the unfiltered wire estimate give
$$
 |\mathcal H_{R,r,k}(J)|\le J_0/N^4+4wN^{-990}+.052 n_0 N^{-7}
 <.000060/N^4 .
$$
Also $D_{r,k}\ge2/[(n+1)(n+2)]$. The ratio is bounded by
$$
 .000030\left(\frac1{3584\log N}+\frac{2}{N^2}\right)^2
 <1.02\cdot10^{-14}
$$
already at $N=2^{22}$ and then decreases. At that size $n_0$ lies between $321884714$ and $321884715$, giving the stated last odd order.

There is also a bound independent of the order. For any $D_{r,k}>0$,
$$
 \frac{(\epsilon\mathcal H_{R,r,k}-.013p_{r,k})_+}{D_{r,k}}
 \le \frac{.013\,b_{r,k}([g,\beta])}{D_{r,k}} .
 \tag{29}
$$
Use (7) and the same variation bound above and below the upper cutoff. In particular an individual test cannot violate $7.4\cdot10^{-12}$ unless the beta mass in this interval exceeds $(7.4\cdot10^{-12}/.013)D_{r,k}$. This handles tests concentrated far below the nonstationary spectrum as well as those far above the cut.

**Interpretation.** The estimate (28) applies to normalized smooth averages of the signed cumulative function. It gives no bound of that size on an individual sharp band. The order in (23) need not fall in (28). Even on a hypothetical complete crossing the entire low-order range would pass. Thus the unresolved calculation genuinely requires resolving a narrower spectral interval or estimating its equivalent histories.

### 7.1 A direct bound at the sharp edge

Here is a complementary test at each actual $z$, including $z=\beta$. It keeps the integrated signed current as its center. Only the price of replacing the sharp step by a polynomial uses two positive measurements.

Take real polynomials $p,q$ with **real roots**, $p(z)=q(z)=1,\ p(0)q(0)=0,\ \deg p+\deg q\le d$. Constants are allowed. Define
$$
 \mathcal E_{p,q}(z)=
 \left(\int_J\|p(B)R\|_2^2\,dt
       \int_J\|q(B)S\|_2^2\,dt\right)^{1/2}.
$$
Then
$$
 \boxed{\left|S_R(z)-m_R\right|\le\tfrac12\mathcal E_{p,q}(z).}
 \tag{30}
$$
The two polynomials may be different, and their diagonal values use finite histories on the same short field. For the forgotten case the center is $\Delta_J A/(192N^4)+\int_J V$. It retains this sign even on an interval on which $A$ decreases.

**Proof.** Put $P_0=pq$ and interpolate the step $\mathbf1_{x\le z}$ at its roots by a polynomial $T$ of degree below $\deg P_0$. Include all derivatives through multiplicity minus one. With left roots $u_i<z$ and right roots $v_j>z$, $T(x)/P_0(x)$ on $x\ge z$ lies between zero and $T(z)$. Indeed for simple roots partial fractions give
$$
 \frac{T(x)}{P_0(x)}
 =\prod_i(z-u_i)\prod_j(v_j-z)
 [u_1,\ldots,u_s]\left(\frac{1}{(x-u)\prod_j(v_j-u)}\right).
$$
The brackets denote divided difference in $u$. The function inside has nonnegative derivatives in $u$, decreasing in $x$ on this range, as seen by differentiating the factors. The same holds for its divided difference by the integral formula for repeated differences, obtained by successive fundamental theorems of calculus. Removable ratios at roots are understood by continuity. With no left roots $T=0$. Reflection gives the analogous range $[0,1-T(z)]$ for $(1-T)/P_0$ on the left. Coalescing nodes gives the Hermite case. Hence
$$
 \left|{\bf1}_{x\le z}-T(x)-(\tfrac12-T(z))P_0(x)\right|
 \le\tfrac12 |p(x)q(x)|.
$$
The approximating polynomial has value one at zero by the root there, and value $1/2$ at $z$. Use the signed moment identity for the polynomial. For the remainder factor out $p,q$ in spectral calculus, leaving a multiplier of norm at most $1/2$. Cauchy proves (30).

In particular for either orientation and any $z\ge4096/N^2$ in the band, a violation of $7.4\cdot10^{-12}z^2$ by $\epsilon S_Y(z)$ forces
$$
 \mathcal E_{p,q}(z)>7.65\cdot10^{-12} z^2
 \quad\text{for every such pair}.
 \tag{31}
$$
Indeed $J_0/4096^2<3.571\cdot10^{-12}$, and $4wN^{-990}/z^2$ is below $10^{-16}$ there. This calculation requires no complete crossing. Trial polynomials can use products of factors $(x-u)/(z-u)$ with a root at zero on one side and independent roots on the other. I have no uniform diagonal estimate of this strength. The numerical margin in (31) does not extend down to $g$.

### 7.2 Check with the prescribed geometric wait left in place

For a separate calculation, actually leave the clock of R (14b) in the experiment. Use $q=(N/2048)^2/25$ and an independent deterministic delay $0\le h_0\le\lfloor 2.99\log N/\beta\rfloor$ in full cycles. The signed test (17) now has multiplier
$$
 F_{n,r}(\lambda)(1-\lambda)^{h_0}/(1+q\lambda).
$$
Call the integrated scalar $\widetilde{\mathcal H}$. For $n'=n+h_0\le d^2/(56\log N)$ and every admissible $J$,
$$
 |\widetilde{\mathcal H}-m_R|
 \le .026(2n'N^{-7}+4e^{-639}).
 \tag{31a}
$$
In particular for $\log N\le150$ this gives $|\widetilde{\mathcal H}|/D_{r,k}<6.4\cdot10^{-16}$ for both signs in this range of orders. At $N=2^{22}$ the extra geometric mean is $167772.16$, the longest initial delay here is $365510$, and even with this delay the bound covers odd orders through $80105667$.

**Proof.** The first two factors together have the complex line estimate of (27) with $n'$ in place of $n$, since $|1-\lambda|\le\cosh y$ there. Truncation at degree $\lceil d/2\rceil$ costs at most $2n'N^{-7}$. With $\lambda=\sin^2(\theta/2)$ the last factor is
$$
 \frac{1+2\sum_{j\ge1}\rho_q^j\cos(j\theta)}{\sqrt{1+q}},
 \qquad \rho_q=\exp[-2\operatorname{arsinh}(1/\sqrt q)] .
$$
This follows by summing the geometric series. Its coefficients sum to one at zero. The tail beyond $\lfloor d/2\rfloor$ has modulus at most $2\rho_q^{\lfloor d/2\rfloor+1}\le2e^{-639}$ since $(N/16)\operatorname{arsinh}(10240/N)>639$ at and above the minimum side. Multiply the truncations, use degree $d$ and charge the remainder twice as in (27). This proves (31a). For the normalized bound use $e^{-639}N^4\le e^{-39}$ in the specified range and $D_{r,k}\ge 2/[(n+1)(n+2)]$.

The pole error bound in (31a) is a **constant** as $N$ tends to infinity. The size restriction on its numerical consequence is essential to this proof. The clock-zero estimate (28) and exact recovery (19) have no such upper restriction on $N$.

## 8. The remaining physical inequality and the numerical gap

Here is a single sufficient lemma in terms of (8), (10), (15) and (26), with no spectral cutoff in the **observable**. Use $\eta=10^{-15}$ in (23). For each fixed base and step take the order $n_*$ there. Restrict $r,k$ by (25) and $2r+2k+1=n_*$. Denote by $R_{r,k}^+$ the largest rise (26) over the admissible components of this step.

**Missing signed history bound.** Prove on the actual Wilson law
$$
 \boxed{
 R_{r,k}^{+}\ \le\ .013p_{r,k}
       + 7.399\cdot10^{-12}\frac{(2r+1)(2r+2)}{(n_*+1)(n_*+2)} .}
 \tag{32}
$$
This compares an integrated covariance of two explicit, signed redraw histories with a known scalar. The same formula with the opposite orientation would control negative response. Only the plus inequality is required for the proposed $K_J$ test. The $10^{-15}$ margin is for (24), using exact component extrema. If using the mesh in §6.1, subtract another $.08\eta$ from the coefficient. A proof can also use a smaller independently justified order if it certifies its edge error.

There are three ways of assessing how much remains.

1. Equations (18) and (24) put the exact target within $10^{-15}$ of the finite maximum. A single test at **any** order above $7.400\cdot10^{-12}$ after normalization and the explicit tail deduction would refute it. Conversely (32) suffices for the original bound. Without any margin, (18) tested at every odd order with coefficient $7.400\cdot10^{-12}$ is necessary and sufficient. That equivalence alone supplies no evidence that the inequalities hold.
2. The proved short range (28) is below $1.02\cdot10^{-14}$, over 725 times smaller than the target. The independent bound left for arbitrary unresolved orders is (29), or for the sharp band $|S_Y(z)|\le.013$ above $g$. At $N=2^{22}$ the following are arithmetic costs of the latter estimate. No measured Wilson values enter.

| $z$ | Required $7.4\cdot10^{-12}z^2$ | Ratio of $.013$ to the requirement |
|---|---:|---:|
| $\beta=0.0001247437792\ldots$ | $1.15151\cdot10^{-19}$ | $1.129\cdot10^{17}$ |
| $4096/N^2=2.3283064\cdot10^{-10}$ | $4.01155\cdot10^{-31}$ | $3.241\cdot10^{28}$ |
| $g$ from (7) | $7.4\cdot10^{-12}g^2$ | $.013/(7.4\cdot10^{-12}g^2)$ |

3. By [R (14a)](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L246), an actual complete upward crossing would have $K_{Y,J}^+>8.04\cdot10^{-12}$. The same arithmetic for a complete reversed interval applies to $K_{Y,J}^-$. If a complete upward crossing occurred, (24) would force a **finite Wilson history** in the remaining range with normalized positive excess above $8.039\cdot10^{-12}$, more than $6.39\cdot10^{-13}$ above the proposed cap. The coefficient in R alone supplies no such interval or example. The proof of (28) shows why the many lower orders do not settle its existence.

The uniform accuracy in (24) comes from the explicit finite-volume cutoff and the moving-edge estimate (20), with the exact wire sign included. The alternative in (14) is a uniform approximation to a **difference** of wire responses. It does not bound the undelayed divided term below the stated exponential scale. A small worst-case common component of a redraw is not used to infer failure.

**Arithmetic checks.** For $0\le r,k\le12$ and $\lambda=j/10$, $0\le j\le10$, I checked the two multipliers of (16) and (17) by integer arithmetic in 1859 substitutions. A reproducible check multiplies by $10^n$, summing $(-1)^i n\binom{n-1}{2r}\binom{2r}i(10-j)^{2k+i+1}10^{2r-i}/(2k+i+1)$ for $0\le i\le2r$ against $\sum_{i\le2r}\binom ni j^i(10-j)^{n-i}$. This checks the signs and index shift in the identity. The Wilson covariance remains unevaluated.

Everything above concerns the finite Wilson laws. The [innovation-bias paper](WILSON_INNOVATION_BIAS_AND_TRANSPORT_OF_THE_SPECTRAL_CAP_20261227_E279DD_6F42.md) tests the physical time transfer. Its rank and smaller-size hypotheses are not assumed in the conditional histories. The [older prefix result](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L295) uses a different normalization and admits much smaller defects. No new Lean check, build or root is claimed. The earlier expired queue gave no compiler verdict. The [all-rungs cold input](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125), the charge and expansion premises of [2908](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1375) and the physical continuum gap remain open here.
