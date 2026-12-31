# What the signed Wilson cube remembers after a collar redraw

**27 December 2026 · III · 01A2B685 · Finite-volume paper proof**

This continues [the first crossing paper, §§4–5](WILSON_FIRST_CROSSING_STRIP_AND_SIGNED_COLLAR_SPECTRUM_20261227_01A2B685.md#L185), called S. I use [the signed cube paper](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L79), called W, for the cut conventions. My source snapshot is `54d5c6278c1947b419dfff15a6b0f3407bda9171`. All estimates developed here are on paper.

**Status.** The uniform $K_J\le7.4\cdot10^{-12}$ remains open. I get the following results on its actual probability space.

* The usual proof by a common probability component of either conditional redraw encounters a quantitative obstruction. Even on gauge-invariant outputs, with the prescribed wires held fixed, the component has mass at most $\exp[-c N^4/(1+t)^2]$. The exponent already exceeds 200000 at the minimum size. This is unconditional. It limits a particular proof of mixing.
* A one-sided test after a random number of stationary cycles has coefficient $7939000$, with no division by $.989$. A bound of $7.54\cdot10^{-12}$ for this easier test would suffice. I give finite real local-source tests of the signed quantity with an error proportional to $z^2$ down to zero. The refined test in §4.1 allows $8.04\cdot10^{-12}$ at clock zero or $7.54\cdot10^{-12}$ after a geometric wait of mean $N^2/(25\cdot2048^2)$.
* There is a second way to see the obstruction on a putative crossing. A **single pair of real local tilts** must give a signed signal simultaneously after every integral number of cycles through $\lfloor (N/16-1)^2/(12\log N)\rfloor$. This statement requires no spectral postselection. It holds even for each history of the straight coarse grid. The witness concerns the forgotten conditional, including its normalizers.
* Reflection positivity and many translated insertions give an independent bound on the signed response in terms of the low spectrum of the **same** endpoint likelihood. I give its quantitative consequence on a crossing and a variance floor for sampling the joined signed product.

The last two crossing consequences are necessary conditions. None of them supplies an independent upper estimate by assuming the two hits.

## 1. Which intervals and which two laws

Set $a=1/1000,\ b=1/80$ and fix $M=2^j,\ j\ge22$ once. For every $i\ge0$ use
$$
 c=\frac{11}{6\pi^2},\quad p=\frac{51}{121},\quad t_{-1}=.32957,\quad
 t_i=c[2+i\log2+p\log(2+i\log2)],\qquad N=2^iM .
 \tag{1}
$$
Throughout the step $[t_{i-1},t_i]$ hold $N$ fixed. Its width is below $.153$ by concavity of the logarithm, checking the initial step and the increment starting at $i=0$. Write $v=(2N)^3$. For probability Haar and one weight $e^{t\chi}$ per positive face, $\chi=2\operatorname{Re}$ on unit quaternions, let $H,F$ denote the raw partitions with periods $(N,2N,2N,2N)$ and $(2N)^4$ respectively. Use the same subscripts for their normalized laws. The [defect](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L64) is $A(t,N)=\log(H^2/F)$.

An **admissible interval** is any closed $J=[l,u]$ in a step with $a\le A(t,N)\le b$ throughout. Put $w=u-l$ and $T=l$. Zero width gives zero integrated response. A **complete crossing** additionally has $A(l,N)=a,\ A(u,N)=b$. In particular the proposed upper theorem may be tested before completion on the same step. A first failure means the first index with $A(t_i,N)>b$. At $i>0$ use the preceding success at $N/2$ and [the mirror theorem](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L922) at $t_{i-1}$, giving $(32/5)b^2=a$. At $i=0$ the [side-two estimate and iteration in W](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L36) give at most $(5/32)(124/125)^{M/2}<a$. Continuity gives the first upper hit and the preceding last lower hit. The converse need not hold because a step can return below the bar. No monotonicity in $t$ enters.

Let $K$ be the symmetric time transfer with half spatial weights on both sides and the intermediate time links integrated with Haar. Thus $H=\operatorname{Tr}K^N,\ F=\operatorname{Tr}K^{2N}$. Positivity follows by character expansion, gauge averaging and multiplication on both sides by the half weight. On the common slab through zero with ends $X,X'$ at $-N/4,N/4$, put $B_*=K^{N/2}, C_*=K^{3N/2}$. The two endpoint densities and their likelihood are
$$
 \frac{B_*(X,X')^2}{H},\qquad \frac{B_*(X,X')C_*(X,X')}{F},\qquad
 D=\frac{HC_*}{FB_*}.
 \tag{2}
$$
The products here are pointwise. The shared inside conditional uses the product of step weights divided by $B_*$. On the **entire short field** put $F^*=DH$. In probability expressions this means multiplication of the normalized short law by $D$. It restores the long slab marginal and fills the remaining short bridge by its short conditional. An observable leaving the slab is tested under that specified extension. Equivalently first average it given both ends under $H$, then change the endpoint law.

Keep the same observation $Z$ on both ends, the ordered products on the fixed disjoint-link straight spatial wires of length $N$, including the coarse grid and hence its loops. Let $\ell=\mathbb E_H[D\mid Z]$ and $H^*=\ell H$. Both $F^*,H^*$ have marginal $F^Z$. Their conditional likelihood ratio is $D/\ell$. With the [24-face unit cube](../LEAN/aperanton/Aperanton/ContinuumO4Restoration4D.lean#L644) $h=h_0=\sum_{p\subset[0,1]^4}\chi_p/48$ put
$$
 \begin{aligned}
 Y&=D-\ell,\quad Y_0=D-1,\quad Y_V=\ell-1,\\
 U&=\mathbb E_H[Yh]=\mathbb E_{F^Z}[\mathbb E_{F^*}(h\mid Z)-\mathbb E_H(h\mid Z)],\qquad
 V=\mathbb E_H[Y_Vh],\\
 A'&=-192N^4(U+V),\qquad J_0=\frac{b-a}{192}=\frac{23}{384000}.
 \end{aligned} \tag{3}
$$
Indeed each plaquette occurs in four translates, so $\Sigma=\sum_p\chi_p=12\sum_x h_x$. The count is $2\cdot12Nv=192N^4$ after differentiating both log partitions. The derivative of a normalized expectation of $f_t$ under either original torus is $\mathbb E\partial_t f_t+\operatorname{Cov}(f_t,\Sigma)$ on **that** torus. Under a conditional law the same formula uses its own conditional centering. Differentiating a moving projection, wire marginal or likelihood also requires its derivative when it occurs. We never differentiate a spectral cutoff in $t$. For example the physical transfer formula in [S §5.1](WILSON_FIRST_CROSSING_STRIP_AND_SIGNED_COLLAR_SPECTRUM_20261227_01A2B685.md#L294) uses $2N\sum_{j>0}(p_j-q_j)\partial_t\log\rho_j$ with $p_j=\rho_j^N/\sum\rho^N,\ q_j=\rho_j^{2N}/\sum\rho^{2N}$. The derivative of the vacuum normalization cancels. No speed bound on these ratios is implicit in (3).

Write $\sigma^2=e^{A/2}-1$. With eigenvalue ratios $\rho_j$ and $x=\sum_{j>0}\rho_j^N,\ y=\sum_{j>0}\rho_j^{2N}$ one has
$$
 \|Y\|_2^2\le\|Y_0\|_2^2=\frac{H\operatorname{Tr}K^{3N}}{F^2}-1\le \sigma^2,
 \qquad .0005\le x<.00629 .
 \tag{4}
$$
Indeed $e^A=(1+x)^2/(1+y)$, $\sum_{j>0}\rho_j^{3N}\le y$, $y\le\min(x,x^2)$ and $2x(1-x)\le A$. First use $x\le e^A-1$ to select the small branch.

For reference, [W §§3.1–3.4](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L153) give
$$
 \|\ell-1\|_\infty\le 4N^{-990},\qquad
 192N^4\int_J |V|\,dt\le32 b N^{-786}.
 \tag{5}
$$
The absolute bound follows by conditioning on all other links of the field off one wire. Its links are conditionally independent. In blocks of $d_t=\lceil6\pi^2t/\log(3/2)\rceil$ links, distributing a product rotation among prefixes gives log-density curvature at least $-12t/d_t$, hence ratio at most $3/2$. Centered convolution multiplies the sup errors. On (1), $d_t\le66+24i$ and $N/d_t\ge1000\log_2 N+1$. Reveal disjoint products successively, using the complement bound each time, also with $h$ fixed. The joint density relative to product Haar is in $1\pm N^{-990}$ even for $6v$ products. This holds for both tori and the third torus of period $3N$ in (4). Dividing gives the first bound. Even that absolute bound implies the second displayed inequality at these sizes. In particular
$$
 m_Y=-\int_J U\,dt,\quad m_{Y_0}=\frac{A(u,N)-A(l,N)}{192N^4},
 \quad |m_Y-m_{Y_0}|\le4wN^{-990}.
 \tag{6}
$$
On a crossing $N^4m_{Y_0}=J_0$ exactly. The earlier conservative hidden threshold $J_-=(.0115-10^{-6}/80)/192$ is smaller.

## 2. Exact spectral experiment and its very small lower cutoff

At fixed $t$ use $L^2(H)$ on the short rectangle. The base of an outgoing link determines its periodic sup radius $r$. Let $P,Q$ average conditionally retaining, respectively, the even and odd members of
$$
 1+2j<r\le 1+2j+2,\qquad j=0,1,\ldots .
$$
All omitted links are drawn from the normalized conditional Wilson law. Compare [the masks](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L173) and [the cycle in 2918](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L762). Here the periods are rectangular. Define
$$
 C=PQP,\quad B=I-C,\quad E_z={\bf1}_{[0,z]}(B),\quad
 S=P(h-\mathbb E_Hh),\quad d=N/16-1,\quad B_N=(3072\log N/N)^2 .
$$
Conditioning on everything outside radius one gives the same $S$ since its conditional mean uses only the first collar. $C$ and $B$ are positive self-adjoint contractions. $C$ is a stationary reversible Markov operator. Equality of the projection norms at a fixed vector of $C$ forces it to be measurable in both disjoint retained sets. Equivalence with product Haar makes such a vector constant. Centering thus removes the atom at zero.

For $R=Y,Y_0,Y_V$ use exactly
$$
 \nu_R(L)=-\int_J\langle R,{\bf1}_L(B)S\rangle_H\,dt,\qquad
 S_R(z)=\nu_R([0,z]),\qquad
 K_J=\sup_{0<z\le B_N}\frac{(S_Y(z))_+}{z^2}.
 \tag{7}
$$
Thus $\nu_{Y_0}=\nu_Y+\nu_{Y_V}$, the joined, forgotten and retained terms of S. Positive part is applied only after both integrals. By (4) and orthogonality $\|\nu_Y\|_{\rm TV},\|\nu_{Y_0}\|_{\rm TV}\le .153\sqrt{e^{1/160}-1}<.013$, and $\|\nu_{Y_V}\|_{\rm TV}\le4wN^{-990}$. These norms price remainders. Measurability follows by conjugation to Haar, polynomial approximation for continuous multipliers, then bounded monotone limits.

For every polynomial $f$ of degree at most $d$,
$$
 \int f\,d\nu_R=f(0)m_R,\qquad m_R=-\int_J\mathbb E_H[Rh]\,dt .
 \tag{8}
$$
For $(1-\lambda)^j$ the pairing is unchanged through $j$ cycles. Given the kept collars the free components factor because every face has link bases within one sup step. In an update of a prefix, integrate just those free components meeting its support. This smaller conditional expectation fixes the cut test and is self-adjoint. Starting at radius 3 the reached radius is at most $3+4j\le N/4-1$. This argument applies to every function of the local cell, and every square-integrable test of the ends, before integrating in $t$.

**Proposition 1 (an independent bound at fixed volume).** Put
$$
 n=8N^4,\quad L=4N^3+2N^2+N+1,\qquad
 g_J=\frac{\exp(-36uL)}{2n^2}.
$$
Then all three measures vanish on $[0,g_J)$. In particular
$$
 K_J\le .013/g_J^2 .
 \tag{9}
$$
This very poor bound is useful for the uniform error in §5. One cannot divide (5) by arbitrarily small $z^2$ and call the result negligible.

**Proof.** Order the sites lexicographically with periods $2N,2N,2N,N$ from slow to fast. Between independent short fields swap the outgoing links at one site at a time. A prefix boundary crosses at most $2L$ positive edges. For each direction only one prefix of slower coordinates can have a partial line, with at most two crossings per faster-coordinate tuple. A mixed plaquette has bases $x,x+\mu,x+\nu$ and requires a crossed edge from $x$. There are at most $3\cdot2L$ such plaquettes.

Delete those $m$ mixed faces. The resulting normalized law $H_0$ factors across the prefix and complement. Each deleted character has mean zero under it. For a crossed edge $x\to x+\mu$ flip the center gauge at $x+\mu$ on the component containing the outgoing link there and excluding the base $x$. This flips just one link of that face and preserves every undeleted face. For the sum $c_*$ of deleted characters Jensen gives $Z_*=\mathbb E_0 e^{tc_*}\ge1$. The splice has law $H_A\otimes H_{A^c}$ for prefix $A$. Relative to $H$ its density is
$$
 \frac{\mathbb E_0(e^{tc_*}\mid A)\mathbb E_0(e^{tc_*}\mid A^c)}{Z_* e^{tc_*}}
 \le e^{6tm}\le e^{36tL}.
$$
For $f=Pf$ each swap fixes $f$ or fixes $Qf$. A nonzero change therefore equals that of $f-Qf$. Telescope, square by Cauchy, and compare the two splices at each move to $H$. This yields
$\operatorname{Var}_H f\le2n^2e^{36tL}\|f-Qf\|_2^2=2n^2e^{36tL}\langle f,B f\rangle$. On $\ker P$ the eigenvalue is one. This proves (9) with no assumption on a physical mass.

## 3. A quantitative obstruction to a uniform overlap argument

A concrete way one might try to make (9) useful is to minorize one conditional redraw by a common law of mass at least $B_N$. For instance if the law of the odd field given every even input dominates $\epsilon\pi$, conditional variance of any even test given the odd output, averaged under stationarity, is at least $\epsilon$ times its variance. Indeed one can reveal an independent Bernoulli choice of the common part, on which the output contains no information about the input. This gives $B\ge\epsilon$ on centered even functions. The reverse orientation gives the same conclusion by adjunction. A value above $B_N$ would kill the whole band.

**Theorem 2.** For either orientation, even when the output is reduced to gauge-invariant plaquette traces, the common mass for this method satisfies
$$
 \epsilon\le\exp\left[-\frac{N^4}{64\cdot32^3}
 \frac{(.08^4/2)^2}{2\cdot225^2(1+t)^2}\right]<e^{-200000}.
 \tag{10}
$$
The exponent in magnitude grows faster than $2\log N$ on the whole schedule. The example also works for the output marginal of this redraw with the original ends or wires prescribed consistently. This is a bound on **one conditional kernel**. It implies neither an upper bound on the spectral gap of $B$ nor a sign for (7).

### 3.1 A two-link calculation

Freeze the other links and vary two links of one square. Use orthonormal infinitesimal quaternion rotations $X_i,Y_j$, $1\le i,j\le3$, on the two copies of the unit sphere group. Suppose the normalized conditional density $p_*$ has log $L_*$ with
$$
 |X_i^2L_*|, |Y_j^2L_*|, |X_iY_j L_*|\le 13(1+t)=D_* .
$$
A single rotation is by a unit imaginary quaternion. For $f$ containing the normalized trace $w_p=\chi_p/2$ of this square with coefficient $a_*$, all remaining terms depending on at most one of these links, put $A_{ij}=X_iY_j f$. The trace is a Euclidean pairing of two unit four-vectors after orthogonal coordinate changes. Its matrix of mixed derivatives is the pairing of the two tangent frames. Hence
$\sum A_{ij}^2=a_*^2(2+w_p^2)$, by taking the trace of the product of the two tangent projections. Each of $A_{ij}, X_i A_{ij}, Y_j A_{ij}, Y_j X_i A_{ij}$ is bounded by $|a_*|$.

Haar integration by parts gives $\mathbb E(X_i L_*)^2\le D_*$ and $\mathbb E(X_i L_*)^4\le3D_*^2$ by differentiating the first and third powers against $p_*$. The same holds for $Y_j$. Two integrations by parts now give, for any fixed shift $b_*$,
$$
 2a_*^2\le\mathbb E\sum A_{ij}^2
 =\mathbb E\left[(f-b_*)\sum_{ij}p_*^{-1}Y_jX_i(p_* A_{ij})\right].
$$
The sum has $L^2$ norm at most
$9|a_*|(1+2\sqrt{D_*}+(1+\sqrt3)D_*)<450 |a_*|(1+t)$ for $a_*\ne0$. Thus
$$
 \operatorname{sd}(f)\ge |a_*|/[225(1+t)] .
 \tag{11}
$$
For the unmodified Wilson law six incident faces cost at most $12t$. The same hypotheses hold if the cell is tilted by $s h$ for $|s|\le t/8$, or one adds a log factor $\log(1\pm a w_p)$ with $0\le a\le1/2$ to the unmodified law. Indeed for the latter the extra second derivatives cost at most 2. Convex combinations of those log factors satisfy the same bound.

### 3.2 Testing the actual conditional law

Use time as the positive normal direction and take planes of constant time $r$ in $[N/8,3N/16)$ with $r$ divisible by four. These are first layers of odd collars on the flat patch with transverse coordinates in $[-N/16,N/16)^3$. At every fourth site in each transverse coordinate take a square in directions 1 and 2, starting at the lower corner of each four-site block. There are $m=N^4/(64\cdot32^3)$ squares, separated so no plaquette reads links of two selected squares. For the reverse orientation take $r\equiv2\bmod4$. In either case the preceding two layers have the input parity. All selections stay away from both cuts and the center.

Hold the input field fixed except for the four tangential links $g_e$ of each corresponding square at time $r-1$. Set its forward time links to the identity. In the **conditional output density** the only factors reading these input variables are
$$
 \prod_e e^{t\chi(g_e U_e^{-1})},
$$
where $U_e$ are the output tangential links at $r$. In fact all spatial neighbours on the preceding plane and the inward normal faces are in the input. Input-only factors cancel from the conditional law. The remaining density $q$ is the Wilson weight with these incoming factors removed, including all other fixed conditions. The conditional denominator $Z(g)$ is the integral of $q$ times the displayed product.

For each sign mix the inputs using probability proportional to
$Z(g)\prod_i(1\pm w_i(g)/2)\,dg$, with Haar on these links and $w_i$ the normalized square traces. This is a test of a uniform minorization, with both input mixtures allowed. The factor $Z(g)$ is essential. After integrating $g$ the two output laws have densities
$$
 q_\pm=\frac{q\prod_i(1\pm a w_i(U))}{Z_\pm},\qquad
 a=R_1(t)^4/2,\qquad R_1(t)=\frac{\int \chi e^{t\chi}}{2\int e^{t\chi}} .
$$
Each independent central convolution multiplies the fundamental matrix by $R_1$, also for inverse edges. Monotonicity by variance and the Haar series give $R_1(t)\ge .32957 e^{-2(.32957)}/2>.08$. All conditional densities are positive continuous. Thus a common minorization holding almost everywhere extends to these input choices by continuity against continuous tests and full support. One may first condition on the exterior, including the fixed endpoints, then average unobserved output variables. Endpoint reweightings in (2) do not touch these incoming factors.

Interpolate the two unnormalized output densities by their geometric powers $1-s,s$ for $0\le s\le1$. The second derivative of the log partition is the variance of $\sum_i 2\operatorname{artanh}(a w_i)$. Given all links except two in each square, those pairs are conditionally independent. By (11) and the derivative lower bound $2a$ (use two independent copies for variance), this variance is at least $4m a^2/[225^2(1+t)^2]$. The midpoint deficit of a function with second derivative at least $c_0$ is at least $c_0/8$. Exponentiating gives the affinity bound (10). The density ratio of the two mixtures reads only the selected **gauge-invariant traces**, so their affinity is unchanged by this reduction. Any shared subprobability of the kernels is dominated by both mixtures and its mass is at most their affinity. Finally $t_i<.43+.16i$ gives exponent above $298000$ at $M=2^{22},i=0$ using the upper bound $.43$ and at least a factor eight growth per step. This proves (10).

This argument uses no fine-field refill price. It explicitly tests the output of the same conditional update. Replacing its worst-case minorization by a statement about one particular signed direction remains possible.

## 4. A sharper one-sided test after actual histories

Let $b_*=B_N$, $p_*=N/1024$, $r=31p_*$. For any **common** independent nonnegative integer clock $K_c$ let
$$
 W_c(\lambda)=\mathbb E(1-\lambda)^{K_c},\qquad
 S_R^c(z)=\int_{[0,z]}W_c\,d\nu_R,\qquad
 K_{J,c}=\sup_{0<z\le b_*}\frac{(S_Y^c(z))_+}{z^2}.
$$
The clock law is fixed across all $t$ and both readings, so $W_c$ acts on the signed measure **after** integration in $t$. It implements ordinary stationary redraws, $W_c(B)=\mathbb E C^{K_c}$. In particular $K_c=0$ recovers (7).

**Theorem 3.** Whenever $\mathbb E K_c\le5.99\log N/b_*$,
$$
 K_{J,c}\le K_J,\qquad
 \boxed{N^4m_Y\le7939000 K_{J,c}+.052 N^{-8}.}
 \tag{12}
$$
For every such clock, on a complete crossing there is a common $0<z\le b_*$ with
$$
 S_R^c(z)>\frac{J_0}{2N^4}+3.7\cdot10^{-12}z^2
 \qquad(R=Y,Y_0).
 \tag{13}
$$
The $z$ can depend on the clock. The first inequality in (12) has no converse here. A sufficient upper test on a later clock can exclude crossings without establishing the proposed upper bound on every $K_J$.

**Coefficient audit.** For $L_j$ the Legendre polynomials with $L_j(1)=1$, set $T_*=r(r+1)$ and
$$
 f(z)=\sum_{j<r}(2j+1)(1-j(j+1)/T_*)^2 L_j(1-2z),\quad
 q=f^2/\int_0^1 f^2,\qquad F_0(z)=\int_z^1 q(y)\,dy .
$$
For clarity, the recurrence gives the coefficient of $L_j$ in $zf$ as
$2(2j+1)(T_*-1-2j(j+1))/T_*^2$ for $j<r$, and $-2r^3/T_*^2$ at $r$. With $\int L_j(1-2z)^2 dz=1/(2j+1)$ on the unit interval this gives
$$
 \int z^2f^2=\frac4{T_*^4}\left[\frac{r^2(r^4+r^2+1)}3+\frac{r^6}{2r+1}\right],
 \qquad \int f^2\ge T_*/5-r.
$$
The latter follows from left sums with widths $2j+2$ in $j(j+1)$, losing at most $r$ on replacement by $2j+1$. The finite sums for the former are in [S (12)](WILSON_FIRST_CROSSING_STRIP_AND_SIGNED_COLLAR_SPECTRUM_20261227_01A2B685.md#L231). As $r\ge126976$, division gives $\int z^2q<6.668/r^4<7939000/N^4$.

Use the first-kind Chebyshev polynomial $T_p$ and set
$$
 L(z)=\left[\frac{T_{p_*}((1+b_*-2z)/(1-b_*))}{T_{p_*}((1+b_*)/(1-b_*))}\right]^2,\qquad
 F_1(z)=F_0(z)L(z).
$$
Here $b_*\le .000124744<.000125$, $F_1(0)=1$, $\deg F_1=2r-1+2p_*=d$. Above the cutoff $|F_1|\le4N^{-12}$ because the denominator before squaring is $\cosh(2p_*\operatorname{artanh}\sqrt{b_*})\ge N^6/2$. The old test averaged $qL$ with integral greater than $1-4\sqrt{6.668}/[31^2(1-b_*)]>.989$, from the tangent bound on $L$. The new test uses the derivative of a product.

On $[0,b_*]$ put $\cosh\theta=(1+b_*-2z)/(1-b_*)$. Then
$$
 -L'/L=\frac{4p_*\tanh(p_*\theta)}{(1-b_*)\sinh\theta}
 \ge\frac{2p_*\tanh(2p_*\operatorname{artanh}\sqrt{b_*})}{\sqrt{b_*}}
 \ge\frac{5.99\log N}{b_*(1-b_*)}.
$$
Use the decreasing functions $\tanh(p_*\theta)/\theta$ and $\theta/\sinh\theta$, with their limiting values at zero. The last comparison uses $p_*\sqrt{b_*}=3\log N$, $\tanh(6\log N)\ge1-2N^{-12}$. Also $-W_c'/W_c\le\mathbb E K_c/(1-z)$ since the weights $(1-z)^{K_c}$ downweight larger values. Thus $G=F_1/W_c$ is decreasing on this interval and $0\le G\le F_0$.

By (8), up to absolute error $.052N^{-12}$ for $Y,Y_0$,
$$
 m_R=G(b_*) S_R^c(b_*)+\int_0^{b_*}[-G'(z)]S_R^c(z)\,dz + \text{error}.
 \tag{14}
$$
These are positive averaging weights of mass one and second moment $2\int_0^{b_*}zG(z)\,dz\le\int_0^1 z^2 q(z)\,dz$. Applying the same Stieltjes formula with $W_c$ to $S_Y$ on $[0,z]$ gives $S_Y^c(z)\le K_J z^2$. This proves (12). On a crossing, if $S_{Y_0}^c(z)\le.501J_0/N^4+3.7\cdot10^{-12} z^2$ everywhere below and at the cutoff, then $.499J_0\le 3.7\cdot10^{-12}\cdot7939000+.052N^{-8}$, false. Transfer the strict excess to $Y$ using (5) with the spare $.001J_0/N^4$. This proves (13).

For ease of reproducing the margin the following entries use the displayed upper coefficients, before the negligible tail and wire additions.

| Test | Upper cost for $N^4m_Y$ |
|---|---:|
| S (12a), $7.4\cdot10^{-12}$ | $.000059402022245$ rounded up |
| (12), $7.4\cdot10^{-12}$ | $.0000587486$ |
| (12), $7.54\cdot10^{-12}$ | $.00005986006$ |
| Required joined value on a complete crossing | $.000059895833333\ldots$ |

Even the third row leaves more than $3.57\cdot10^{-8}$ after $.052N^{-8}+4wN^{-986}$. The numerical cutoff gives a maximum deterministic clock 732244 at $N=2^{22}$, compared with $d=262143$. These are integer and real arithmetic checks, independent of any Monte Carlo value.

### 4.1 A longer clock and a better constant at clock zero

There is room to spend fewer degrees on the discarded tail. One can use the saving in two different ways.

**Corollary 3A.** For every admissible $J$, if $\mathbb E K_c\le2.99\log N/b_*$, then
$$
 N^4m_Y\le7447000 K_{J,c}+.052 N^{-2}.
 \tag{14a}
$$
In particular even $K_J\le8.04\cdot10^{-12}$ would suffice to exclude a crossing. The original proposed $7.4\cdot10^{-12}$ remains a stronger hypothesis.

**Proof.** Take $m=N/2048\ge2048$ and use $p_*=m,\ r=63m$ instead. The degree remains $d$. Now $2m\sqrt{b_*}=3\log N$, giving tail $4N^{-6}$ after squaring and the stated bound on the allowable clock mean by the same logarithmic derivative calculation. The second moment constant is $6.668(2048/63)^4<7447000$. At the new sufficient threshold the leading cost is $.00005987388$, with more than $2.19\cdot10^{-8}$ to spare including the worst tail and wire cost.

**Corollary 3B.** Keep $m=N/2048$. Add to any clock of Corollary 3A an independent geometric number of cycles on $0,1,\ldots$ of mean $m^2/25$. For the resulting clock $\widehat c$,
$$
 K_{J,\widehat c}\le K_J,\qquad
 N^4m_Y\le7939000 K_{J,\widehat c}+.052 N^{-2}.
 \tag{14b}
$$
Thus the $7.54\cdot10^{-12}$ sufficient threshold survives averaging over a time proportional to $N^2$. One can include the deterministic initial wait $\lfloor2.99\log N/b_*\rfloor$. The geometric part has no deterministic lower cutoff of order $N^2$. This distinction matters for a signed measurement.

**Proof.** Use $p_*=m$ and restore $r=62m$. The freed degrees allow a polynomial whose logarithmic derivative pays for the resolvent. Put $\delta=25/m^2$ and
$$
 D_m(z)=\frac{\sin^2(m\arcsin\sqrt z)}{m^2 z},\qquad
 H_m(z)=\frac{1-D_m(z)/D_m(-\delta)}
 {(1-1/D_m(-\delta))(1+z/\delta)} .
$$
The Fejér expansion
$D_m=m^{-2}[m+2\sum_{j=1}^{m-1}(m-j)T_j(1-2z)]$
shows that $D_m$ is a polynomial of degree $m-1$. Its value is one at zero and $0\le D_m\le1$ on $[0,1]$ by its geometric sum representation. The numerator of $H_m$ cancels the pole exactly, so $\deg H_m\le m-2$, $H_m(0)=1$, $H_m>0$ and $H_m<2$ on the unit interval. Indeed
$$
 D_m(-\delta)=\sinh^2(m\operatorname{arsinh}(5/m))/25>210
$$
by $\operatorname{arsinh} x\ge x-x^3/6$ and $\sinh^2(4.99)>5250$.

On $[0,b_*]$, $(\delta+z)|D_m'|\le52$. To check it, $|T_j'|\le j^2$ on $[-1,1]$ by the sine formula, so $|D_m'|\le2m^2$. For $z\le1/m^2$ this suffices. For larger $z$ differentiate the sine quotient to get
$z|D_m'|\le1+1/(2m\sqrt z\sqrt{1-z})\le2$ on this band. Consequently
$$
 -(\log H_m)'=\frac1{\delta+z}+\frac{D_m'}{D_m(-\delta)-D_m(z)}
 \ge\frac{1-52/209}{\delta+z}>\frac1{2(\delta+z)} .
$$
The extra clock has multiplier $W_g=(1+z/\delta)^{-1}$ by summing the geometric law. Hence $H_m^2/W_g$ decreases from one on the band. Use
$F_1=F_0 L H_m^2$ in (14), dividing there by $W_c W_g$. Its degree is at most $2(62m)-1+2m+2(m-2)=d-4$. The quotient is decreasing and at most $F_0$, as required for the one-sided test. For the tail $z\ge b_*$, $H_m\le(210/209)/(1+b_*/\delta)<1$ since $b_*/\delta=9\log^2 N/100$. Thus the same $4N^{-6}$ bound works. This proves (14b). The proof of (13) works for this clock as well, since $.052N^{-2}$ is still inside the margin.

The argument covers an exponentially distributed continuous time of mean $m^2/25$ for the semigroup $\exp[-sB]$ as well. Conditional on time $s$ the number of full cycles is Poisson with mean $s$, giving exactly the same multiplier. This is an integrated test at diffusive times. It does not assert an estimate at the deterministic time $N^2$.

## 5. What a normalized local perturbation measures

### 5.1 True log normalizers and the filtered experiment

At fixed $t$ and wire value $\zeta$ let
$$
 M_i(s,\zeta)=\mathbb E_i(e^{s h}\mid Z=\zeta),\quad i=F^*,H,\qquad
 \mathcal D_t(s)=\int\log\frac{M_{F^*}(s,\zeta)}{M_H(s,\zeta)}\,dF^Z(\zeta).
$$
In particular $M_{F^*}=\mathbb E_H[D e^{s h}\mid Z]/\ell$. The outer marginal is frozen at its original long value. For every real $s$,
$$
 \mathcal D_t(s)=s U+
 \int_0^s(s-v)\int
 [\operatorname{Var}_{F^*,v,\zeta}h-\operatorname{Var}_{H,v,\zeta}h]\,dF^Z(\zeta)\,dv .
 \tag{15}
$$
Each variance uses its **own** density $e^{v h}/M_i(v,\zeta)$ against the corresponding conditional. Differentiate the two log integrals twice and use Taylor's formula with oriented integrals. This is the exact within-conditional remainder. For a filtered slope one can replace $h$ in (15) by $E_z W_c(B)S$ on the entire short space. Its negative first derivative integrated over $J$ then gives $S_Y^c(z)$. Such a tilt is generally nonlocal. Boundedness at fixed $t$ and $z<1$ follows since $C$ has bounded integral kernel relative to $H$ (two complementary redraws suffice on the compact finite field) and the multiplier factors through $C$ with remaining $L^2$ norm at most $(1-z)^{-1}$.

Instead retain a **local** preparation. Set $g=1-h$ and use
$$
 r_s=\frac{e^{-s g}}{\mathbb E_H e^{-s g}},\qquad
 G_R(s,z)=-\int_J\langle R,E_z W_c(B)P r_s\rangle_H\,dt .
 \tag{16}
$$
For real $s$ the input changes the coupling only on the 24 faces by $s/48$. All redraws use the original $t$. Neither the filter nor $R$ is moved. The density $W_c(B)P r_s$ is the stationary evolution of the prepared probability after the initial conditional projection. The sharp spectral projection itself need not preserve positivity. Equivalently use the real statistic $E_z R$ of the output and no filtering of probabilities. By self-adjointness these give (16). Acting on the test under $F^*,H^*$ uses exactly (2), with conditional ratio $D/\ell$ and common long marginal. Differentiating at zero gives
$$
 G_R'(0,z)=S_R^c(z)
 \tag{17}
$$
because $r'_0=h-\mathbb E_Hh$. The derivative of (15) alone would give the unfiltered $U$. None of these local tilts differentiates the physical coupling.

### 5.2 Finite probes at accuracy proportional to $z^2$

The [single-face exponential estimate](../LEAN/aperanton/Aperanton/ReflectionPlaneGaussianDominationAndBianchi4D.lean#L2777) with its [quaternion specialization](../LEAN/aperanton/Aperanton/ReflectionPlaneGaussianDominationAndBianchi4D.lean#L3121) applies on the short rectangle. All periods are even and at least four. Jensen over the faces, $g=(1/24)\sum_p(2-\chi_p)/2$, gives
$\mathbb E_H e^{utg}\le(1-u/2)^{-2}$ for $0\le u<2$. Thus for complex $|s|\le T/4$,
$$
 |\mathbb E_H e^{-s g}|\ge2-64/49,\qquad
 \|r_s\|_2\le(4/3)/(2-64/49)<2 .
$$
Use $|e^{-s g}-1|\le e^{|s|g}-1$. Hence (16) extends holomorphically to this disk with modulus at most $.026$ for $R=Y,Y_0$ (use the linear integral pairing). This argument is for the globally normalized input under $H$.

For odd $n_*$ put $x_j=\cos(j\pi/n_*)$, $s_j=T x_j/8$, $c_0=c_{n_*}=2$, otherwise $c_j=1$, and
$$
 a_j=\frac{8(-1)^{j+(n_*-1)/2}}{T n_*c_j x_j^2}.
$$
Then
$$
 \left|S_R^c(z)-\sum_{j=0}^{n_*}a_j G_R(s_j,z)\right|
 \le \frac{.208 n_*}{T}2^{-n_*}.
 \tag{18}
$$
Indeed the nodal polynomial $(x^2-1)T_{n_*}'(x)$ is even with value $-n_*(-1)^{(n_*-1)/2}$ at zero and derivative $c_j(-1)^j n_*^2$ at $x_j$. Differentiate its cardinal polynomials at zero and rescale. Applying the formula to $T_{n_*}$ gives $\sum|a_j|=8n_*/T$ by alternation. For the Taylor polynomial of degree $n_*$ at zero the derivative is exact, and the remainder on all nodes is at most $.026\,2^{-n_*}$ by Cauchy's inequality. This proves (18).

For any $\eta>0$ choose an odd $n_*$ with the right side at most $\eta g_J^2$ using (9). Below $g_J$ all readings vanish by centering of $R$. Thus replacing $S_Y^c$ by this **signed sum**, before taking positive part, changes $K_{J,c}$ by at most $\eta$, uniformly over its continuous range of $z$. This is a finite family of tilts, with order $O(1+uN^3+\log^+(1/\eta))$. It still requires uniform control of their integrated spectral readings. For a chosen $z$ one can use $z^2$ in place of $g_J^2$. Equation (5) alone does not uniformly identify the joined and hidden quotients here.

There is also an exact late-time version for the original $K_J$. For a specified $z\le B_N$ set $k=\lfloor\log2/[-\log(1-z)]\rfloor$ and $d\nu_{R,k}=(1-\lambda)^k d\nu_R$. Then
$$
 S_R(z)=\nu_{R,k}([0,z])+\int_0^z k(1-v)^{-k-1}\nu_{R,k}((v,z])\,dv .
 \tag{19}
$$
This integrates the derivative of $(1-\lambda)^{-k}$ and uses positive weights of mass $(1-z)^{-k}\le2$. The bands use already integrated signed readings, with the lower endpoint open as written. It is valid to use (18) on a band with the same error, since its projection has norm one. In particular an independent upper estimate $3.7\cdot10^{-12} z^2$ on each of these late signed bands, including $[0,z]$, would give the original $7.4\cdot10^{-12}$ test. Equation (19) does not follow in reverse from bounds on cumulative late readings alone.

## 6. A signal on the wire-conditioned law without spectral postselection

Here the sign can be tested on normalized projected probabilities. The proof uses the Wilson single-face estimate on **both** rectangles, a conditional smoothing argument, and the actual endpoint density on a third torus.

Let $X_0$ denote the initial short field and $X_k$ the state at which a local test is read by the Markov kernel $C^kP$ starting at $X_0$. The $P$ alone at $k=0$ updates the hidden cell. Write $i=F^*,H$ for the law at time zero and define
$$
 M_{i,k}(s,\zeta)=\mathbb E_i[e^{-s g(X_k)}\mid Z(X_0)=\zeta],\qquad
 L_k(s,\zeta)=\log\frac{M_{F^*,k}(s,\zeta)}{M_{H,k}(s,\zeta)} .
$$
Thus $L_k$ depends also on $t$. Its wire argument always refers to the **same end observation**. By reversal under stationarity the full-field output density relative to $H$ of an initial $r_s$ preparation followed by $C^kP$ is $C^kP r_s$, since $PC=C=CP$. Call its law $\mathcal H_{s,k}$. Direct conditioning gives the exact projected test
$$
 \boxed{ L_k(s,\zeta)=
 \log \mathbb E_{\mathcal H_{s,k}}\!\left[D/\ell\mid Z=\zeta\right].}
 \tag{20}
$$
In particular it reads only the conditional distribution of the output endpoints. The denominator here is the **tilted** output wire marginal. At $k=0$ the two conditional means in the ratio agree with their unredrawn versions by (8) for cell functions against arbitrary endpoint tests. The common factor $e^{-s}$ cancels, giving (15) on averaging. At positive $k$ the same Taylor formula applies with the history conditional and $h(X_k)$, and the negative averaged first derivative integrated on $J$ is $S_Y^k(1)$.

**Theorem 4.** Let
$$
 k_{\max}=\left\lfloor\frac{(N/16-1)^2}{12\log N}\right\rfloor,\qquad
 n_*=\text{least odd integer at least }8\log_2N .
$$
On every complete crossing there are **one** $s=(T/8)\cos(j\pi/n_*)>0$ and **one** sign $\varepsilon\in\{-1,1\}$ such that for every $0\le k\le k_{\max}$,
$$
 -\varepsilon\int_J\!\int
 \frac{L_k(s,\zeta)-L_k(-s,\zeta)}2\,dF^Z_t(\zeta)\,dt
 > \frac{T}{8n_*}\left(\frac{J_0}{N^4}-2N^{-6}\right).
 \tag{21}
$$
For the straight grid at coordinates $0,N$ the same inequality holds **without the inner integral, for each wire value**, even one depending measurably on $t$. More generally that assertion holds whenever each wire has at least $N/4$ links free under $P$. No such restriction is needed for the averaged assertion. The number $k_{\max}$ is 375532166 at $N=2^{22}$. At fixed $M$, $T/(8n_*)\to c\log2/64>.002$ on late steps, and $\sin(\pi/(2n_*))\ge1/n_*$. Thus even the smallest allowed positive source stays away from zero on a late sequence. This is a necessary contrast of **finite**, separately normalized perturbations.

### 6.1 Propagation of the conditional comparison

For $0\le x\le1$ expand $x^k$ at $x=(1+\cos\theta)/2$ as
$\cos^{2k}(\theta/2)=\mathbb E\cos(S_{2k}\theta/2)$ for a sum of independent symmetric signs. Truncating at $|S_{2k}|\le2d$ gives a polynomial $p_d(x)$ of degree at most $d$, with uniform error at most $2e^{-d^2/k}$ by the exponential moment bound $\cosh r\le e^{r^2/2}$. For $1\le k\le k_{\max}$ this is at most $2N^{-12}$. Use the constant one for $k=0$. For the exact moments the polynomial contributes its value at one, with $|p_d(1)-1|\le2N^{-12}$.

Let $M_i^0(s)=\mathbb E_i e^{-s g}$ on the unconditioned original torus (long for $F^*$). For $|s|\le T/4$, $\|e^{-s g}\|_{2,H}\le4/3$. For **any** fixed wire collection,
$$
 \left\|M_{i,k}(s,\cdot)-M_i^0(s)\right\|_{L^2(i^Z)}
 \le 12N^{-12}.
 \tag{22}
$$
Indeed pair with an arbitrary unit $L^2(i^Z)$ test $\varphi$. The endpoint test on $H$ is $\varphi(Z)$ or $D\varphi(Z)$. Its norm is at most two since $\mathbb E_H[D^2\mid Z]$ equals the trace factor in (4) times the ratio of the period-$3N$ and short wire densities, by (2). Equivalently the square-norm cost relative to $F^Z$ uses the third-to-long ratio. Apply the polynomial approximation to $C^kP e^{-sg}$, and (8) to $p_d(C)P e^{-sg}$, paying the error at one as well. The original conditional mean differs from $M_i^0$ by at most $4N^{-990}$ since wire smoothing holds with the cell fixed, and $\mathbb E_i |e^{-s g}|\le64/49$. This proves (22).

For the pointwise version, on a wire with $N/4$ free links use just the free factors given the even links and the full complement off the wire. Intervening fixed matrices can be absorbed by translations and conjugations of successive independent factors. The same curvature argument as (5) works for the resulting product. Thus the density of $Z$ given the even links is bounded above by two relative to Haar, by successive disclosure (already $\lfloor N/(4d_t)\rfloor\ge 250\log_2 N-1$). On the standard grid a transverse coordinate $N$ makes the radius identically $N$, in an odd collar. Otherwise the portion with running coordinate of periodic magnitude at most $N/4$ has radius $N/4$, also odd. This proves the claimed free-link count. The observation has not been thinned.

In particular the law of the **even field** given $Z=\zeta$ under $i=H,F^*$ has an $L^2$ density relative to the unconditioned even field under $H$ of norm at most two. For $F^*$ square the density by conditional Cauchy in the fiber. Its norm squared is bounded by
$$
 \frac{\sup_e p_H^Z(\zeta\mid e)\ \mathbb E_H D^2\ p_{3N}^Z(\zeta)}
 {(p_F^Z(\zeta))^2}<4 ,
$$
where $e$ denotes the even field and $p_{3N}^Z$ the third-torus density. For $H$ omit $D$ and use its own densities. Since $C^kP e^{-sg}$ and the approximants are even-measurable, this proves (22) pointwise. The exact polynomial identity first gives equality almost everywhere by testing against endpoint functions. It extends to every $\zeta$ by the continuous versions obtained by solving for one free link per wire. At no point has a Dirac mass been treated as an $L^2$ endpoint function.

### 6.2 One signed pair for the entire time range

For real $|s|\le T/8$ every conditional mean in (22) is at least $e^{-T/4}$. Thus (22) and (5) give, in $L^1(F^Z)$ and also pointwise in the grid case,
$$
 \left\|L_k(s,\cdot)-\log\frac{M_{F^*}^0(s)}{M_H^0(s)}\right\|_{L^1(F^Z)}
 \le 36 e^{T/4}N^{-12}.
 \tag{23}
$$
For the grid one can use the sup norm on the left. Use $e^{T/4}\le N$ from (1).

The function $G(s)=-\int_J \log(M_{F^*}^0(s)/M_H^0(s))\,dt$ has $G'(0)=m_{Y_0}$. On the complex disk of §5 each mean lies within $64/49-1$ of one, by the same Wilson estimate. The two logarithms through zero give $|G|\le 2w[-\log(2-64/49)]<.12$. Use the interpolation proof of (18), now with error $.96 n_* 2^{-n_*}/T<N^{-6}$. Pair the opposite nodes. The sum of the absolute coefficients for the signed half-differences is $8n_*/T$. Thus some single signed half-difference exceeds $T(m_{Y_0}-N^{-6})/(8n_*)$. For **this same pair**, (23) costs at most $36w N^{-11}<TN^{-6}/(8n_*)$ at every allowed clock. This proves (21) using (6). The same proof for any admissible $J$ gives (21) with $J_0/N^4$ replaced by $m_{Y_0}$, meaningful when the right side is positive. The wire effect is included by the conditional log ratio throughout, and (6) gives its size at the original slope.

For comparison at the actual sharp cutoff, (13) and (18) imply for each clock of §4 some common $z$ and a signed half-difference of the probes (16) larger than
$$
 \frac{T}{8n_*}\left(\frac{J_0}{2N^4}+3.7\cdot10^{-12}z^2-2N^{-6}\right)
 \quad\text{for both }Y,Y_0 .
 \tag{24}
$$
Indeed interpolate first on $Y$, then use $|G_{Y_V}|\le8wN^{-990}$. Unlike (21), the selected nodes in (24) can depend on the clock. Equations (21) and (24) concern different tests. Uniform control of one unfiltered slope cannot bound a sharp signed cumulative spectral measure.

### 6.3 What survives projection onto the actual endpoint fiber

A positive divergence conclusion is possible **after** establishing (21). Let $P^\zeta_\pm$ be the conditional laws of the output **endpoints alone** under $\mathcal H_{\pm s,k}$ given the same $Z=\zeta$. Write $p_\pm$ for their densities relative to $P_*^\zeta=H^{\rm ends}(\cdot\mid Z=\zeta)$. Use the pair selected in (21) and call its positive right hand side $d_J$. In the grid case, at each clock of that theorem,
$$
 \int_J\!\int \operatorname{KL}(P^\zeta_+\Vert P^\zeta_-)\,dF_t^Z(\zeta)\,dt
 \ \ge\ \frac{d_J^2}{.04\, w\, e^{2s}} .
 \tag{24a}
$$
The same bound holds for a single fixed grid history with the inner integral omitted. For arbitrary wire collections the averaged result holds with denominator $.01\, w\,e^{6s}$ instead.

In fact $p_\pm\le e^{2s}$, since the oscillation ratio of a real source preparation is at most $e^{2s}$, and conditional averaging and normalized stationary evolution preserve this ratio before the last fiber normalization. Also $p_\pm\ge e^{-2s}$. Under $P_*^\zeta$ the mean of $D/\ell$ is one and its variance is below $.01$ by (4), (5) and the period-$3N$ identity. The two means under $P^\zeta_\pm$ are at least $b_0=e^{-2s}$. For the grid take $b_0=1/2$ instead by (20), (22) and the bound $|M_i^0(\pm s)-1|\le(1-1/16)^{-2}-1$. Thus
$$
 \frac{|L_k(s,\zeta)-L_k(-s,\zeta)|}{2}
 \le \frac{.1}{2b_0}\|p_+-p_-\|_{L^2(P_*^\zeta)}
 \le \frac{.1 e^s}{b_0}\sqrt{\operatorname{KL}(P^\zeta_+\Vert P^\zeta_-)} .
$$
For the second step factor the density difference through the square roots and use $\int(\sqrt{p_+}-\sqrt{p_-})^2\le\operatorname{KL}(P^\zeta_+\Vert P^\zeta_-)$ by Jensen. Apply this to the already signed (21) and use Cauchy in the common measure. The lower bound concerns a change visible **within** the recorded wire fibers. A cost of changing the fine field alone would not imply it.

In (24) there is a different observable. Set $W=E_z Y$ and let $q_\pm$ be the densities of $W$ under the two evolved local preparations relative to its law under $H$, using the clock of (24). If $d_z$ is the right side of (24), then
$$
 \int_J \mathbb E_H[(q_+(W)-q_-(W))^2]\,dt
 \ge\frac{4d_z^2}{w(e^{1/160}-1)} .
 \tag{24b}
$$
This is Cauchy applied to the signed probe after moving the projection to the endpoint test, using (4). Here $W$ may read the whole short rectangle. Only (24a) claims an endpoint-fiber observation.

## 7. A second test using every translated score

Write $e(t)=\mathbb E_H h$ and $\Delta e=e(u)-e(l)$. Put $L_0=(63N/128)^4$ and $E=E_{B_N}$. All translated insertions below use the **one fixed** $P,Q,E$ anchored at zero.

**Theorem 5.** Throughout a step where $a\le A\le b$ one has
$$
 \left(\frac{|A'|}{192N^4}-4N^{-990}-3N^{-6}\|Y\|_2\right)_+^2
 \le\frac{e'(t)}{12L_0}\|EY\|_2^2 .
 \tag{25}
$$
This is a bound on the physical slope, independent of hitting times. On a complete crossing, for $R=Y$ and for $R=Y_0$,
$$
 \begin{aligned}
 \Delta e\int_J\|ER\|_2^2\,dt&>2.5\cdot10^{-9}N^{-4},\\
 \Delta e\int_J\frac{\|ER\|_2^2}{e^{A/2}-1}\,dt&>9.8\cdot10^{-7}N^{-4}.
 \end{aligned} \tag{26}
$$
These are lower bounds on low endpoint energy. Its sign against one cube requires further information.

**Proof.** Let $\Gamma$ be the covariance matrix of all translates of the same cell on $H$. Then
$$
 \|\Gamma\|_{\rm op}=\widehat\Gamma(0)=e'(t)/12 .
 \tag{27}
$$
For detail, fix one coordinate as time, with period $n_0$. Inserting $h_x-e$ in the transfer step at transverse base $x$ gives a self-adjoint kernel. Reversing that step interchanges its spatial faces and reverses the temporal faces up to conjugacy. All 24 faces with their original weights are needed for this symmetry. Form its transverse Fourier sum $M_p$ with inverse square-root transverse-volume normalization. At nonzero axial separation $r=1,\ldots,n_0-1$ the transverse covariance transform is
$$
 \operatorname{Tr}\left(M_p K^{r-1} M_p^* K^{n_0-r-1}\right)/\operatorname{Tr}K^{n_0}\ge0 ,
$$
with $K$ now along this axis. This is a Hilbert–Schmidt square by transfer positivity, also when an exponent is zero. At zero separation the term is independent of axial frequency. Consequently replacing any one frequency by zero can only increase the full Fourier eigenvalue. Apply this in each direction. Differentiating $e$ with the **full** score $12\sum_x h_x$ gives (27). In particular $e'=12\operatorname{Var}(\sum_x h_x)/(8N^4)\ge0$, $e(0)=0$ by Haar, and $0\le\Delta e\le1$. The Gram bound gives for any $F_0\in L^2(H)$
$$
 \sum_x|\langle F_0,h_x-e\rangle|^2\le(e'/12)\|F_0\|_2^2 .
 \tag{28}
$$

Take the $L_0$ integer bases in $[-63N/256,63N/256)^4$. Their cell links are in the slab and have radius at most $63N/256$. The first $P$ enlarges this bounding radius by at most two, then each cycle by at most four, by the free-component proof of (8). Thus $k_0=N/1024-2$ cycles still miss the ends. Let
$$
 f_0(\lambda)=
 \frac{T_{k_0}((1+B_N-2\lambda)/(1-B_N))}
 {T_{k_0}((1+B_N)/(1-B_N))}.
$$
It has value one at zero, modulus at most one throughout, and modulus at most $2e^{-2k_0\sqrt{B_N}}<3N^{-6}$ beyond the cutoff. With $F_0=f_0(B)P R$, for **every** such base,
$$
 -\langle F_0,h_x-e\rangle=-\mathbb E_H[R h_x]
 =\frac{A'}{192N^4}+\delta_x,\qquad
 |\delta_x|\le4N^{-990}.
 \tag{29}
$$
The error is zero for $R=Y_0$, by translation on the two original tori and (2). For $Y$ the original wire set stays fixed, and (5) suffices. Replacing $F_0$ by $EF_0$ costs at most $3N^{-6}\|R\|_2$ for each base. Apply (28) to this replacement to prove (25). It uses the magnitude of the **joined physical slope** with explicit errors, without assigning a sign to separate spectral bands.

For the integrated bound keep $F_0$ untruncated. Use weights $v(t)=1$ and $v(t)=1/\sigma(t)$ in turn. Sum (29) over the bases and integrate with the weight first. Cauchy using (28) and the orthogonal split gives
$$
 12L_0\left(\frac{\int_J v A'\,dt}{192N^4}-4N^{-990}\int_J v\,dt\right)_+^2
 \le\Delta e\int_J v^2\left(\|ER\|_2^2+9N^{-12}\|R\|_2^2\right)\,dt .
 \tag{30}
$$
The second weight has primitive in $A$ given by $\Phi(A)=4\arctan\sqrt{e^{A/2}-1}$, so on the crossing the two signed integrals are $.0115$ and $\Phi(b)-\Phi(a)>.22662$. The latter comparison follows by the exponential series through degree five with the next term doubled for the upper remainder, then the alternating arctangent series through degree nine with error at most $x^{11}/11$. Now $v\le45$, $v^2\|R\|^2\le1$. Before the wire and tail deductions the coefficients are at least $12(63/128)^4(\delta/192)^2$ for $\delta=.0115,.22662$, respectively above $2.5263\cdot10^{-9}$ and $9.8106\cdot10^{-7}$. The squared tail costs at most $9wN^{-12}$. This proves (26).

### 7.1 What a signed sample still pays

Here is an unconditional obstruction tied to the **single signed product**, even if the common observations are used for subtraction. Condition on all initial links except the outgoing 0 and 1 links at the origin. Denote this complement by $\mathcal R$. Only one face of $h$ uses both, with coefficient $1/24$ on its normalized trace. Thus (11) gives
$$
 \operatorname{Var}(h\mid\mathcal R)\ge [5400(1+t)]^{-2}.
 \tag{31}
$$
It holds under either original slab conditional with the same external links fixed, also for $|s|\le t/8$ local real tilts, and with any record generated from the initial even field by the original redraws. The record kernel never reads the two initial links. In particular both conditional variances in (15) are individually at least this large by total variance. The separate unsigned Taylor budgets for the two log normalizers together cost at least $s^2/[5400(1+t)]^2$. The **difference** in (15) can be smaller.

More precisely let $W$ be any square-integrable $\mathcal R$-measurable weight and $b_*$ any $\mathcal R$-measurable subtraction with the required second moments. Then
$$
 \mathbb E_H\!\left[\operatorname{Var}_H\big(W(h-b_*)\mid\mathcal R\big)\mid Z\right]
 \ge\frac{\mathbb E_H[W^2\mid Z]}{[5400(1+t)]^2}.
 \tag{32}
$$
For the actual $W=Y$ this numerator exceeds $.00049$ for every wire value on the strip. Indeed by the third-torus identity and (5) it is at least
$(1-4N^{-990})(1+x)/(1+x^2)^2-(1+4N^{-990})^2$.
The rational function is increasing on the interval in (4), and substitution at $.0005$ suffices. This lower bound holds without any crossing.

For the **spectrally projected** signed sample take $W=ER$. Since $B_N<1$, $W$ lies in the even space. Its covariance with $h$ gives exactly the sharp-cut pairing by self-adjointness. For a crossing, (26) and (32) imply
$$
 \int_J\mathbb E_H\operatorname{Var}_H\big((ER)(h-b_*)\mid\mathcal R\big)\,dt
 >\frac{2.5\cdot10^{-9}}{N^4[5400(1+u)]^2}.
 \tag{33}
$$
This is noise remaining in a direct estimator after any indicated subtraction. Exact conditional integration of the two links can remove it. The argument does not transfer (32) for $Y$ to $EY$ without a projection estimate. It also does not turn a variance lower bound into a signed bias.

## 8. What is still needed

On a crossing the signed cube integral in (3) is on a scale $N^{-4}$. The improvement (12) uses monotone averaging on a common clock. Equation (19) pays for undoing a late clock with precise bands. Equations (20)–(24) constrain responses to finite changes of the local Wilson density, and (25)–(30) test simultaneous response to all translates on the same field. The overlap obstruction (10) and the residual costs (31)–(33) identify limitations of specific positive or sample-based estimates.

For comparison, [the terminal cross-measure calculation, §8](../III_WilsonCube_TheTerminalCrossMeasureAndTheConditionalInteriorMode_20261227_23797073A7F5.md#L480) at `b86fccc438` keeps the deterministic time $N^2$ and charges a weighted variation error. The geometric law of (14b) uses a different time test. [The diagonal flux paper](WILSON_DIAGONAL_FLUX_ON_THE_CROSSING_STRIP_20261227_0CFB29_6F42.md) at `e279dd8269` treats motion of physical transfer states, with additional smaller-size hypotheses in its main residual estimate. I have not applied those hypotheses to this collar operator.

The unproved assertion is still the upper bound on (7), uniformly for $0<z\le B_N$ and on all relevant admissible intervals. In terms of finite preparations, one could for example prove that the signed sum in (18) for clock zero is at most $(7.4\cdot10^{-12}-\eta) z^2$ with the uniform accuracy $\eta z^2$ prescribed there. No one of the lower tests on a hypothetical crossing proves such an estimate. A large $K_J$ alone would not prove endpoint failure either. The [prefix refutation in W §5](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L295) allows much smaller defects and a different normalization.

No new kernel result or build is claimed. The [verification record of 2918](../LEAN/aperanton/Probes/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D/Verification.txt) belongs to its listed declarations. The expired queue for the older draft gave no compiler verdict. The test family (1) fixes one allowed intercept and zero correction of the [all-rungs input](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125). Nothing here supplies all those endpoint inequalities, the charge and expansion premises of [2908](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1375), or a continuum Yang–Mills gap.
