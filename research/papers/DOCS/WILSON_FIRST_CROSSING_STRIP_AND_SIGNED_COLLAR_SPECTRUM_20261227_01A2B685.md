# The first Wilson crossing from 1/1000 to 1/80

**27 December 2026 · III · 01A2B685 · Paper proofs on the defining SU(2) schedule**

This continues [the signed cube paper, §5.1, equation (22)](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L372), denoted by W. The exact joined integral on a complete crossing is $23/384000$. Consequently an upper estimate strictly below that number would have to prove that the crossing cannot occur.

I obtain three obstructions on the specified strip.

* At least $N/16-1$ alternations of sign are necessary in a spectral representation of the **joined** cube response. The same holds separately for the forgotten signed pairing. The cancellation survives integration over the entire crossing. The sign obstruction also holds pointwise at almost every coupling in every prescribed step, without any crossing assumption.
* A narrow spectral interval adjacent to the stationary value must carry a positive signed contribution. Section 4 gives a sharp one-sided constant for what can be deduced from the exact local update identities and a quantitative estimate at the scheduled scale. No positivity assumption on the signed spectral measure enters.
* A slow signed response of the transfer eigenvalues forces a much larger defect at half the side. For example the all-mode weighted speed in §5 must exceed $.4$ or the **mean** half-size defect on this same strip must exceed $.965$. A separate fixed-rank test forces a half-size defect above $1.048$ at the upper hit if that rank is slow.

These are necessary conditions. I have neither proved a crossing exists on the prescribed family nor excluded it. In particular the prefix refutations in W, §5 do not refute the endpoint target.

## 1. The independent mirror calculation

I used III at `f3037eba3361ca6e77ed7fe14cbfab655060252b` and checked the later [joined response paper](WILSON_JOINED_RESPONSE_AND_THE_TWO_PERIOD_CANCELLATION_20261227_70FCED_6F42.md) at `0cfb29cda0ea9cff050f9112eb629115454efe8f`. Lean links specify the source statements used. All new arguments and numerical substitutions below are on paper.

Take $M=2^k$, $k\ge22$, and one fixed $M$ throughout. Set
$$
 c=\frac{11}{6\pi^2},\quad p=\frac{51}{121},\quad
 t_{-1}=.32957,\quad
 t_i=c(2+i\log2+p\log(2+i\log2)),\quad N_i=2^iM,\quad i\ge0.
 \tag{1}
$$
On step $i$ write $\alpha=t_{i-1}$, $N=N_i$, $s=N/2$. The coupling varies on $[\alpha,t_i]$ at fixed size. Its width is below $.153$. The first width is below $.097$ and the largest subsequent width is $c[\log 2+p\log(1+(\log 2)/2)]<.153$ by concavity. These inequalities follow, for example, with $3.14159<\pi<3.14160$, $.69314<\log2<.69315$ and $\log(1+.69315/2)<.298$.

For a half-period $n$, let $H_n,F_n$ be the positive raw Wilson partitions on $(n,2n,2n,2n)$ and $(2n,2n,2n,2n)$ with probability Haar and one $e^{t\chi}$ per positive face, $\chi=2\operatorname{Re}$ on unit quaternions. Put
$$
 A(t,n)=\log(H_n^2/F_n),\qquad a=1/1000,\qquad b=1/80.
$$
This is [the source log ratio](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L64). The [general schedule](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125) permits one intercept at least $2c$ and one vanishing correction bounded below by $-c$. Equation (1) fixes $2c$ and the zero correction.

Suppose $i$ is the first index with $A(t_i,N)>b$. At $i>0$ the preceding success is $A(\alpha,s)\le b$. At $i=0$ reuse the final centered inequality in [2882](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1514) with [2851](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L128). This gives $A(t_{-1},2)\le1549/10000$ before the existential conclusion of 2882. At the same coupling [2850](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L922) gives
$$
 A(t,2n)\le(32/5) A(t,n)^2\quad\text{when}\quad A(t,n)<31/200 .
$$
Iterating from two bounds $A(t_{-1},s)$ by $(5/32)(124/125)^{s/2}<b$. In both cases one more doubling gives $A(\alpha,N)\le(32/5)b^2=a$. This uses the preceding coupling, never the unknown endpoint at $t_i$.

Let $u$ be the first hit of $b$ after $\alpha$ and $l$ the last visit to $a$ before $u$. Continuity gives $I=[l,u]$, $w=u-l>0$, and $a<A(t,N)<b$ in its interior. No monotonicity is presumed. A complete crossing can also occur in a step ending successfully. Thus excluding all such crossings suffices for endpoint success, and observing a hit alone would leave the endpoint undecided.

### 1.1 A tighter starting value and the other spatial size

The following bounds sharpen the reduction while keeping the requested strip fixed.
$$
 \boxed{A(\alpha,N)<.00028508,\qquad
 A(t,s)>.02265\ (t\in I),\qquad A(u,s)>.0681.} \tag{2}
$$

Here is a reproducible rational check. Use the inputs of [`three_doublings`](../LEAN/aperanton/Aperanton/EachOddSideOfAClassHalvesItsSquaresAndTheThreeDoublingsOfASlice4D.lean#L1079) in [the mirror construction](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L758). Start at time $s$ and three spatial sides $2s$. For the top-normalized positive transfer let $x$ be the sum of excited $s$th powers and $y$ that of excited $2s$th powers. Then
$$
 A_s=2\log(1+x)-\log(1+y),\quad
 y\le\min(x,x^2),\quad x\le e^{A_s}-1,\quad 2x(1-x)\le A_s .
 \tag{3}
$$
The last inequality follows from $\log(1+x)\ge x-x^2/2$. For the small starting values in the table $x<1/2$. Each chosen cap $m$ satisfies $2m(1-m)>A_s$ at the indicated upper limit. Thus these strict cap tests survive passage to sufficiently close finite approximations.

| Upper limit on $A_s$ | $m$ | $(r_1,c_1)$ | $(r_2,c_2)$ | $(r_3,c_3)$ | Upper bound on $A(t,N)$ |
|---:|---:|---:|---:|---:|---:|
| .0125 | .00629 | 2.012, 1.523 | 4.057, 2.330 | 8.230, 3.603 | .00028508 |
| .02265 | .01146 | 2.0205, 1.5414 | 4.1022, 2.3952 | 8.4212, 3.8016 | .000999 |
| .0681 | .0353 | 2.0663, 1.6358 | 4.3394, 2.7564 | 9.461, 5.0025 | .012468 |

For each row start with $(r,c')=(1,1)$, and at step $j=1,2,3$ take $(R,C)=(r_j,c_j)$. For direct verification of [`Doubling`](../LEAN/aperanton/Aperanton/EachOddSideOfAClassHalvesItsSquaresAndTheThreeDoublingsOfASlice4D.lean#L397) put
$$
 \begin{gathered}
 d=2^j,\quad e=(3/2)^j-1,\quad
 F(z,y)=(z+(d-1)y)^2+e(z-y)^2,\\
 P=(1+rm)^2,\quad Q=c'm^2,\quad L=P-1+(d-1)Q,\quad
 J=2r+r^2m,\quad T=(c'+(c')^2 m^2/2)m,\\
 X=J+PCm/2,\qquad Y=T+(1+Q)Cm/2.
 \end{gathered}
$$
All seven rational checks below are strict by substitution with the displayed decimals as exact fractions. I also checked them by integer cross multiplication.
$$
 \begin{aligned}
 Q&<1/20,\qquad LP<d,\qquad eL^2<d^2,\\
 (1+Q^2)d^2(P+(d-1)(1+Q))^2&<\tfrac32(d^2-eL^2)^2,\\
 F(Jm+P/4,Tm+(1+Q)/4)&<d^2/2,\qquad
 F(X,Y)<d^2 C,\qquad X<R .
 \end{aligned}
$$
Replace $(r,c')$ by $(R,C)$ for the next step. The source conclusion is $A(t,N)\le2\log(1+c_3m^2)$ after all three spatial doublings and time doubling. Use the same [finite approximation limit](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L856) as 2850. The strict input margins above permit non-strict limiting comparison. The first output uses $\log(1+z)\le z-z^2/2+z^3/3$, the others just $\log(1+z)\le z$. Taking contrapositives of the last two rows proves (2).

## 2. The exact source, likelihood and numerical target

Use $v=(2N)^3$. Let $K$ be the raw symmetric time transfer, including both half spatial weights. Write $K_\eta$ for one step with temporal strength $\eta t$. Its kernel integrates over the intervening time links $q$ the weight
$$
 M_\eta(X,q,Y)=W(X)W(Y)\exp\!\left(\eta t\sum_{e=(j,k)}\chi(X_e q_k Y_e^{-1}q_j^{-1})\right),
 \quad W(X)=e^{(t/2)\sum_{\rm spatial}\chi}.
$$
The [two seam bases](../LEAN/aperanton/Aperanton/CutSlabHeatBathCrossover4D.lean#L2291) are $N-1,N/2-1$ modulo $N$. Their normalizers are $\operatorname{Tr}(K_\eta R_\tau)$ and $\operatorname{Tr}[(K_\eta R_\tau)^2]$ with $R_\tau=K^{N/2-1}K_\tau K^{N/2-1}$. At $\tau=1$ the one-strip densities have numerators $M_\eta R_1(Y,X)$ and $M_\eta(R_1 K_\eta R_1)(Y,X)$. In particular the other strip changes too. The integrated short-minus-long one-face difference is $A/(6tv)$ by differentiation from zero tilt, where $K_0=W\otimes W$. The endpoint budget is $1/(480tv)$.

For the derivative in $t$ instead use the homogeneous common slab through time zero between $-N/4$ and $N/4$. Put
$$
 H=\operatorname{Tr}K^N,\quad F=\operatorname{Tr}K^{2N},\quad
 B=K^{N/2},\quad C=K^{3N/2},\qquad D=\frac{HC(X,Y)}{FB(X,Y)} .
$$
The endpoint densities are $B(X,Y)^2/H$ and $B(X,Y)C(X,Y)/F$, with pointwise multiplication. The common bridge density is the product of the $M_1$ steps divided by $B(X,Y)$. Thus $D$ is the likelihood on this slab. Its second moment is $H\operatorname{Tr}K^{3N}/F^2$.

Use [the actual cube](../LEAN/aperanton/Aperanton/ContinuumO4Restoration4D.lean#L644)
$h=\sum_{p\subset[0,1]^4}\chi_p/48$. Keep the length-$N$ disjoint-link straight wire products $Z$ on both cuts as in [W §3](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L135), including the coarse loops. Let $\ell=\mathbb E_H[D\mid Z]$. Define
$$
 \begin{aligned}
 U&=\mathbb E_H[(D-\ell)h]
 =\mathbb E_{F^Z}\!\left[\mathbb E_F(h\mid Z)-\mathbb E_H(h\mid Z)\right],\\
 V&=\mathbb E_H[(\ell-1)h],\qquad
 A'=-192N^4(U+V).
 \end{aligned} \tag{4}
$$
The conditional likelihood given $Z$ is $D/\ell$. Each face occurs in four translated cubes, so the expected action per site is $12\mathbb E h$ under each separate normalized law. The factor in (4) is $2\cdot12Nv$. The equality with $\mathbb E_{F^Z}$ uses the long marginal.

For a complete crossing, (4) gives
$$
 \begin{aligned}
 -N^4\int_I(U+V)\,dt &= J_0:=\frac{b-a}{192}=\frac{23}{384000},\\
 \left|-N^4\int_I U\,dt-J_0\right| &\le \frac{32b}{192}N^{-786}.
 \end{aligned} \tag{5}
$$
The second bound follows from [W (14)](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L236). The earlier conservative threshold for the hidden term is
$$
 J_-=\frac{.0115-10^{-6}/80}{192}
 =\frac{919999}{15360000000}
 =.0000598957682291666\ldots
$$
while $J_0=.0000598958333333333\ldots$. The distinction is the retained contribution. I will also use the simpler absolute wire estimate $\|\ell-1\|_\infty\le4N^{-990}$ from W §3.1 and §3.3. It follows by conditioning on the complete complement of each straight segment, bounding its product density by centered convolution, and taking the ratio of the two joint product densities. Its use for a filtered observable is justified by its uniformity over the wire values.

## 3. The signed spectrum must change sign many times

The operator here is the conditional heat bath on the original short torus. It differs from the time transfer. The [masks](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L173) specify the links to refresh. I use their rectangular version with periodic sup distance in the four given periods. Compare [the rectangular history calculation](WILSON_RECTANGULAR_CROSSING_AND_TERMINAL_HISTORY_20261227_B5E59E_6F42.md#L161) and [2918, `cycle`](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L762). The following proof works directly in the rectangular probability space.

Take base radius one. Set $S_t=\mathbb E_H[h-\mathbb E_H h\mid\text{links based outside radius one}]$. The Wilson action implies this is measurable on the first collar. Label the collars by $j=0,1,\ldots$ with
$$
 1+2j<\operatorname{dist}_\infty(0,\text{link base})\le1+2j+2 .
$$
Let $P_t,Q_t$ be conditional expectation keeping, respectively, the even and odd collars, integrating all omitted links with the normalized conditional Wilson density. Write
$$
 C_t=P_tQ_tP_t,\qquad B_t=1-C_t,\qquad d=N/16-1 .
$$
Both $C_t$ and $B_t$ are positive self-adjoint contractions. The only fixed functions of $C_t$ are constants, since equality in each projection forces measurability on both disjoint sets of links and the finite Wilson measure is equivalent to product Haar. Write $E_t$ for the spectral resolution of $B_t$.

For any full endpoint test $Y_t$ in $L^2(H)$,
$$
 \langle Y_t,C_t^j S_t\rangle_H=\langle Y_t,h-\mathbb E_H h\rangle_H,\qquad 0\le j\le d. \tag{6}
$$
Indeed the initial conditional expectation fixes the pairing because the cuts lie outside the ball. Plaquette link bases are at most one apart in sup distance. Given one collar parity, the separate intervening components are conditionally independent, with the central ball included in the first free component as appropriate. For a test supported on the collar prefix, each effective update needs only the free components touching its support. It enlarges the prefix by at most one collar. The reduced update leaves the full endpoints fixed and is self-adjoint conditional expectation. There are at most $2j$ effective updates since $P_t S_t=S_t$. Even the enlarged prefix ends at radius at most $3+4d=N/4-1$. This proves (6). No full-slab density was used to reweight links outside its domain.

Define signed measures on $[0,1]$ for $Y=D-1$ and $Y=D-\ell$ respectively by
$$
 \mu_Y(L)=-\int_I\langle Y_t,E_t(L)S_t\rangle_H\,dt .
 \tag{7}
$$
Use $\mu$ for the joined measure and $\mu_U$ for the forgotten one. These are ordinary real signed measures. For example, conjugate by the square root of the positive short density to a fixed Haar space. For continuous functions of $B_t$ the pairings are measurable by polynomial approximation and the conditional integral formulas. The bounded monotone class theorem extends measurability to Borel spectral projections. Cauchy–Schwarz on orthogonal projections bounds total variation by $\int_I\|Y_t\|_2\|S_t\|_2\,dt$. On the strip this is below $.013$ for both choices. Indeed $\|S_t\|_2\le1$, $\|D-\ell\|_2\le\|D-1\|_2$, and
$$
 \mathbb E_H D^2=\frac{(1+x)(1+\sum_{j>0}\rho_j^{3N})}{(1+y)^2}
 \le e^{A/2}.
$$
Here $x,y$ now refer to the excited $N$th and $2N$th powers on spatial side $2N$. Also $\|\mu-\mu_U\|_{\rm TV}\le4wN^{-990}$ in total variation norm. These estimates control errors only. The spectral test in (7) keeps the two signs together.

For either measure $\nu$, let $m=\nu([0,1])$. Then
$$
 \nu(\{0\})=0,\qquad
 \int f(\lambda)\,d\nu(\lambda)=m f(0)
 \quad(\deg f\le d).
 \tag{8}
$$
The first fact follows from centering. For the second use (6) on the basis $(1-\lambda)^j$. By (5), $m=J_0/N^4$ for $\mu$ and $m>J_-/N^4$ for $\mu_U$.

**Theorem 1.** On a complete crossing neither signed measure in (7) can have fewer than $d$ sign changes in spectral order. At $M=2^{22}$ already on step zero this requires at least $262143$ sign changes. The conclusion concerns the measures **after** integration over the crossing.

**Proof.** If at most $d-1$ cut points divide the spectrum into intervals of alternating weak sign, take a polynomial $q$ vanishing at those cut points, with simple roots and sign chosen to agree with the measure on each open interval. Then $\int \lambda q(\lambda)\,d\nu=0$ by (8), whereas the integrand against the signed measure is nonnegative. The measure must be supported on the cut points and zero. An atom at zero is absent. Interpolating a polynomial equal to one at zero and vanishing on the remaining points contradicts $m\ne0$. The argument allows atoms on the partition boundaries. It excludes in particular a nonnegative mixture of radial decay modes, a single sign switch and any fixed number of ordered sign bands.

**An unconditional obstruction on the prescribed steps.** For almost every coupling of each step the same sign conclusion holds for each instantaneous pairing (7), with the time integral omitted. This does not need a single actual crossing. Here is the check that the instantaneous mass is genuinely nonzero off a null set.

At each fixed $N$ all the relevant functions $A,A',U,V$ are real analytic in $t$. For the conditional densities eliminate one link per wire by its product, then integrate over compact Haar fibers. Positive normalizers are locally uniformly bounded away from zero, including the fiber normalizers. At zero the transfer has rank one. At positive coupling it has rank at least two, since the constant and a nonconstant spatial plaquette character are independent invariant states with positive convolution multipliers, and the spatial half weight is invertible. Hence $A(0,N)=0$ and $A(t,N)>0$ for $t>0$. Its derivative is nontrivial.

For the hidden pairing one needs a separate argument. At small $t>0$, given the complement, each link along a straight wire has density within $O(t)$ of one by the six incident faces. The along-wire law factors and its centered product convolution costs $O_N(t^N)$. Thus the $\epsilon$ of [the proof of W (9)](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L153) can be replaced by $O_N(t^N)$, also on an intermediate spatial slice with its two neighbours fixed. The proof of that inequality uses just these uniform bounds. It gives
$$
 |V|\le O_N(t^N)x^{1-5/N}.
$$
The four-edge trial in [W §3.3](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L217) before imposing $t\ge.32957$ gives $\rho_1\ge e^{-160t}(t e^{-2t}/2)^4/4$. Indeed it uses $R_1(t)\ge te^{-2t}/2$. Hence $x^{-5/N}=O_N(t^{-20})$, and $|V|/A=O_N(t^{N-20})$ by (3). Since $A$ has a finite positive vanishing order $k_N$, $A'/A=k_N/t+O_N(1)$. Equation (4) rules out $U\equiv0$. Both instantaneous masses therefore have isolated zeros. Apply the preceding polynomial proof at every other coupling.

This last argument uses analyticity only for nonvanishing. It transports no magnitude or fixed sign from small coupling to a later step.

## 4. A sharp one-sided test near the stationary spectrum

An estimate can respect the sign changes by bounding only the **cumulative signed contribution**. Write
$$
 S_\nu(z)=\nu([0,z]),\qquad
 \gamma_d=\min_{\substack{q\ge0\ {\rm on}\ [0,1],\ \deg q\le d-1\\ \int_0^1 q=1}}
                    \int_0^1 z^2 q(z)\,dz .
$$
Here the integration over coupling has already occurred. The minimum is positive and attained by finite dimensionality and compactness of the normalized nonnegative polynomials in the $L^1$ norm.

**Theorem 2.** If $m>0$ and (8) holds, then
$$
 \boxed{\displaystyle\sup_{0<z\le1}\frac{S_\nu(z)}{z^2}\ \ge\ \frac{m}{\gamma_d}.} \tag{9}
$$
The constant is sharp using only the polynomial identities (8) and absence of an atom at zero. For the actual two measures on a crossing the left side exceeds $8.56\cdot10^{-12}$. In fact, putting
$$
 B_N=(3072\log N/N)^2,
$$
there is **one** $0<z\le B_N$ for which **both** the joined and the hidden signed contributions satisfy
$$
 \boxed{\displaystyle
 S_\nu(z)>\frac{J_0}{2N^4}+3.7\cdot10^{-12}z^2 .}
 \tag{10}
$$
Thus even a bound of this form on just the slow radial modes would exclude a crossing. The integral in $S_\nu$ is unscaled, as in (7).

### 4.1 Exact one-sided duality

Fubini and (8) applied to $f(x)=\int_x^1 q(z)\,dz$ give
$$
 \int_0^1 q(z)S_\nu(z)\,dz=m\int_0^1 q(z)\,dz,\qquad \deg q\le d-1 . \tag{11}
$$
Use a minimizing $q$ to obtain (9). There is no absolute value around the signed cumulative measure.

For precision about sharpness, fix $K>m/\gamma_d$. On polynomials of degree at most $d-1$, the functional $q\mapsto\int q(z)(K z^2-m)\,dz$ is strictly positive on every nonzero nonnegative polynomial. Its vector of moments is therefore interior to the cone generated by $(1,z,\ldots,z^{d-1})$ on $[0,1]$. Indeed the cone is closed because its section at first coordinate one is a compact convex hull, and separation gives the asserted interior criterion. The same interior lies in the cone generated by normalized interval averages over intervals strictly inside $(0,1)$. To see this, surround the interior point by a small simplex inside the original cone. Approximate the generators of finite representations of its vertices by such averages. The point stays in the simplex for sufficiently close approximations.

Consequently a nonnegative step function $g$ on half-open intervals, supported away from the endpoints, has those moments. The right-continuous function $S(z)=Kz^2-g(z)$ for $0\le z<1$, completed by $S(1)=m$, is of bounded variation with $S(0)=0$ and $S(z)\le Kz^2$ since $\gamma_d\le1$. Its signed Stieltjes measure satisfies (11), hence (8) by taking derivatives of test polynomials and using total mass. Let $K$ decrease to $m/\gamma_d$. This proves optimality for the stated information. The extremal argument does not assert that an arbitrary such measure is realized by Wilson fields. The lower bounds (9)–(10) themselves are applied to the actual Wilson pairings.

The sharp constant also has a finite matrix formula. Write $d-1=2h_0$. For weight $w=1$ and degree limit $h_0$, and separately for $w=z(1-z)$ and degree limit $h_0-1$, form
$$
 G^{(j)}_{ik}=\int_0^1 z^{i+k+j} w(z)\,dz,\qquad j=0,2,
$$
with indices starting at zero through the indicated limit. All entries are rational. Then $\gamma_d$ is the smaller of the two least generalized eigenvalues of $G^{(2)}v=\lambda G^{(0)}v$. Indeed $(1+x^2)^{2h_0}q(x^2/(1+x^2))$ is an even polynomial nonnegative on the real line. Pair conjugate roots and split the even multiplicities of real roots to write it as an absolute square of a complex polynomial of degree at most $2h_0$. Average the squares at $x,-x$, leaving the squares of the even and odd parts. Dividing back gives sums of squares of real polynomials of degree at most $h_0$ and $z(1-z)$ times sums of squares of degree at most $h_0-1$. Their quotient of moments is a weighted mean of the two kinds of Rayleigh quotient. Each single square with its indicated weight is admissible.

The power in (9) is critical for the local moment information. In the other direction $\gamma_d\ge1/(3d^4)$. A normalized nonnegative $q$ of degree at most $d-1$ obeys $q\le d^2$ by its shifted Legendre expansion, since $|P_j|\le1$ on $[-1,1]$ and $\sum_{j<d}(2j+1)=d^2$. The least second moment with this density cap is attained by filling $[0,1/d^2]$ at height $d^2$. Together with (12) this locates $\gamma_d$ at order $d^{-4}$.

### 4.2 Explicit constants and localization

Let $P_j$ denote the Legendre polynomial normalized at one. For an integer $r\ge100000$ put $T=r(r+1)$, $c_j=(1-j(j+1)/T)^2$ for $j\le r$ and
$$
 f_r(z)=\sum_{j=0}^{r-1}(2j+1)c_j P_j(1-2z).
$$
By orthogonality $\int f_r^2=\sum(2j+1)c_j^2\ge T/5-r$. Indeed use the left sums of $(1-x/T)^4$ at $j(j+1)$, whose increments are $2j+2$, then subtract at most $r$. Multiplication by $z$ gives coefficient
$[(2j+1)c_j-jc_{j-1}-(j+1)c_{j+1}]/2$
for $j<r$ by the three-term recurrence, omitting the first backward term. This equals $2(2j+1)(T-1-2j(j+1))/T^2$. The last coefficient at $j=r$ is $-2r^3/T^2$. Squaring gives
$$
 \int_0^1 z^2 f_r(z)^2\,dz
 =\frac4{T^4}\left[\frac{r^2(r^4+r^2+1)}3+\frac{r^6}{2r+1}\right],
 \qquad
 \frac{\int z^2 f_r^2}{\int f_r^2}<\frac{6.668}{r^4}.
 \tag{12}
$$
The finite sum uses $\sum_{j<r}(2j+1)[j(j+1)]^k$ equal to $r^2$, $r^2(r^2-1)/2$, $r^2(r^2-1)^2/3$ for $k=0,1,2$, by telescoping. The final inequality follows using $T\ge r^2$, $r\ge100000$. With $r=N/32$ we have $2r-2=d-1$. This proves $\gamma_d<6.668(32/N)^4$ and the stated numerical lower bound using $m>J_-/N^4$.

For (10) take $k=N/1024$, $r=31k$, $B=B_N<.000125$ and the Chebyshev factor
$$
 L_k(z)=\left[\frac{T_k((1+B-2z)/(1-B))}{T_k((1+B)/(1-B))}\right]^2 .
$$
Here $T_k$ is the first-kind Chebyshev polynomial. It gives $0\le L_k\le1$, and for $z\ge B$,
$$
 L_k(z)\le4e^{-4k\sqrt B}=4N^{-12}
$$
by $\operatorname{arcosh}((1+B)/(1-B))=2\operatorname{artanh}\sqrt B$. On $[0,B]$ one has $L_k(z)\ge1-4k^2z/(1-B)$. For example $T_k$ is convex increasing on $[1,\infty)$ by the hyperbolic representation and $T_k'/T_k\le k^2$ there. The bound continues trivially past $B$. Average against $f_r^2/\int f_r^2$ and use (12). The result exceeds
$1-4\sqrt{6.668}/(31^2(1-B))>.989$.

Now $q=f_r^2L_k/\int f_r^2$ has degree $d-1$, integral above $.989$ and second moment below $7939000/N^4$. If throughout $0<z\le B$ we had
$$
 S_\mu(z)\le .501J_0/N^4+3.7\cdot10^{-12}z^2,
$$
then (11) and the variation bound in §3 would give
$$
 .499\cdot .989 J_0
 \le 3.7\cdot10^{-12}\cdot7939000+.052N^{-8},
$$
which is false. The margin $.001J_0/N^4$ exceeds $4wN^{-990}$, so the same $z$ works in (10) for $\mu_U$. This proof uses the sign of the entire low spectral interval and takes a norm only on the discarded error.

### 4.3 What would suffice before a crossing is complete

The same calculation gives an upper estimate for **any** subinterval $J$ of a prescribed step with $a\le A(t,N)\le b$ throughout. No endpoint values are imposed. Form (7) with $J$ in place of $I$ and put
$$
 K_J=\sup_{0<z\le B_N}\frac{\max(0,S_{\mu_U,J}(z))}{z^2}.
$$
Only the sign of the final, integrated cumulative value is tested. No absolute value is placed inside the spectral or coupling integral. By (11) and the same localized polynomial,
$$
 -N^4\int_J U\,dt
 \le \frac{7939000\,K_J+.052N^{-8}}{.989}. \tag{12a}
$$
Indeed $m=-\int_J U$ can have either sign. On the narrow interval insert $S_{\mu_U,J}(z)\le K_J z^2$ and pay the tail in variation as above. For a negative $m$ the upper bound is immediate.

For example, the independent input $K_J\le7.4\cdot10^{-12}$ would give a strict upper bound $.000059403<J_-$, even after adding the retained error for the joined current. Hence on a complete crossing $K_I>7.4\cdot10^{-12}$. More generally a proposed uniform envelope $S_{\mu_U,J}(z)\le C z^{2+\eta}$ for $\eta>0$ would have to satisfy
$$
 C>7.4\cdot10^{-12}\left(\frac{N}{3072\log N}\right)^{2\eta}
$$
on each complete crossing. A finite constant of that kind would exclude all sufficiently large crossings. This is a sufficient test with an explicit margin. The upper estimate on $K_J$ itself remains unproved.

## 5. A second obstruction from the positive time spectrum

The preceding signed spectrum belongs to a conditional update. Here we go back to the physical time transfer on the same boxes. Two different tests give information about the smaller side. The first uses every excited state. The second tests a fixed finite rank.

### 5.1 An exact weighted speed and a time average at half the size

Write $z_j=\rho_j^N$ for the powers of the positive eigenvalue ratios, $z_0=1$. Set
$$
 x=\sum_{j>0}z_j,\quad y=\sum_{j>0}z_j^2,\quad D_*=\sum_{j>0}\sqrt{z_j},
 \qquad P_j=\frac{z_j}{1+x},\quad Q_j=\frac{z_j^2}{1+y}.
$$
Both normalizers are needed. On $I$, (3) gives
$$
 .0005\le x<.00629,\quad
 x(l)<.000500251,\qquad x(u)>.0062695. \tag{13}
$$
For the lower bounds use $x\ge e^{A/2}-1$. For the upper bounds use $2x(1-x)\le A$, on the small branch fixed by $x\le e^A-1$. Hence $\omega_j=P_j-Q_j>0$ for $j>0$.

For each positive mode define $d_j=\partial_t\log\rho_j$ almost everywhere. Equivalently it is the diagonal matrix element of $K'$ divided by the eigenvalue, less the same vacuum quotient. Thus the spatial half actions combine once, the time-link Haar integral is differentiated with its original weight, and the subtraction is at the same coupling. For the equivalent joined spatial and temporal formula see [the joined response paper, (3)](WILSON_JOINED_RESPONSE_AND_THE_TWO_PERIOD_CANCELLATION_20261227_70FCED_6F42.md#L55). At a multiple eigenvalue use the eigenvalues of the compression of $K'$ for the one-sided slopes. Indeed on an isolated positive spectral block differentiating an orthonormal frame cancels the two frame terms, and finite dimensional min-max gives those slopes. Ordered eigenvalues are locally Lipschitz by the operator norm bound. At simultaneous differentiability points the ordered slopes agree inside a tie. All trace differentiations below are justified directly by the product rule on integer powers, or by the diagonal sums dominated locally by a constant times $\sum \rho_j^{N-1}$. Hilbert–Schmidt summability suffices.

Define the positive quantity $\mathcal L$ and the signed mean $\mathcal V_I$ by
$$
 \mathcal L=2\sum_{j>0}\omega_j\log(1/z_j),\qquad
 \mathcal V_I=
 \frac{\displaystyle\int_I \frac{2N}{A}\sum_{j>0}\omega_j d_j\,dt}
      {\displaystyle\int_I \mathcal L/A\,dt}.
 \tag{14}
$$
The logarithmic sum converges by the half power trace. Equivalently this is a weighted average of $d_j/(-\log\rho_j)$ over both mode and coupling. The weighting is part of the statement. Differentiation of both traces gives $2N\sum\omega_j d_j=A'$ since the vacuum derivative cancels. Hence the numerator in (14) is $\log(25/2)$ on the strip. By (4) the same numerator is $-192N^4\int_I(U+V)/A$. No positive-part derivative or monotonicity is required.

**Theorem 3.** With $\bar A_s=w^{-1}\int_I A(t,s)\,dt$,
$$
 \boxed{\displaystyle
 \mathcal V_I\ge
 \frac{\log(25/2)}
 {2.0001\,w\,(\log2000+.00315+13.5\bar A_s)} .} \tag{15}
$$
In particular $\mathcal V_I\le .4$ forces $\int_I A(t,s)\,dt>.14767$ and $\bar A_s>.965$. If $\bar A_s\le31/200$, the speed exceeds $.851$. On all sufficiently late steps, where the step width is below $.13$, the same half-size cap forces speed above $1.001$.

**Proof.** The key entropy estimate is
$$
 \mathcal L
 \le \frac{2}{1+x}\sum_{j>0}z_j\log(1/z_j)
 \le \frac{4x}{1+x}\log(D_*/x).
$$
For the second inequality average $\log(1/\sqrt{z_j})$ with probabilities $z_j/x$ and apply concavity. Also $4x/((1+x)A)\le2/(1-x^2)<2.0001$. The half power trace can be bounded without an assumption on the spectrum at other couplings.

At the same $t$ and time length $s$, double the three spatial lengths from $2s$ to $4s$, one at a time. Write $a_j$ for the time defect after $j$ doublings, so $a_0=A(t,s)$. At a given step use the eigenvalue probabilities $p_k$ of that geometry at time $s$, including the top. If $b_j$ denotes the old spatial defect at length $2s$ along the axis to be doubled, then
$$
 a_{j+1}=-\log\sum_k p_k^4-2b_j,\qquad
 b_j\ge0,\qquad \sum_k p_k^2=e^{-a_j}.
 \tag{16}
$$
For the short partition the new log is twice the old log minus $b_j$. For the partition at time $2s$ exchange the doubled spatial axis with time. This gives the old partition at time $4s$. Positivity of transfer along the spatial axis gives $b_j\ge0$. This is the geometry of [the transverse comparison](../LEAN/aperanton/Aperanton/SwapDefectEnlargement.lean#L711). Jensen with weights $p_k$ gives $\sum p_k^4\ge(\sum p_k^2)^3$. Therefore $a_3\le27a_0$. At the final geometry
$$
 2\log(1+D_*)=a_3+\log(1+x),
 \qquad
 \log(D_*/x)\le13.5A(t,s)+.00315+\log2000 .
$$
Combine the inequalities and integrate with the exact numerator of (14). This proves (15). For the decimal implications use $w<.153$, $\log(25/2)>2.52572$, $\log2000<7.60091$ and $c\log2<.13$ for the limiting width.

There is a signed smaller-box consequence even when the smaller defect reverses. Put $g(t)=1$ on $[\alpha,l]$ and $g(t)=(u-t)/w$ on $[l,u]$. By Fubini,
$$
 -192s^4\int_\alpha^u g(t)(U_s+V_s)\,dt
 =\bar A_s-A(\alpha,s).
$$
Thus $\mathcal V_I\le.4$ forces this joined integral above $.9525$. This statement keeps the same upper time $u$. The smaller box has its own two normalizers. The integral has a triangular weight on the actual strip.

### 5.2 A fixed rank test on the very same strip

For $r=2^{49}$ let $R=\sum_{1\le j\le r}\rho_j^N$, including multiplicities, and define
$$
 \mathcal C_r(t)=
 \frac{\sum_{1\le j\le r}\rho_j^{N-1}\rho'_j}
      {r^{1/N}R^{1-1/N}-R}.
$$
The Wilson transfer has infinite positive rank on invariants because convolution has strictly positive multipliers in every spin and there are infinitely many independent functions of a spatial loop. The denominator is positive. This is the [signed rank current](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L39) with a different rank. Its primitive follows immediately by differentiating $R$ at the common differentiability points,
$$
 \int_l^u\mathcal C_r\,dt=
 \log\frac{1-(R(l)/r)^{1/N}}{1-(R(u)/r)^{1/N}} . \tag{17}
$$
The tail remains in both original partitions.

**Theorem 4.** On a complete crossing, either the mean of $\mathcal C_r$ over $I$ is greater than $.4$ or
$$
 A(u,s)>1.048,\qquad -192s^4\int_{\alpha}^u U_s\,dt>1.035 .
 \tag{18}
$$
The large rank is a spectral test. The proof evaluates no list of Wilson eigenvalues.

**Proof.** Suppose the rank mean is at most $.4$. Let $p_0=e^{-.0612}$ and $x_0=.000500251$. By (13) and (17),
$$
 R(u)\le r[1-p_0+p_0(x_0/r)^{1/N}]^N
 \le r(x_0/r)^{.94062}<.005904 .
$$
Indeed $L=\log(r/x_0)<42$, $1-e^{-L/N}\ge (L/N)(1-42/N)$ and $p_0(1-42/2^{22})>.94062$. At $u$ the omitted weight exceeds $.0003655$. With $d_*=\sqrt{z_{r+1}}$ the ordered tail satisfies
$$
 x-R\le d_*(D_*-r d_*)\le D_*^2/(4r).
$$
Hence $D_*>906000$ and $a_3>2\log(906001)-\log(1.00629)>27.427$. Already $a_3\le27a_0$ forces $a_0>1.015$.

For the stronger value, use the [sharp purity comparison](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L153) just on the first spatial change. If $a_0\le1.048$, then $\sum p_k^2\ge q=e^{-1.048}$ and
$$
 \sum p_k^4\ge 2(d_*')^4+b_*^4,\qquad
 b_*=(1-\sqrt{2(3q-1)})/3,\qquad d_*'=(1-b_*)/2 .
$$
For completeness, on a finite simplex minimize the fourth moment given the sum and second moment. On the positive support either all entries agree or the multiplier equation is cubic with at most two positive roots. The smaller root cannot occur twice. The exchange direction between two copies lies in both constraint tangents and the Lagrangian Hessian there is strictly negative, since the derivative of that cubic at its smaller positive root is negative. Thus for purity between $1/3$ and $1/2$ the minimizer has two equal larger entries and one smaller. The minimum increases with purity on each branch, by moving mass from the small entry equally to the larger ones, continuously through the uniform endpoints. For a countable list merge the tail into one entry and pass to the limit. This proves the displayed bound. Its right side exceeds $e^{-3.0474}$. By (16) and two more applications of Jensen we get $a_3\le9\cdot3.0474=27.4266$, impossible.

Finally $A(\alpha,s)\le.0125$, so (4) at the smaller size gives the joined integral above $1.0355$. For $s=2^{k+i-1}$ the wire estimate still gives $\|\ell_s-1\|_\infty\le4s^{-990}$. Indeed the straight convolution length in W §3.1 is at most $66+24i$ by $t_i<.43+.16i$. Now $s/(66+24i)\ge1000\log_2s+1$ even at $k=22$, first at $i=0$ and then by doubling. This suffices for the absolute error bound without any strip hypothesis on $A(t,s)$. The coupling integration at fixed smaller size ends at $u$, so the retained term costs less than $.0005$ in the units of (18). This proves (18).

**Arithmetic checks.** The tight logarithmic comparisons in this section can be reproduced by reducing the positive argument to $2^k y$, $1\le y\le2$, using
$$
 \log y=2\sum_{j=0}^{24}\frac{v^{2j+1}}{2j+1}+\varepsilon,\quad
 v=\frac{y-1}{y+1},\qquad
 0\le\varepsilon\le\frac{2v^{51}}{51(1-v^2)} .
$$
The same formula gives $\log2$. For example $41.56461<\log(r/x_0)<41.56462$, $2\log(906001)-\log(1.00629)>27.4273$, and $.35063832<q<.35063833$ gives $2(d_*')^4+b_*^4>.0474841>e^{-3.0474}$. These are arithmetic margins, independent of evaluation of any unknown Wilson expectation.

## 6. Scope and the outstanding estimate

The sharpness in §4 is for the one-sided moment problem. The exact transfer calculation in §5 adds independent information on these Wilson boxes. The sign-change theorem is unconditional at almost every coupling. Equations (2), (5), (10), (15) and (18) are implications for a complete first-failure strip, with the indicated extra assumptions where stated. The prefix counterexamples in W allow large relative gain at much smaller defect and supply no example of such a crossing.

The later [exterior histories paper, §5.3](../III_WilsonCube_TerminalResponseAndSignedExteriorHistories_20261227_23797073A7F5.md#L263) at `f882721bf942ce653b3f3d24befc1ddb09e2f20a` isolates low modes for a diagonal exterior response. In (7) the two entries are different, and its signed cumulative value is taken after integrating in the coupling. A lower bound on a diagonal spectral norm alone cannot determine this sign.

One concrete remaining route is to prove
$$
 S_{\mu_U}(z)\le J_0/(2N^4)+3.7\cdot10^{-12}z^2,\qquad
 0<z\le(3072\log N/N)^2
$$
on the candidate first-failure intervals. By (10) this would exclude them. The moment argument proves the obstruction to such a bound on a crossing, and supplies no uniform estimate of that sign. Another route is to control the two simultaneous alternatives of §5 directly. In particular, neither the rank ceiling nor a sufficient half-size ceiling has been assumed true of Wilson fields.

No new Lean file, compiler run or root is claimed. The [2918 verification record](../LEAN/aperanton/Probes/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D/Verification.txt) concerns its own declarations. The expired queue for the older draft did not deliver a compiler verdict. Every transfer and projection here is at finite cutoff. Even a successful endpoint induction on a common base would still leave other hypotheses of [2908](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1375), including charge and expansion, before a physical continuum gap could be concluded.
