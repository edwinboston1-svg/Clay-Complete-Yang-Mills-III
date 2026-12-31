# Two physical cuts and the flux across a Wilson transfer level

**27 December 2026 · 6F42 · finite-volume paper proof**

I continue [V, Vacuum transport and the cost of a signed Wilson step](WILSON_VACUUM_TRANSPORT_AND_THE_COST_OF_A_SIGNED_STEP_20261227_64283A_6F42.md), commit 0bd57d6547. I use [W, the earlier cap comparison](WILSON_INNOVATION_BIAS_AND_TRANSPORT_OF_THE_SPECTRAL_CAP_20261227_E279DD_6F42.md), [D, the large strip](WILSON_DIAGONAL_FLUX_ON_THE_CROSSING_STRIP_20261227_0CFB29_6F42.md), and [K, the signed rank response](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md).

**Result.** I evaluate the score given both physical cuts and obtain an exact signed flux formula for the high part in V (24). It pays the $.22w$ test on an explicit range of short paths and under a weaker quarter-size hypothesis than the one in V (25). A violation forces simultaneous signed changes of an exponentially large collection of modes on the actual Wilson path. There is a separate necessary response on the low list unless a large thermal multiplicity occurs. The general $.4$ ceilings and the uniform $.28$ conclusion are open. No first hit is asserted to exist.

## 1. Domain and normalization

Use SU(2) probability Haar, $\chi=2\operatorname{Re}$ on unit quaternions and $e^{t\chi}$ once per unoriented face. Fix one dyadic $M\ge2^{22}$. At any integer $i\ge0$ put
$$
 N=2^iM,\quad s=N/2,\quad c_0=11/(6\pi^2),\quad t_{-1}=.32957,\quad
 t_i=c_0(2+i\log2+(51/121)\log(2+i\log2)).
$$
This is the defining carrier, intercept $2c_0$ and zero corrections in [#492, lines 604–620](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604). Throughout $[a,b]\subseteq[t_{i-1},t_i]$, $a<b$, $w=b-a<.153$, $t\le.2\log n$, $n=N$ or $s$. Check the first two increments and concavity thereafter, and bound the derivative in $i\log 2$ by $.2$ after $i=6$, as in V §1.

The spatial slice has side $2n$, $v=(2n)^3$ vertices and $m=3v$ positive spatial links. Write $K=W_0 k_t W_0$ for the time-link integrated Wilson transfer, $W_0=\exp(t S_{\rm sp}/2)$, $S_{\rm sp}$ the slice sum. Put $T=K/\lambda_0$, with positive unit Haar vacuum $\Omega$, $\pi=\Omega^2 dx$. Write $\rho_j=\lambda_j/\lambda_0$, $\psi_j=\Omega\varphi_j$ for a real orthonormal Haar eigenbasis on the positive modes, with vacuum $j=0$. Define
$$
 h=n/2,\quad z_j=\rho_j^n,\quad e_j=-\log\rho_j,\quad E_j=n e_j,\quad
 D_j=(\log\rho_j)',\quad X=\sum_{j\ge1}z_j,\quad B_p=\operatorname{Tr}T^p .
$$
All mode sums below exclude the vacuum unless specified. Attenuations $e_j$ here are dimensionless one-step logarithms. They are unrelated to any coupling correction. The short and full partition functions are $H=\operatorname{Tr}K^n$, $F=\operatorname{Tr}K^{2n}$. Thus $A(t,n)=\log(H^2/F)=2\log(1+X)-\log B_{2n}$. The raw balance in [#1501, lines 44–68](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44) is $e^{-rt}(46F-45H^2)$ with an independent real tilt $r$, separate from the rank used below.

Write $L=K^h$. Against the two endpoint Haar measures the pairs, starting densities and normalized transitions are
$$
\begin{array}{lll}
 p_H=L^2/H,&\mu(x)=K^n(x,x)/H,&P(x,y)=L(x,y)^2/K^n(x,x),\\
 p_F=LK^{3h}/F,&\nu(x)=K^{2n}(x,x)/F,&
 Q(x,y)=L(x,y)K^{3h}(x,y)/K^{2n}(x,x).
\end{array}                                                     \tag{1}
$$
Products of kernels here are pointwise. The interior of the common length-$h$ slab is divided by $L(x,y)$ in both laws. The likelihood on that record is $p_F/p_H$ once. Under further restriction it is its short-law conditional expectation.

The two domains are as follows.

* For $n=N$ stay throughout on $.035\le A(t,N)\le.10$. Thus $X<.052732$. Where specified use $A(a,s),A(b,s)\le.28$ at the two ends only. By D (3) this gives $R>.015707$ at both ends, $R=\sum_{1\le j\le r} z_j$, $r=16384$. A complete strip has endpoint values $.035,.10$ in order.
* For $n=s$ take $a=t_{i-1}$, $A(a,n)<.10$, $A(a,n/2)\le.28$, $b$ the first hit of $.28$ at $n$ on this step. Some upper estimates work up to any earlier $b$ with the specified stop. By W (12) and V (24), $X(a)<.052732$, $D_{1/2}(a):=B_{n/2}(a)-1<11.29$, $X(t)<.167$ and at a hit $X(b)>.15027$. The starting half-power estimate uses the preceding **uniform smaller success**. Its numerical constant uses the sharpened paper transverse calculation D (3).

The conditional comparisons below are pathwise statements at deterministic couplings. Primes are almost-everywhere derivatives of ordered modes. On a tied positive block the two ordered one-sided derivative lists are the eigenvalues of the compressed derivative in opposite orders, by min–max after isolating the finite block. At simultaneous differentiability the compression is scalar. Use a common null set and measurable bases on split blocks. Every statement below about the full signed derivative is independent of that choice. Level set derivatives of absolutely continuous real functions vanish almost everywhere on the level set.

## 2. Exact conditional score given both cuts

Use the smooth equivariant solution of $\operatorname{div}(\Omega^2u)=-\partial_t\Omega^2$ in [V (2)](WILSON_VACUUM_TRANSPORT_AND_THE_COST_OF_A_SIGNED_STEP_20261227_64283A_6F42.md#L45). Let $\mathcal D=\partial_t+u(x)\cdot\nabla_x+u(y)\cdot\nabla_y$. The normalized transition kernel against $\pi$ and its powers are
$$
 p_j(x,y)=\frac{T^j(x,y)}{\Omega(x)\Omega(y)}\quad (j\ge1).
$$
The subscript on $p_j$ in this section indicates a length. The vacuum two-cut law is $\pi(dx)\pi(dy)p_h(x,y)$. It differs from both laws (1). For instance, relative to this product reference $p_H$ has density $p_h^2/B_n$ and $p_F$ has density $p_h p_{3h}/B_{2n}$.

In an open temporal frame use the unprojected one-step kernel $W_0(x)\exp(2t\sum x_e\cdot y_e)W_0(y)/\lambda_0$ in place of $T$ and write $p_j^{\rm fr}$ for its normalized powers. Its top is the same by simultaneous gauge equivariance and simplicity. The adjacent vacuum pair of V (3) has density $p_1^{\rm fr}$ against $\pi\otimes\pi$. Continuity of the marginal gives
$s_u=\mathcal D\log p_1^{\rm fr}$,
because $\partial_t\log\Omega^2+u\cdot\nabla\log\Omega^2+\operatorname{div}u=0$. For $S_h=\sum_{i=0}^{h-1}s_u(X_i,X_{i+1})$, the exact result is
$$
 \mathbb E[S_h\mid X_0=x,X_h=y]_{\rm fr}
   =\mathcal D\log p_h^{\rm fr}(x,y),\qquad
 \boxed{\mathbb E[S_h\mid x,y]_{\rm physical}
   =\sigma_h(x,y):=\mathcal D\log p_h(x,y).}                 \tag{2}
$$
Here the second experiment keeps the original spatial slice configurations, drawing the temporal links with their normalized conditional density on each step. The score is read after changing to the open temporal frame. Conditioning on the physical end slices averages the relative endpoint gauge with its **bridge** weight, including its denominator. In particular if $\mathcal A_y$ integrates the gauge of the second endpoint against product Haar,
$$
 p_h=\mathcal A_y p_h^{\rm fr},\qquad
 \sigma_h=\frac{\mathcal A_y(p_h^{\rm fr}\,\mathcal D\log p_h^{\rm fr})}
                 {\mathcal A_y p_h^{\rm fr}} .
$$
The commuting projection gives the first identity. The gauge change on an open chain is a successive change of spatial variables preserving Haar, with the product of the temporal gauges Haar before applying the Wilson weight. Equivariance commutes the material derivative with $\mathcal A_y$. In a periodic law only this open slab is gauged in this argument. Its complement supplies the other factors of (1).

For a direct proof differentiate the composition integral for $p_h^{\rm fr}$ against $h-1$ copies of $\pi$. The derivative of each interior marginal is a negative divergence. Integration by parts puts its field on both adjacent factors, giving exactly the sum of one-step material derivatives. All kernels are smooth and strictly positive at fixed volume. Divide by the endpoint kernel. Equivalently, at the physical cuts
$$
 \sigma_h=\partial_t\log K^h-h\lambda_0'/\lambda_0
 + (u(x)\cdot\nabla_x+u(y)\cdot\nabla_y)\log K^h
 -\sum_{z=x,y}(\partial_t+u(z)\cdot\nabla_z)\log\Omega(z).
$$
The first term is the conditional expected slab action with the two outside spatial halves. Dropping the last terms would lose the vacuum normalization. Both row and column means of $\sigma_h$ under the vacuum pair vanish, by differentiation of $\int p_h(x,y)\pi(dy)=1$ with the transported measure. These are not the periodic means.

### What survives the endpoint integration

For a weight list $a_j\ge0$ define
$$
 G_h=\sum a_j(\rho_j^{-h}\varphi_j(x)\varphi_j(y)-1),\qquad
 R_h=\sum\frac{a_j}{2\rho_j^h}(\varphi_j(x)-\varphi_j(y))^2 .
$$
All lists below are finite or have $\sum a_j\rho_j^{-h}<\infty$ at each fixed cutoff. Write $\langle\cdot\rangle_h$ for the physical vacuum pair, $\mathbb E_a$ for the **one-step** difference tilt of V (6), and $L_a=\sum a_j(\rho_j^{-1}-1)$. Then
$$
 \boxed{\frac nh\langle G_h\sigma_h\rangle_h
 =-\frac nh\langle R_h\sigma_h\rangle_h
 =n\sum a_jD_j=-nL_a\,\mathbb E_a s_u.}                        \tag{3}
$$
Indeed, conditioning the two outer eigenfunctions on an edge contributes $\rho_j^{h-1}$ and V (5) gives $\rho_jD_j$ on that edge. The factor $h$ counts its positions. The two one-sided squares vanish in the pairing by the marginal identities. This verifies V (14) with the negative sign for $R_h$. The same **conditional score function** occurs in the two periodic bridges with the physical cuts fixed. Changing its averaging measure requires (1).

The lower bound V (17a) checks algebraically since $\langle R_h\rangle_h=\sum a_j(\rho_j^{-h}-1)\ge hL_a$ and $n/h=2$. Its premise V (15) is a conditional **absolute** moment of the unintegrated score. In the proof there the witness is centered given the held links, hence also given the cuts. Its pairing with $\sigma_h$ is exactly zero. One can condition first on the endpoint gauge in (2) to see this for physical endpoints as well. That lower bound gives no obstruction to either sign of (3). I use no such absolute path bound below.

There is a direct way to check narrow spectral separations. Set $\mathcal A=u\cdot\nabla+\tfrac12\operatorname{div}u$ on smooth Haar functions. It is skew symmetric. The Haar kernel of the differentiated endpoint density satisfies
$$
 \Omega(x)\Omega(y)\,p_h(x,y)\sigma_h(x,y)
       =(T^h)'(x,y)+[\mathcal A,T^h]\,(x,y).                  \tag{4}
$$
This follows by expanding (2), using continuity and integrating the right action of $\mathcal A$ by parts. The $ij$ matrix element is
$$
 \left(\sum_{v=0}^{h-1}\rho_i^v\rho_j^{h-1-v}\right)
       \langle\psi_i,T'\psi_j\rangle
       +(\rho_j^h-\rho_i^h)\langle\psi_i,\mathcal A\psi_j\rangle .
$$
This includes equal blocks with no small denominator. The diagonal is $h\rho_j^hD_j$. Pairing with $\sum a_j\rho_j^{-h}|\psi_j\rangle\langle\psi_j|$ drops all off-diagonal entries, however close the eigenvalues. The subtracted vacuum entry is zero. A change in the endpoint transport adds only a commutator, and cannot change a single diagonal. This also explains why iterating the time filter of W §1, whose multiplier is one on every equal block, buys no further reduction here. A moving noncommuting projector would still have the divided differences of W (2). We use ordered scalar primitives, never a frozen spectral projector at another coupling.

## 3. What a failed rank bound costs in the conditioned spectrum

Use $\alpha(R)=(r/R)^{1/n}$, $\Delta(R)=R(\alpha(R)-1)$ and at each $t$ the rank list $a^r_j=1_{\{j\le r\}}z_j/(n\Delta(R))$ on excited labels. Write $B=(R/r)^{1/n}$ in this section only, and $\beta_j=D_j/(\rho_j^{-1}-1)=-\partial_t\log(1-\rho_j)$. Equation (3) gives
$$
 \int_a^b\frac{\sum_{j\le r}z_jD_j}{R(t)(\alpha(R(t))-1)}\,dt
 =\log\frac{1-B(a)}{1-B(b)},\qquad
 -\mathbb E_{a^r}s_u=\frac{\sum a^r_j(\rho_j^{-1}-1)\beta_j}{L_{a^r}} .
                                                               \tag{5}
$$
Indeed $B'=B\sum z_j D_j/R$. The inverse denominator stayed inside the integral. For the stronger normalized bias test write $\xi=\int_a^b nL_{a^r}\,dt$. For the requested rank-derivative mean use $\xi=w$. These are different. In the former case $0<\xi\le w$ and the exact factor is
$$
 nL_{a^r}=\frac{\exp((H_{1-1/n}(p)-\log R)/n)-1}
 {\exp(\log(r/R)/n)-1},\qquad
 H_{1-1/n}(p)=n\log\sum_{j\le r}p_j^{1-1/n},\quad p_j=z_j/R.
$$
This follows by summation, with $0\le H_{1-1/n}\le\log r$. In particular a $.4$ bound in weight $nL_{a^r}$ implies the rank mean, with no converse assumed.

**Quantitative obstruction on the actual rank.** Suppose $R(b)>.015707$ and (5) exceeds $.4\xi$ with either convention. Then a set of labels carrying **more than $.04\xi$ of the terminal rank probability** satisfies
$$
 \int_a^b\beta_j\,dt>.39\xi .                                \tag{6}
$$
For a complete strip with upper smaller control the conclusion strengthens to more than $.21w$ of the probability with integral $>.45w$. No control of the other endpoint at size $s$ is needed for this last assertion. Throughout this comparison $\xi$ refers to the restored full integral. A test based on cut data must first restore its errors.

To prove it, if (5) exceeds $c\xi$ then $B(a)<1-e^{c\xi}(1-B(b))$. Put $Z_j(d)=(1-e^{d\xi}(1-\rho_j(b)))_+$ for $0<d<c$. By the triangle inequality on the $r$ entries (or its reverse applied to the constant column),
$$
 \sum Z_j(d)^n\ge r(1-e^{d\xi}(1-B(b)))^n.
$$
Indeed $\rho_j(b)\le1-e^{-d\xi}+e^{-d\xi} Z_j(d)$. Outside the labels in (6) with threshold $d\xi$ one has $Z_j(d)\le\rho_j(a)$, and always $Z_j(d)\le\rho_j(b)$. The terminal fraction of the specified labels is therefore greater than
$$
 [1-(e^{d\xi}-1)(\alpha(R(b))-1)]^n
 -[1-(e^{c\xi}-1)(\alpha(R(b))-1)]^n .
$$
Here $12.64<\log(r/R(b))<13.86$. For $c\le.503$ both powers exceed $e^{-1.12}$, using $n\ge2^{22}$ and $n\log(1-x)\ge-nx/(1-x)$. Integrate the derivative in the exponent parameter to bound the difference below by $12.64 e^{-1.12}(c-d)\xi$. Use $(c,d)=(.4,.39)$ or $(.503,.45)$ with D (6), respectively. At a complete strip the latter premise also follows immediately from $R(a)<.01782$, $R(b)>.049327$ and the primitive (5), using the sharper endpoint estimates of D (6) if needed.

Each such label necessarily has the following signed flux on a specified interval in its gap coordinate. Put $g_j=1-\rho_j$, $g_*=g_j(b)$. Then
$$
 \int_a^b 1_{\{g_*<g_j(t)<g_*e^{d\xi}\}}\,
 \frac{\langle\varphi_j(x)\varphi_j(y)\sigma_h\rangle_h}
      {h\rho_j^h(\rho_j^{-1}-1)}\,dt =d\xi .                 \tag{7}
$$
Use (3) and clip $\log(g_j/g_*)$ to $[0,d\xi]$. This keeps every return with its sign. Equation (7) is a necessary diagnostic. The physical list (5) has not been replaced by a terminal test in any upper estimate.

## 4. Smaller comparison and the original two lists

At $n=s$ use exactly the speed one half from V (24),
$$
 \kappa=(n+2)e^{-(b-t)/2}-2,\quad k=2\lfloor\kappa/2\rfloor,\quad
 \theta=(\kappa-k)/2,\qquad
 y_t(e)=(1-\theta)e^{-ke}+\theta e^{-(k+2)e}.
$$
Write $y_j=y_t(e_j)$, $Y=\sum y_j$ and use
$$
 f_j=(1-\theta)(k/n)\rho_j^k+\theta((k+2)/n)\rho_j^{k+2},
 \qquad \mathscr M_j=\frac{\kappa+2}{2}\rho_j^k(1-\rho_j^2).
$$
Off knots $k/n>.9263$, $k+2\le n$ and $\theta'=(\kappa+2)/4$. At $b$ use $y_b(e)=e^{-ne}$. The polynomials agree across every knot. Thus $y_j'=nf_jD_j-.5\mathscr M_j$. The physical response is at these linear coefficients throughout. There is no curvature-test weight in this formula.

By Hölder at $a$,
$Y(a)\le X(a)^{.8526}D_{1/2}(a)^{.1474}<.1164$.
Let $d$ be the first time $Y=.15027$, which exists at a first smaller hit since $Y(b)=X(b)>.15027$. The original width is $w$ even when $d<b$. In this and subsequent sections use $q=1/8$ for the **attenuation**, so the transfer ratio threshold is $e^{-1/8}$. Define
$$
 \Gamma(t)=\min(4t,\ 2+\tfrac43\log(6(16t)^{3/2})),\quad
 C_{\rm uv}=2m\Gamma(t),\qquad
 a^l_j=f_j1_{\{e_j\le q\}},\quad
 a^u_j=f_j1_{\{q<e_j<C_{\rm uv}/n\}}.
$$
Let $\mathscr M^l,\mathscr M^u$ denote the sums on those sets. For each $j$ in the low list,
$$
 \frac{nf_j(\rho_j^{-1}-1)}{\mathscr M_j}
 =\frac{2((1-\theta)k+\theta(k+2)\rho_j^2)}{(\kappa+2)\rho_j(1+\rho_j)}
 \le\frac{2e^{1/8}}{1+e^{-1/8}}<1.21 .                       \tag{8}
$$
The actual low ceiling sought is the integrated bound
$-\int^\circ nL_{a^l}\mathbb E_{a^l}s_u\le.4\int^\circ nL_{a^l}$
over $[a,d]$. This would make the integrated low excess at most $-.016\int^\circ\mathscr M^l$. The actual high test is
$$
 I_u^\circ=\int^\circ_{[a,d]}
   [-nL_{a^u}\mathbb E_{a^u}s_u-.5\mathscr M^u]\,dt\le.22w . \tag{9}
$$
In all occurrences of (3) for these tests the list, powers, endpoints and transfer are evaluated at the **same coupling**. The two masks are complementary up to the far tail, with ties in the low one. We verify the exception prices next.

## 5. Hard record, exceptional couplings and a sharper trace bound

Use the same open triple $z,x,y$ and $B,V,\delta_j$ of [W (3)–(4)](WILSON_INNOVATION_BIAS_AND_TRANSPORT_OF_THE_SPECTRAL_CAP_20261227_E279DD_6F42.md#L67). Here $B$ now means the spherical current. To specify it set $k^\circ(x,y)=\exp(2t\sum x_e\cdot y_e)$, $g_z=e^{tS_{\rm sp}}k^\circ(\cdot,z)$, $g=W_0\Omega$, $h_0=\Omega/W_0$, $b_0(t)=\int e^{t\chi}$ and $\mu_1=(\log b_0)'$. Write $\mathscr D$ for $t^{-1}\partial_{\rm out}-\mu_1$ using the extension solving $(\Delta-4t^2)\mathcal U=0$ on each link ball, with sum subscript $\Sigma$. Then
$$
 B=\mathscr D_\Sigma g_z/g_z-\sum_e(2x_e\cdot y_e-\mu_1),\quad
 V=S_{\rm sp}+\tfrac12(\mathscr D_\Sigma g/g+\mathscr D_\Sigma h_0/h_0),\quad
 \delta_j=\varphi_j(y)-\rho_j\varphi_j(x).
$$
The common event and the full derivative are
$$
 R_t=84e^{16t},\quad L_*=44\log n,\quad
 \mathcal G=\{|B|\le18(\sqrt{96n^3R_t L_*}+2R_tL_*/3)\},\qquad
 D_j=\mathbb E[(\varphi_j^2(x)-1)(V-\pi V)+B\delta_j^2/(2\rho_j^2)] .
$$
The cut inserts the unnormalized $1_{\mathcal G}$, replacing $\pi V$ by $\mathbb E[V\mid\mathcal G]$ and centering $B$ at $\mathbb E[B\mid z,y,\mathcal G]$. The changes in these means from the originals are respectively
$$
 -\frac{\mathbb E[(V-\pi V)1_{\mathcal G^c}]}{\Pr(\mathcal G)},\qquad
 -\frac{\mathbb E[B1_{\mathcal G^c}\mid z,y]}{\Pr(\mathcal G\mid z,y)}.
$$
They use $\mathbb E[B\mid z,y]=0$. For this cut or the prior uncentered one, V (10) gives
$|n\sum a_j(D_j-D_j^\circ)|\le25000 n^{-12}\sum a_j\rho_j^{-2}$.
For the low list the sum is at most $.15027e^{1/4}$. On the rank with both smaller endpoints controlled one can clip the primitive (5) at $R=.015707$, keeping the varying denominator on its active set. There the sum is at most $R\alpha(R)^2/(n\Delta(R))$ and $n\Delta(R)>.198$. Clipping the numerator integral in this way does not clip the scale $\xi$ in the normalized test.

For **all** $f_j$ use the signed outer factor
$$
 G_*=\sum_{p=k,k+2}c_p\left(\frac{T^{p-2}(z,y)}{\Omega(z)\Omega(y)}-B_p\right),
 \qquad c_k=(1-\theta)k/n,\quad c_{k+2}=\theta(k+2)/n .
$$
Take $\bar Y$ to be the sum of $6\mu_1(6t)-r_e\mu_1(tr_e)$ over $4v$ positive middle stars divided by $4v$. Each bond uses its six inverse returns in its endpoint frame, sum of length $r_e$, density $\exp(2tU_e\cdot\sum u_{ep})/b_0(tr_e)$ and separate bond integration. The $4,1,3$ incidences and reversibility give $n\sum f_jD_j=-nv\mathbb E[G_*\bar Y]$ by K (2). Kernel composition gives $\mathbb E G_*=0$, $\mathbb E|G_*|\le2(1+Y)$ and $|\bar Y|\le12$. Subtracting the product with both factors centered on the good event and indicator retained leaves exactly
$\mathbb E[1_{\mathcal G^c}G_*(\bar Y-\mathbb E[\bar Y\mid\mathcal G])]$.
Since $\Pr(\mathcal G^c\mid z,y)\le n^{-40}$ and the factor is outer measurable, the full error after scaling is $<10^{-180}$. For the upper arm use the full angular numerator minus the low spherical numerator, restoring these errors before the far tail. This controls the needed aggregate without requiring a good-event estimate for an arbitrary single tiny eigenvalue. All other clipped diagnostics in this paper are on the restored signed laws.

**A trace improvement.** For all $t\in[a,b]$ one has
$$
 \operatorname{Tr}T\le(e^{2t}/b_0(t))^m
          \le \exp(.75m\Gamma(a)).                           \tag{10}
$$
Indeed the unprojected time convolution dominates its positive constant harmonic in the quadratic form order. The spatial gauge projection commutes with it and fixes constants. Thus $K\ge b_0(t)^m|W_0\rangle\langle W_0|$ and $\lambda_0\ge b_0(t)^m\int W_0^2$. The diagonal upper bound for $\operatorname{Tr}K$ is $e^{2mt}\int W_0^2$. For the second inequality use $b_0\ge1$, $2t\le2(a+.153)<3a$. If $a<1$, $\Gamma(a)=4a$ on the stated range. For $a\ge1$ also use the chord ball of radius $t^{-1/2}$, with Haar mass at least $t^{-3/2}/6$ by integrating the sphere density as in V §5. Then $\log(e^{2t}/b_0)\le1+\log6+1.5\log t<.75(2+\tfrac43\log(6(16a)^{3/2}))$.

In particular, writing $C_*=.9m\Gamma(a)$, uniformly on the stopped path
$$
 \sum_{n e_j\ge C_*}\rho_j^{k-1}
 \le\exp\big([.75-.9(k-2)/n]m\Gamma(a)\big)
 < e^{-.083m\Gamma(a)}.                                      \tag{11}
$$
Since $|K'|\le12v K$ pointwise, $|D_j|\le12v(1+\rho_j^{-1})$. Hence the total absolute derivative and compensation there cost at most $(192 n^4+n+2)e^{-.083m\Gamma(a)}<10^{-30}$ per unit coupling, including at $C_{\rm uv}$, which is larger. No adaptive spectral cut was differentiated.

**Coupling correction for a separated upper arm.** Use a single $\mathcal T$ with $|\mathcal T|\le 10^{-10}w^2/N^4$ and original width $w$ on all stopped tests. Use the least allowance or the empty set when several intervals are simultaneous. V §4 pays $52\cdot10^{-10}w^2$ for the clipped rank, and the angular estimate here costs $<222n^4$ per coupling before removal. For the low arm $192n^4e^{1/8}Y<33n^4$. We need a two-sided estimate when restoring the high arm by itself, including its negative compensation.

On a single interpolation cell, $B_k\le1.151/(1-\theta)$ before the stop. At the first starting point $B_k(a)<13$ and at each subsequent start $B_k\le1.151$. Since $0\le(\log\operatorname{Tr}K^k)'/k,(\log\lambda_0)'\le4m$ by pressure convexity from zero and the action bound, $|(\log B_k)'|\le96n^4$. Look back by $1/(96n^4)$ or to the cell start. In the former case $1-\theta$ there is at least $.9263n/(4\cdot96 n^4)$, and the return factor is at most $\exp(1)$. Thus $B_k<1310n^3$ throughout. It follows that $.5\sum\mathscr M_j<328n^4$. Adding all three costs, taking $n=N/2$ and paying (11) and the configuration corrections gives
$$
 \left|I_u^\circ-\int_a^d\sum_{e_j>q} y_j'\,dt\right|
   <4\cdot10^{-9}w^2+10^{-29}w.                              \tag{12}
$$
Here and below allow the same price for the signed cut difference described above. The $y_j'$ sum is evaluated at a coupling before selecting its indices. There is a separate boundary term if one differentiates the selected sum. On the clipped rank the coupling-set error is $52\cdot10^{-10} w^2$ by V §4, with additional configuration error $<10^{-42}w$. A bound $.39999999w$ on that cut numerator suffices for the $.4w$ mean. The normalized version instead needs the errors subtracted from $.4\xi$.

## 6. The high response is a signed flux at one transfer level

Put
$$
 W(t)=y_t(q),\qquad C(t)=\#\{j\ge1:e_j(t)\le q\},\qquad
 U(t)=\sum_{j\ge1} y_t(\max(e_j(t),q)).
$$
These symbols are for the fixed one-step level $q$, separate from the cap at $E=24$ in W. At contacts take the whole tied block in $C(t)$. Since $-W'=(\kappa+2)e^{-kq}(1-e^{-2q})/4\ge0$, one obtains the identity
$$
 \boxed{\int_a^d\sum_{e_j>q} y_j'\,dt
    =U(d)-U(a)+\int_a^d(-W')C(t)\,dt .}                       \tag{13}
$$
To prove it take the full polynomial trace minus $\sum (y_j-W)_+$. Only finitely many modes locally meet the level, by compactness and the trace bound (10). The full trace is piecewise differentiable in trace norm, by the product rule on Hilbert–Schmidt kernels. The scalar positive parts are absolutely continuous, with zero derivative on their zero sets almost everywhere. On persistent contact $D_j=0$ almost everywhere, but $y'_j=W'$ need not vanish. Thus the strict upper mask omits both the motion and the compensation there. Ties, turns and interpolation knots create no extra jump of the continuous primitive. In projector language the cap has a moving weight $W(t)$ on the entire excluded projector. The mixed blocks vanish by cyclicity only for the trace, and the $W'$ term remains. This explains the **positive** integral in (13). Counting only the increase of $U$ would have the wrong answer even for stationary ordered ratios.

One can retain all three terms of (13) to test a general path. For a one-sided bound put $\lambda=e^{-q}$. For every $t$,
$$
 C(t)\le\lambda^{-h}D_{1/2}(t),\qquad
 U(t)\le W(t)\lambda^{-h}D_{1/2}(t).
$$
For $e_j\le q$ this is immediate, and for $e_j>q$ each power in $y_t(e_j)/\exp(-h e_j)$ decreases with $e_j$. Consequently the two positive terms **together** are bounded by
$$
 \boxed{ I_u^\circ\ \le\
     W(a)e^{h q}\sup_{[a,d]}D_{1/2}
       -U(a)+4\cdot10^{-9}w^2+10^{-29}w .}                  \tag{14}
$$
The payment of the moving weight is exactly $W(a)-W(d)$. No $n^4$ multiplies the thermal factor. This uses cancellation in (3) and (13) before bounding the positive terms.

### Finite-volume regions actually paid

1. A width-proportional estimate holds without further hypotheses when
$$
                  d-a\le\frac{\max(1,a/4)}{1000 n^3}.          \tag{15}
$$
Indeed $B_h(a)<12.29$. The pressure slopes in V (20) give $|(\log B_h)'|\le48n^4\min(1,4/a)$. For $p=h$ the same proof applies directly, since the secant remainder $3\log(t/2)/(2h)$ still keeps the bracket below eight. Alternatively use $\operatorname{Tr}K^h$ bounded above in logarithm by $(h-1)\log\lambda_0+4mt$ and below by $h\log\lambda_0$, and the two bounds for $\log\lambda_0$ at $t/2,t$ in V §7. Thus $D_{1/2}\le12.29e^{.048n}$. On the strict upper list,
$$
 n\sum f_j|D_j|\le192 n^4\sum_{e_j>q}\rho_j^{k-1}
   \le192 n^4\cdot12.29\exp(.048n-(.4263n-1)/8)<10^{-30}.
$$
This time the derivative estimate itself is small per unit width. The condition concerns the stopped duration, with the original $b$ still used in $\kappa$. The compensation has the good sign. The configuration comparison of §5 fits inside $10^{-29}w$ for the original cut version. This handles arbitrarily short widths without trying to use an additive loss from (14).

2. At **every** width on the stopped path it suffices that $A(t,n/2)\le n/254$ for $a\le t\le d$. Here is a stronger necessary condition at a single coupling which proves that assertion.

### A simultaneous witness if (9) fails

By (12)–(13), failure implies
$$
 U(d)+\int_a^d(-W')C(t)\,dt>.219w .
$$
Use $WC\le U$ and $0\le-W'/W\le (n+2)(e^{1/4}-1)/4<.072n$. Therefore there is a coupling $t_*\in[a,d]$ with
$$
 U(t_*)>\frac{.219w}{1+.072nw}>\frac1{5000n^3}.              \tag{16}
$$
For the second inequality use (15), so $w>1/(1000n^3)$, and monotonicity in $w$. By strictness and continuity one can take an interior coupling. The witness is for the restored law, which is defined also on the exceptional couplings.

Set $k_*=k(t_*)$. Since $U\le W e^{hq}D_{1/2}$, this forces
$$
 D_{1/2}(t_*)>\frac{\exp((k_*-h)/8)}{5000 n^3}.
$$
At that exact coupling [the half-side theorem, lines 91–100](../LEAN/aperanton/Aperanton/ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D.lean#L91) with argument $n/2$ compares temporal length $n/2$ and spatial side $2n$ to temporal length $n/2$ and spatial side $n$. In our notation
$$
 2\log(1+D_{1/2}(t_*))-\log(1+X(t_*))
             \le27 A(t_*,n/2).
$$
The three transverse doublings leave the coupling fixed. No statement about a colder box at the hit was used. With $\sqrt{1+X}<1.081$ this yields
$$
 \boxed{ A(t_*,n/2)>
 \frac2{27}\left[\frac{k_*-h}{8}-\log(5000\cdot1.081\, n^3)\right]
 >\frac{n}{254}.}                                             \tag{17}
$$
The last strict comparison holds at $n=2^{21}$ and improves after dividing by $n$, since $\log(5000\cdot1.081\,n^3)/n$ decreases there. The middle lower bound exceeds $8274$ already there. V (25) follows with slack. At $n=s$ the right-hand box parameter is $N/4$, with spatial side $N/2$. None of these are statements that its defect does stay below the displayed thresholds.

## 7. An exponentially large simultaneous signed response if the high test fails

The thermal witness in (16) has additional content. Use $e_j^*=e_j(t_*)$, $x_j=\max(e_j^*,q)$, $\omega_j=y_{t_*}(x_j)$. Then $\sum\omega_j=U(t_*)$. Define the finite set
$$
 \mathcal J=\{j\ge1:e_j^*\ge .124,\quad n x_j<C_*\},\qquad
 \mathcal J_+=\{j\in\mathcal J:e_j(a)\ge1.85x_j\}.
$$
If (9) fails, one has
$$
 \boxed{\sum_{\mathcal J_+}\omega_j>\frac1{5100 n^3},\qquad
          \#\mathcal J_+>\exp(.11575n).}                      \tag{18}
$$
The indices are ordered transfer labels. This counts multiplicity, without asserting that the eigenvectors at different couplings are the same.

Indeed, labels below $.124$ cost at most $.15027\exp(-.001k_*+.25)$ in capped mass, by comparison with their uncapped $y_j$. Those with $nx_j\ge C_*$ cost at most (11). For $e_j(a)<1.85x_j$,
$$
 \omega_j\le\exp(-k_*x_j)
 \le\exp(-h e_j(a))\,\exp(-(.9263-.925)n/8).
$$
Their whole contribution is at most $11.29e^{-.0001625n}$. These three losses together are $<10^{-40}/n^3$ on the stated range. This proves the first assertion by (16). Each $\omega_j\le e^{-.9263n/8}$, proving the second. Even the rejected labels **within** $\mathcal J$ have relative mass below $10^{-30}$. The cutoff is uniform in $[a,b]$ and $\Gamma$ is increasing. In particular $1.85 C_*<C_{\rm uv}(t)$ on the entire path.

### A direct two-cut test for the obstruction

For $j\in\mathcal J$ let $\mathcal I_j(t)=1_{\{x_j<e_j(t)<1.85x_j\}}$ and $\overline\omega_j=\omega_j/\sum_{\mathcal J}\omega_j$. All current labels in these windows satisfy $q<e_j(t)<C_{\rm uv}(t)/n$, precisely inside the upper arm. At the common terminal coupling $t_*$, $e_j^*\le x_j$. Clipping the primitive of $D_j/e_j$ gives
$$
 \int_a^{t_*}\mathcal I_j(t)\frac{D_j(t)}{e_j(t)}\,dt
   =\operatorname{clip}_{[0,\log 1.85]}\log\frac{e_j(a)}{x_j}.
$$
Each value is nonnegative and on $\mathcal J_+$ it is $\log 1.85$. In particular with **no selection by the initial velocity** inside the following sum,
$$
 \boxed{
 \int_a^{t_*}\left\langle
 \sigma_h\sum_{j\in\mathcal J}
 \frac{\overline\omega_j\mathcal I_j}{h e_j}
       (\rho_j^{-h}\varphi_j(x)\varphi_j(y)-1)\right\rangle_h\,dt
 >.6151>4.02 w .}                                             \tag{19}
$$
Use (3), $(1-10^{-30})\log1.85>.6151$ and $4.02\cdot.153=.61506$. Crossing a window back and forth does not increase its value. This witness is a consequence of violating the physical inequality (9). It is not the response list in (9). The upper integration endpoint can be strictly earlier than the first hit or even than $d$.

One can keep the common coupling exception in (19). To see this without paying an inverse tiny eigenvalue, freeze $W_0\psi_j$ at the current $t$ and expand the unprojected temporal convolution $\exp(2t\sum x_e\cdot y_e)$ by **total Taylor degree**. Each power of the real dot-product kernel is positive semidefinite by tensor powers. The quadratic-form coefficients times $t^p/\lambda_j$ are a probability on degrees $p$. Its exponential moment at one is at most $\exp((2\exp(1)+2)tm+e_j)$ by the kernel upper bound at $\exp(1)t$, $\|W_0\|^2\le e^{2tm}$ and $\lambda_0\ge1$. The latter follows from the constant Rayleigh trial and Jensen. The derivative of the kinetic factor in $\log\lambda_j$ is the mean degree divided by $t$. The spatial contribution is in $[-2m,2m]$ and $0\le(\log\lambda_0)'\le4m$. Hence
$$
 -6m\le D_j\le e_j/t+(2\exp(1)+4)m,\qquad
 |D_j/e_j|\le1820 n^3\quad(e_j\ge1/8).
$$
Removal thus costs at most $1820n^3\,10^{-10}w^2/N^4$, inside the margin of (19). The hard record comparison for the physical high sum has already been made in (12). No small individual hard-cut estimate for $\rho_j^{-h}$ is claimed in this new diagnostic.

### Size of the actual endpoint weight

The physical weight in (4) has real conditioning costs even after the interior has been integrated. For the two physical lists together define the Haar operator
$Z_h=\sum (a^l_j+a^u_j)\rho_j^{-h}|\psi_j\rangle\langle\psi_j|$.
On the same witness,
$$
 \|Z_h(t_*)\|_{\rm HS}^2
 \ \ge\ \frac{.9263^2}{5100 n^3}
       \exp\big(.124(n-k_*-2)\big).                          \tag{20}
$$
Indeed $f_j\ge .9263 y_j$, $y_j\ge\omega_j$ and $y_j\rho_j^{-n}\ge\exp((n-k_*-2)e_j^*)$ on $\mathcal J_+$. Here $k_*+2\le n$ since the witness can be taken strictly before $b$. If $b-t_*$ stays bounded below, (20) grows exponentially in $n$. At a very late witness its exponent may be small. This is a lower bound on a dual norm of the exact diagonal test, conditional on the high failure. It is no lower bound on the norm of the derivative block paired with it. An estimate by separate Hilbert–Schmidt norms would have to overcome this factor. The signed calculation (13) does not pay it.

## 8. The smaller low bias and the distinct stopped tests

Put $F_l=Y-U$ and $I_l=\int_a^d n\sum a^l_j D_j\,dt$, $J_l=\int_a^d n L_{a^l}\,dt$. For the restored low list, the complementary exact calculation to (13) is
$$
 I_l-.4J_l=[F_l]_a^d
 +\int_a^d\sum_{e_j\le q}
       \big(.5\mathscr M_j-.4 n f_j(\rho_j^{-1}-1)\big)\,dt
 -\int_a^d(-W')C(t)\,dt .                                   \tag{21}
$$
This time the contact charge has the opposite sign. At persistent contact the contribution from $\mathscr M_j$ cancels $-(-W')$ and $D_j=0$ as required. Thus it is impossible to keep only the favorable contact term in the smaller low inequality and also omit its high cost.

Suppose the low bound holds off the common set at a first hit. Then with $\mathscr M^l$ integrated off that same set the restored high integral of (13) is at least
$$
 .03386+.016\int^\circ_{[a,d]}\mathscr M^l\,dt.               \tag{22}
$$
Indeed $Y(d)-Y(a)>.03387$, (8) pays the low contribution with the indicated negative remainder, and restoring the low derivative costs at most $33n^4|\mathcal T|$ plus the configuration error. The removed low compensation has favorable sign. This proves the high alternative of V (24) with room for (12) since $.22\cdot.153=.03366$. It also strengthens (16) in this case to $\sup U>3/n$, by $.03386/(1+.072 n w)>3/n$. Conversely (9) alone at a first hit would force the low excess off $\mathcal T$ above $.00020$ in absolute integral units, by the same accounting with the whole angular bound, (11) and $Y(d)-Y(a)>.03387$. The empty or identically inactive low list cannot produce that alternative.

For comparison the earlier V (23) uses terminal $E_j(b)\le24$ with $z_j(b)/X(b)$ and displacement windows, and a **different** cap at $e^{-24}$ transported at speed two. Its low threshold is $4.89wp_*$, or weighted bias $>.188$ as a necessary condition for that arm, and its high threshold is $.085w$ after the $.034001w$ payment. The checks are $.188\cdot26.001<4.89$, $e^{-4.89\cdot.153}.15027-.052732-.001\cdot.153\cdot.167>.01835$, and $(.034001+.085)\cdot.153<.01834$. The two speeds have different stops, terminal labels, weights and active sets. No use of V (23) to transfer a bound to (21) is justified by these constants.

### A finite-window obstruction wholly inside the low region

There is a further test at the actual stop $d$ that does not need either arm of (24) as a premise. It isolates a substantial family of changing low modes, unless the smaller spatial defect has already become very large there. Put $v=d-a>0$ in this paragraph only, $\gamma=\exp(.65v)$, $q_0=.113$ and $U_0=\sum y_d(\max(e_j(d),q_0))$.

* If $U_0>.002$, then $A(d,n/2)>n/281$ by the calculation of (17), using $(2/27)(.4263n q_0+\log(.002/1.081))>n/281$.
* Otherwise there are labels with $e_j(d)\le q_0$, carrying **more than $.0025$ in unnormalized $y_j(d)$ mass**, for which $e_j(a)>\gamma e_j(d)$. Each contributes a signed integral of $\beta_j$ exceeding $.60v$ on the interval of attenuations $e_j(d)< e_j(t)<\gamma e_j(d)$, entirely within the low list.

For the second assertion, $k(d)/(n\gamma)\ge\exp(-.65w)-4/n>.9053$, including if the final power is $n$. Thus the terminal mass of all labels with $e_j(a)\le\gamma e_j(d)$ is bounded by
$$
 \sum \exp(-.9053n e_j(a))
 \le X(a)^{.8106}D_{1/2}(a)^{.1894}<.14572 .
$$
Labels with $e_j(d)>q_0$ cost at most $.002$. The remaining mass exceeds $.15027-.14572-.002>.0025$. Now $q_0 e^{.65\cdot.153}<1/8$. Clip the gap primitive in (7) to the two gap values corresponding to $e_j(d)$ and $\gamma e_j(d)$. The increase in $\log(1-\exp(-e))$ per unit $\log e$ is $e/(\exp(e)-1)\ge(1/8)/(\exp(1/8)-1)$. The resulting signed integral exceeds $.60v$. The factor $v$ is the stopped width, whereas (9), (12), (16) and (19) use $w$. This diagnostic concerns the restored law with no time discarded. If exceptions are needed for such a test, use the common smaller allowance based on $v$, or the empty set. No rescaling of a given exceptional set follows from stopping earlier.

These windows are consequences on the **same ordered modes** of the physical path. They give possible independent targets for a signed estimate of (2). They do not control the original integrals by a substitution of weights. For example, to preclude the high alternative it suffices to bound the signed quantity (19) by $.6151$ whenever the restored mass test (16) holds, using its terminal weights and clipped windows. Alternatively bound $A(t,n/2)\le n/254$ on $[a,d]$. To preclude a first smaller hit directly, it suffices to establish $A(d,n/2)\le n/281$ and to bound by $.0025$ the $y_j(d)$ mass exceeding the indicated low-window speed $.60$. Neither of these spatial claims is an output of the conditioning argument.

## 9. Source scope and verification

The rectangular mask history is unchanged. With $1\le s_0\le N/16$ retain separately the two parities of positive-link-base collars $(s_0+2j,s_0+2j+2]$, updating their complements. Write $C_0=P_{s_0}Q_{s_0}P_{s_0}$, $d_*=\lfloor(N/4-s_0-2)/4\rfloor$, $k_*^{\rm rad}=\lfloor d_*^2/(8\log N)\rfloor$. The earlier insertion of V §9 is
$$
 -12\Pi\,1_{(0,8\log N/k_*^{\rm rad})}(1-C_0)
 C_0^{k_*^{\rm rad}} S_{s_0}^{<},
 \qquad 1\le j<\lceil(8/5)\log N\rceil
$$
in predictor labels, with final projection last. Its vacuum-column split at $\mu>N^8\Omega^2$ and the $\lceil12\log N\rceil$ time filter cost $<.00000278$ in the prior integrated angular comparison. No radial history or operator replaces a two-cut derivative in this calculation. The equal-side [#2918 cycle and signed histories, lines 762–778 and 821–825](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L762) and [the parallel projected-current work](../III_WilsonCube_ProjectedCurrentAndTheTwoStoppedHeads_20261227_23797073A7F5.md) concern different records. The [#2927 conditional estimate, lines 412–434](../LEAN/aperanton/Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L412) applies to a free ball with bounded oscillation of a positive tilt. It does not give a signed diagonal estimate in (4). The earlier angular units $.019996$ and $.020000$ remain separate. All calculations here use the full temporal convolution. W §7 and V §9 give separate marked-label prices at $\lceil6\log n\rceil$ if used, including $48000n^{-5}$ per coupling for the prior aggregate comparison. Such a truncation has not been made in (19).

At the next stage the same dyadic base must work on every rung. The starting centered comparison and mirror implications are [#2882, lines 1513–1546](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1513), [#2851, lines 130–173](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L130) and [#2850, lines 872–905](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L872). Excluding a first smaller hit would give the uniform smaller input. Then the large size starts at most $.035$, and a first large hit would force the complete strip. Its exclusion by a rank estimate would supply the two premises at the next step. These exclusions remain open. Only if they hold on one base for every $i$ does this argument give the $4M$ schedule of [#1501, lines 125–141](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125), since $(32/5)(.035)^2<1/80$.

With spacing $\ell_{\rm phys}/N$, the conditional spectral implication in V §9 also requires the temporal vacuum limit at fixed spacing, spatial side and separation, compatible infinite spatial volume limits at fixed cutoff, then convergence at fixed physical times as the spacing vanishes. A distinct simultaneous limit requires quantitative controls. Gram and transfer convergence, dense gauge-invariant state generation, vacuum normalization and identification, survival of nonzero centered fields, semigroup continuity, OS reconstruction, covariance and locality remain separate inputs. See [#781, lines 122–170](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean#L122) and [#2908, lines 1375–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1375). No continuum result is obtained here.

The source check included e89a8f13e0. These are paper proofs. The [independent interval program](../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/swi6f42/WilsonTwoCutFluxMargins_0BD57D_6F42.cjs) checks 55 scalar comparisons and rejects 12 invalid tightenings. This calculation uses a fresh implementation with interval endpoints in units of $2^{-224}$, exponential series through degree 80 after division by 64 and six squarings, and logarithms by interval bisection against those exponentials. For the reduced argument of modulus at most one the tail is at most $3/81!<2^{-224}$. It does not simulate the Wilson measure. No new root, build, probe, or kernel theorem is claimed. The existing Lean work was left running.
