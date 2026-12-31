# Ordered entropy and the cost of collective Wilson attenuation

**27 December 2026 · 6F42 · finite-volume paper**

This continues [C, Two physical cuts and the flux across a Wilson transfer level](WILSON_TWO_CUT_FLUX_AND_THE_HIGH_ATTENUATION_FRONT_20261227_0BD57D_6F42.md) at 8518b2fa44. I use [V, Vacuum transport](WILSON_VACUUM_TRANSPORT_AND_THE_COST_OF_A_SIGNED_STEP_20261227_64283A_6F42.md) and [W, Innovation bias and transport of the cap](WILSON_INNOVATION_BIAS_AND_TRANSPORT_OF_THE_SPECTRAL_CAP_20261227_E279DD_6F42.md). All estimates are for actual SU(2) Wilson kernels and spectra. No claim here asserts the existence of a failing path.

**Main results.** A violation of the high $.22w$ ceiling forces an entropy payment in the true response weights and a much larger payment at an explicit fixed integer power. At that power the ordered forward relative entropy exceeds $.09448n$ at one coupling. At another power the overlap of the two normalized two-cut amplitudes must fall below $\exp(-.01725n)$ even after optimal endpoint basis alignment. I bound the ordered entropy by a Wilson pressure difference and prove on the law itself why the direct pressure bound misses the scale. I also give upper bounds at the quarter size. The estimates leave a full-width gap. Sections 7–8 state what would close this arm.

## 1. The path and the actual high test

All Haar measures are probability measures. The plaquette mark is $\chi=2\operatorname{Re}$ on unit quaternions with weight $e^{t\chi}$ once per unoriented face. Take one fixed dyadic $M\ge2^{22}$, rung $i\ge0$, $N=2^i M$, $n=N/2\ge2^{21}$, $h=n/2$. The schedule of [#492, lines 604–620](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604) on the defining carrier has
$$
 c_0=11/(6\pi^2),\qquad t_{-1}=.32957,\qquad
 t_i=c_0(2+i\log 2+(51/121)\log(2+i\log2)).
$$
Put $a=t_{i-1}$, $a<b\le t_i$, $w=b-a<.153$, $a\ge.32957$, $t\le.2\log n$ on this step. These last bounds follow from the first two increments and the derivative after $i=6$ as in C §1.

On spatial side $2n$, let $v=(2n)^3$, $m=3v=24n^3$. Let $K_t=W_t k_t W_t$ be the time-link integrated positive Wilson transfer with $W_t=\exp(t S_{\rm sp}/2)$. Keep the gauge projection in the transfer traces. Write
$$
 T_t=K_t/\lambda_0(t),\quad \rho_j=\lambda_j/\lambda_0,\quad
 e_j=-\log\rho_j,\quad D_j=-e'_j,\qquad
 Z_L=\operatorname{Tr}K_t^L,\quad H_L=\log Z_L,\quad
 B_L=\operatorname{Tr}T_t^L,\quad g_L=\log B_L .
$$
Use all positive levels, ordered with multiplicity, including the vacuum $j=0$, $e_0=0$. A subscript $+$ on a sum excludes it. The normalized positive vacuum is $\Omega_t$. For real $L\ge1$ the spectral moments are finite. Only integer powers are used as physical periods. Here $m$ counts spatial links. The quarter box below has different spatial volume.

The short and full laws have normalizers $Z_n,Z_{2n}$. Put $A(t,n)=2H_n-H_{2n}=2g_n-g_{2n}$. With $J=K_t^h$ the joint densities on the two physical cuts are
$$
 p_H=J^2/Z_n,\qquad p_F=J K_t^{3h}/Z_{2n}.                    \tag{1}
$$
Products here are pointwise. The starts are $K_t^n(x,x)/Z_n$ and $K_t^{2n}(x,x)/Z_{2n}$. Divide the respective joint by its own start for the transition. The common slab conditional kernel divides by $J(x,y)$. Use $p_F/p_H$ once on that record and its conditional expectation on a smaller one. The vacuum pair instead has density $\Omega_t(x)T_t^h(x,y)\Omega_t(y)$. Its exact transported score conditional on both physical endpoints is C (2), with the relative endpoint gauge averaged under its normalized bridge. Writing that score as $\sigma_h$ and $\psi_j=\Omega_t\varphi_j$, C (3) gives
$$
 \frac nh\left\langle\sigma_h
     \sum_+ f_j(\rho_j^{-h}\varphi_j(x)\varphi_j(y)-1)
              \right\rangle_{\rm vac}
 = n\sum_+ f_jD_j .                                            \tag{2}
$$
One can insert any of the stated spectral masks in both sums. At coincident values use the common ordered slope almost everywhere. The endpoint transport adds a commutator with $T_t^h$, with zero diagonal, by C (4). No matching of physical eigenvectors across couplings will be used.

Take the smaller path of C (9), with $A(a,n)<.10$, $A(a,n/2)\le.28$, and $b$ the first $.28$ hit at size $n$. The latter initial condition uses the prior uniform smaller success on the same base. On this path $X=B_n-1<.167$, $X(a)<.052732$, $B_h(a)<12.29$. The last bound uses W (12), including its paper refinement of the transverse moment estimate. Put
$$
 \begin{aligned}
 \kappa&=(n+2)e^{-(b-t)/2}-2,\quad k=2\lfloor\kappa/2\rfloor,\quad
 \theta=(\kappa-k)/2,\\
 y_t(e)&=(1-\theta)e^{-ke}+\theta e^{-(k+2)e},\qquad y_j=y_t(e_j),\\
 f_j&=(1-\theta)(k/n)\rho_j^k+\theta((k+2)/n)\rho_j^{k+2},\\
 \mathscr M_j&=(\kappa+2)\rho_j^k(1-\rho_j^2)/2,\qquad
 Y=\sum_+y_j.
 \end{aligned}
$$
Stop at the first $d$ with $Y(d)=.15027$ from $Y(a)<.1164$. This exists since $Y(b)=X(b)>.15027$. Earlier upper comparisons require only the initial estimates and the stopped height bound. Off knots $k/n>.9263$, $k+2\le n$, $\theta'=(\kappa+2)/4$ and $y_j'=nf_jD_j-.5\mathscr M_j$. At $b$ take the last polynomial with $k=n-2,\theta=1$ when discussing a pair of powers. At any knot one can take the left representation for the moment values.

Put $q=1/8$, $\Gamma(t)=\min(4t,2+\tfrac43\log(6(16t)^{3/2}))$, $C_{\rm uv}=2m\Gamma(t)$. The low weight is $f_j1_{\{e_j\le q\}}$. The physical high integral is
$$
 I_u^\circ=\int^\circ_{[a,d]}
        \sum_{q<e_j<C_{\rm uv}/n}(nf_jD_j-.5\mathscr M_j)\,dt .
$$
The test is $I_u^\circ\le.22w$. Neither the original $b$ in the interpolation nor the width in the budget is shortened on stopping.

### The signed input used below

Let $W(t)=y_t(q)$, $C(t)=\#\{j\ge1:e_j\le q\}$, $U(t)=\sum_+ y_t(\max(e_j,q))$, and $d\nu=\delta_d+(-W'/W)dt$ on $[a,d]$. From C (12)–(13),
$$
 \begin{aligned}
 I_u^\circ&=U(d)-U(a)+\int_a^d(-W')C(t)\,dt+\mathcal E,\\
 |\mathcal E|&<4\cdot10^{-9}w^2+10^{-29}w,\qquad
 I_u^\circ\le\int U\,d\nu-U(a)+|\mathcal E|.                 \tag{3}
 \end{aligned}
$$
Indeed subtract $\sum_+(y_j-W)_+$ from $Y$. Only finitely many labels meet this kink locally. On an equality set $y'_j=W'$ almost everywhere. The strict upper mask omits the entire contact and $C(t)$ includes it. The signs of the $U(a)$ subtraction and the contact integral differ. In particular $WC\le U$ is used only after this signed calculation. The atom in $\nu$ is an endpoint evaluation on the restored law, even if that endpoint was in the removed set.

We use one set $|\mathcal T|\le10^{-10}w^2/N^4$ and the common hard event of [C §5](WILSON_TWO_CUT_FLUX_AND_THE_HIGH_ATTENUATION_FRONT_20261227_0BD57D_6F42.md#L186). With the spherical current $B$ of W (3), it is $|B|\le18(\sqrt{96n^3 R_t L_*}+2R_t L_*/3)$, $R_t=84e^{16t}$, $L_*=44\log n$. The unnormalized indicator is retained. In the vacuum triple the centered current subtracts $-\mathbb E[B1_{\mathcal G^c}\mid z,y]/\Pr(\mathcal G\mid z,y)$, and the slice mean changes by $-\mathbb E[(V-\pi V)1_{\mathcal G^c}]/\Pr(\mathcal G)$. For the full angular numerator with centered outer $G_*$ the signed complement is $\mathbb E[1_{\mathcal G^c}G_*(\bar Y-\mathbb E[\bar Y\mid\mathcal G])]$. Restore the whole angular sum minus the low spherical sum before removing the far tail. The two-sided derivative and compensation costs on $\mathcal T$ are bounded together by $(222+33+328)n^4|\mathcal T|$ in C. The far tail costs $<10^{-30}w$. These are included in (3). No term below uses a separate good set for a different mode or period.

By C (15), failure requires $w>1/(1000n^3)$. By (3), $-W'/W<.072n$ and continuity, failure forces a single $t_*\in(a,d)$ with
$$
 U(t_*)>\frac{.219w}{1+.072nw}>\frac{1}{5000n^3}.             \tag{4}
$$
All auxiliary power and rank tests below use that same coupling. The earlier collective conclusion of C (18) retains over $\exp(.11575n)$ excited labels with multiplicity. We will need just (4).

## 2. The endpoint identity with the actual ordered spectrum

Write $P_{t,L}(j)=\exp(-Le_j(t))/B_L(t)$. For the same spatial volume, $L\ge h$ fixed, and $u\in[a,d]$, the proposed diagnostic takes the following form with the **top-normalized** $B_L$
$$
 \boxed{D(P_{u,L}\Vert P_{a,L})
  =g_L(a)-g_L(u)+L\mathbb E_{P_{u,L}}[e_j(a)-e_j(u)].}         \tag{5}
$$
With raw $Z_L$ replace $-e_j$ by $\log\lambda_j$ throughout. Using raw $Z_L$ with $-e_j$ alone would miss $L(\log\lambda_0(u)-\log\lambda_0(a))$. Reversing the divergence changes the averaging law. In particular
$$
 D(P_u\Vert P_a)+D(P_a\Vert P_u)
   =L\sum_j(P_u(j)-P_a(j))(e_j(a)-e_j(u)).
$$
This is an identity on ordered values. Negative changes are included. No comparison of projectors at different endpoints is implicit.

For convergence, C §7 bounds $-6m\le D_j(t)\le e_j(t)/t+(2\exp(1)+4)m$ by the nonnegative Taylor-degree weights of the temporal convolution. Integration gives
$$
 e_j(a)\le(u/a)e_j(u)+(2\exp(1)+4)m(u^2-a^2)/(2a),\qquad
 e_j(u)\le e_j(a)+6m(u-a).                                   \tag{6}
$$
Both entropy and cross-entropy are finite since $e\,\exp(-Le)\le\exp(-(L-1)e)$ and the transfer is trace class. The same bounds allow integration of the slopes against fixed endpoint probabilities. Crossings and split ties change neither (5) nor the ordered label sums. At a fixed coupling the log-sum rule used below follows from the nonnegativity of relative entropy, or directly from Jensen under the averaging distribution.

## 3. What the physical weights must actually carry

Take $R=\lceil\exp(.11574 n)\rceil$, $\mathcal J=\{j\ge R\}$. Use **both** current response coefficients
$$
 c_k=(1-\theta)k/n,\quad c_{k+2}=\theta(k+2)/n,\quad
 P^f_{u|t}(j)=\frac{\sum_{p=k,k+2} c_p\exp(-p e_j(u))}
                    {\sum_p c_p B_p(u)} .
$$
Here $k,\theta$ are held at $t$ even for $u=a$. The vacuum numerator is $\kappa/n$. Thus $P^f_{t|t}$ is the normalized actual derivative list including the vacuum. Its excited entries can be restricted to either physical mask. Write $\mathfrak m(t)=P^f_{t|t}(\mathcal J)$ and $\gamma_p(t)=c_p B_p(t)/\sum c_p B_p(t)$. For nonnegative $e$,
$$
 (k/\kappa)y_t(e)\ \le\
 \frac{\sum c_p \exp(-pe)}{\kappa/n}\ \le\ y_t(e)
$$
by the opposite order of $p$ and $\exp(-pe)$. Therefore
$$
 U(t)\le e^{-.0000475 n}+1.151\,\mathfrak m(t).               \tag{7}
$$
The first term is $(R-1)\exp(-kq)$ bounded above. The other uses $(1+.15027)\kappa/k<1.151$. This is the mass including the low side of the contact. For a finer test one may use the tail mass at $d$ plus just the mass with $e_j\le q$ in the continuous part, since it bounds $WC$ there. An upper-mask probability alone would omit the contact. The first 16384 modes cost at most $16384\exp(-.9263n/8)$ in $U$.

The start is very different at these same ranks. Since $\rho_R(a)^h\le11.29/R$, for $p=k,k+2$,
$$
 P_{a,p}(\mathcal J)
 \le11.29(11.29/R)^{p/h-1}\le\exp(-.09867n).                 \tag{8}
$$
The same bound holds for any convex combination of these two starting probabilities. Let
$$
 \mathscr D_f(t)=D(P^f_{t|t}\Vert P^f_{a|t}),\qquad
 \mathscr D_{\rm pow}(t)=\sum_p\gamma_p(t)D(P_{t,p}\Vert P_{a,p}).
$$
For **each** of these choices $\mathscr D(t)$,
$$
 \mathscr D(t)\ge .0986n\,\mathfrak m(t)-\exp(-.00007n).       \tag{9}
$$
Apply $D(P\Vert Q)\ge\mathbb E_P V-\log\mathbb E_Q e^V$ with $V=.0986 n\,1_{\mathcal J}$, either on the mixture or separately before averaging. This is a lower bound for the full signed identity (5), not a deletion of negative summands. The two $\mathscr D$'s have different normalizers. We have not assumed they agree.

The contact measure has total mass
$$
 \nu([a,d])=1+\log(W(a)/W(d))
 \le1.25+.0625001\,nw .                                     \tag{10}
$$
Indeed $W(d)\ge e^{-nq}$, $W(a)\le e^{-k(a)q}$, and $n-k(a)\le(n+2)w/2+2$. From (3), (7)–(10), failure of the high bound requires
$$
 \boxed{\int\mathfrak m\,d\nu>.191w,\qquad
        \int\mathscr D\,d\nu>.01883\, n w .}                 \tag{11}
$$
For the margins, $.191\cdot1.151=.219841$, $.0986\cdot.191=.0188326$. At $w>1/(1000n^3)$ the integrated errors from (7) and (9) are each $<10^{-12}w$ by (10), including its endpoint atom. At smaller widths the high bound is already paid by C (15). If $w\ge.01$, (10)–(11) force $\sup_{[a,d]}\mathscr D>.300$. This concerns the original moving powers and the actual response mass. It does not force the same divergence at the fixed physical period $n$.

### The ordinary short and full periods

For $L\ge k+2$, $P_{t,L}(\mathcal J)\le .15027\,R^{-(L-k-2)/(k+2)}$ since $\sum_+\rho^{k+2}\le.15027$. More directly, on the high-failure packet of C (18) with $e_j(t_*)\ge.124$, the unnormalized mass at $L=n,2n$ is at most
$$
 .15027\,\exp\big(-.124(L-k_*-2)\big),\qquad k_*=k(t_*).
$$
Even the absolute contribution of this packet to (5) with $u=t_*$ is exponentially small at $2n$, and at $n$ when $b-t_*$ stays bounded below. To verify this, for $L-k_*-2\ge1$ use (6), $|g_L(a)-g_L(t_*)|<3$ and $e\exp(-e)\le1$ to bound that absolute sum by
$$
 .15027[3+L(3+2m)]\,\exp(-.124(L-k_*-3)).
$$
Here $(2\exp(1)+4)(u^2-a^2)/(2a)<2$ and $u/a<1.47$. For a witness very close to $b$ there need be no such saving at $n$. Thus multiplicity by itself has not produced an order-$n$ physical-period entropy bound. A conclusion at $t_*$ is not automatically a conclusion at $b$. The signed compensation in (5) is especially important at powers shorter than $n$.

## 4. Two fixed integer powers at one coupling

Write $u=t_*$, $K=k_*+2$ in this section, $c=\log(5000 n^3)$, $v_0=.141$. Here $K$ denotes an integer, not the transfer. We have $K/n\in[.9263,1]$, $g_K(u)<v_0$ and for $h<L\le k_*$,
$$
 g_L(u)>(k_*-L)q-c,\qquad
 S(P_{u,L})\ge\frac{K g_L(u)-L g_K(u)}{K-L}.                 \tag{12}
$$
For the first inequality use $y_u(\max(e_j,q))\le e^{-(k_*-L)q}e^{-Le_j}$ in (4). The second follows from convexity of $g_L$ in the length, or the nonnegativity of $D(P_{u,L}\Vert P_{u,K})$. In particular
$$
 S(P_{u,L})>Kq-\frac{K(c+2q)+L v_0}{K-L}.
$$
This is increasing in $K$. Also $S(P_{a,L})\le Lg_h(a)/(L-h)$ by comparison with $P_{a,h}$.

Rearranging (5) while retaining the signed expectation gives
$$
 D(P_{u,L}\Vert P_{a,L})=
 \frac Lh D(P_{u,L}\Vert P_{a,h})
 +\left(\frac Lh-1\right)S(P_{u,L})+g_L(a)-\frac Lh g_h(a).   \tag{13}
$$
It is a rearrangement of (5). Only after this rearrangement do we use nonnegativity of the first term. In the opposite direction
$D(P_{a,L}\Vert P_{u,L})\ge g_L(u)-S(P_{a,L})$
since each terminal probability is at most $1/B_L(u)$.

At the single witness coupling all the following lower bounds hold simultaneously. The table entries are divided by $n$. Choose $L=2\lfloor\lambda n/2\rfloor$.

| $\lambda$ | $g_L(u)/n$ | $S(P_{u,L})/n$ | $D(P_{u,L}\Vert P_{a,L})/n$ | $D(P_{a,L}\Vert P_{u,L})/n$ |
|---|---:|---:|---:|---:|
| $.917$ | $.001137$ | $.11329$ | $.09448$ | $.001134$ |
| $.650$ | $.034512$ | $.11570$ | $.03470$ | $.03450$ |

For example take $n_0=2^{21}$, $\lambda_-=\lambda-2/n_0$, $c_0^*=\log(5000 n_0^3)$ and
$$
 g_*=(.9263-\lambda)/8-c_0^*/n_0,\qquad
 S_*=.9263/8-\frac{.9263(c_0^*+.25)+.141\lambda}{(.9263-\lambda)n_0}.
$$
Use $g_*,S_*,(2\lambda_--1)S_*-2\lambda\cdot2.509/n_0$ and $g_*-\lambda_-\,2.509/((\lambda_--.5)n_0)$ respectively. The terms $c/n,1/n$ decrease. In particular at the first power the signed change $L\mathbb E_{P_{u,L}}[e_j(a)-e_j(u)]$ itself exceeds $.09561n$ by (5) and $g_L(a)\le2.509$. Thus the entropy argument uses the pressure subtraction and still forces an extensive change in units of $n$.

### Two cuts at the second power

Let $L=2\lfloor .65 n/2\rfloor$, $\lambda=L/n$, and let $\mathcal F_L=\sum_j\sqrt{P_{a,L}(j)P_{u,L}(j)}$. Hölder with the starting half-power gives, for $r_*=L/[2(1-\lambda)]$,
$$
 \log\mathcal F_L\le
 \lambda g_h(a)+(1-\lambda)g_{r_*}(u)
         -\tfrac12(g_L(a)+g_L(u)).
$$
If $r_*\ge K$, use $g_{r_*}\le g_K$. Otherwise interpolate $g_{r_*}$ between $g_L$ and $g_K$ by convexity. The coefficient of $-g_L$ in the latter case is $(\lambda-.5)K/(K-L)>0$, at most $1/2$. On substituting (12), the leading negative term in the two cases has magnitude $(K-L)/16$ or $(\lambda-.5)K/8$ respectively. The remaining price is at most $(c+.25)/2+2.509+.141$. Both give
$$
 \boxed{\mathcal F_L<\exp(-.01725 n).}                        \tag{14}
$$
The ordered match is the largest possible overlap of the normalized positive amplitudes $K_a^{L/2}/\sqrt{Z_L(a)}$ and $K_u^{L/2}/\sqrt{Z_L(u)}$ after unitary alignment. Indeed, in two eigenbases their trace pairing is a sum with coefficients the squared basis overlaps. The contraction of the first $i$ and $j$ coordinate projections has trace at most $\min(i,j)$, so integrating the nested level sets of both decreasing sequences gives the sorted upper bound. The same bound holds for separate unitary changes on the two ends by Cauchy–Schwarz on the two overlap matrices. The common null sector can be omitted. Matching the ordered bases attains the bound.

In particular
$$
 \frac{Z_L((a+u)/2)}{\sqrt{Z_L(a)Z_L(u)}}
 \le\frac{\operatorname{Tr}(K_a^{L/2} K_u^{L/2})}
           {\sqrt{Z_L(a)Z_L(u)}}\le\mathcal F_L .              \tag{15}
$$
The first inequality is Cauchy–Schwarz on each bridge with both endpoints fixed, then integration. The middle term is exactly the affinity of the two physical opposite-cut distributions at period $L$ and couplings $a,u$. The left side uses the entire periodic law. These inequalities distinguish three experiments whose costs need not agree. No eigenfunction identification is required for (14). No inference about the unshifted periods $n,2n$ uses (14) as their own affinity.

## 5. An ordered relative entropy upper bound from the true Wilson kernel

The upper estimate needs care. The two Gibbs density operators need not commute. Also the ordered log eigenvalues need not be individually convex. We use partial sums and a logarithmic coordinate for the temporal coupling.

Let $K(s,\tau)$ have spatial coupling $s$ and temporal coupling $\tau>0$. Write $l_j=\log\lambda_j$, with raw eigenvalues. For each finite $r$ the function
$$
        \sum_{j=0}^{r-1}l_j(s,\exp y)
$$
is convex in $(s,y)$. Here is a proof. On invariant slice functions factor $K=A^* A$. For a spatial configuration $x$ treated as a real vector of length $\sqrt m$ in $\mathbb R^{4m}$ put
$$
 (A(s,y)f)_p=\sqrt{2^p/p!}\ e^{py/2}
       \int x^{\otimes p}e^{s S_{\rm sp}(x)/2} f(x)\,dx ,
       \qquad p=0,1,\ldots
$$
in the Hilbert direct sum of tensor powers. This follows by expanding the temporal convolution in the common frame. The spatial gauge projection acts as the identity on the domain and commutes with the convolution and both spatial weights. In particular the nonzero spectrum is correct. The Hilbert–Schmidt series converges locally uniformly also at complex parameters by the exponential series. Interpolate both parameters affinely on the complex unit strip. On either vertical boundary the imaginary parts act by unitary multiplication on the domain and unitary degree phases on the range. The same holds for the $r$th exterior power. The three-lines inequality applied to scalar matrix elements gives log convexity of its operator norm, whose square is the product of the first $r$ eigenvalues. Boundedness on the strip follows from the same series. Equivalently the scalar inequality follows by dividing by the geometric interpolation of the two boundary bounds, multiplying by $\exp(\epsilon(z^2-1))$, applying the maximum principle on expanding rectangles and then sending $\epsilon$ to zero.

Use the path $x(v)=(a+v(u-a),\log a+v\log(u/a))$, $0\le v\le1$, in these coordinates. Put $\mathcal H(v)=\log\operatorname{Tr}K(x(v))^L$ with the second coordinate exponentiated, and let $\dot l_j(1)$ be the incoming ordered slope. Define
$$
 b_r=\sum_{j<r}\big(l_j(0)-l_j(1)+\dot l_j(1)\big)\ge0.
$$
The convex sums give this sign even at ties. At a tie the weights $P_{u,L}$ are equal across the whole block. Abel summation and (5) give the exact payment
$$
 \boxed{
 D(P_{u,L}\Vert P_{a,L})=
 \mathcal H(0)-\mathcal H(1)+\dot{\mathcal H}(1)
 -L\sum_{r\ge1}(P_{u,L}(r-1)-P_{u,L}(r))\,b_r .}              \tag{16}
$$
For justification, the incoming log slopes are bounded by a constant at fixed volume and endpoints times $1+e_j(u)$ by the spatial mark bound and the Taylor-degree argument of (6) for the temporal derivative. Endpoint log values are controlled likewise by (6). Thus the weighted series is absolutely summable, and the Abel remainder vanishes by summability and decreasing weights, or by the identity $P(j)=\sum_{r>j}(P(r-1)-P(r))$ and absolute convergence. Trace differentiation for the integer powers follows from the product rule and cyclicity. No derivative of a matched eigenbasis is used.

In terms of the ordinary equal-coupling pressure, $\delta=u-a$, the first three terms in (16) together are
$$
 \mathcal B_L=H_L(a)-H_L(u)+\delta H_L'(u)
       +\big[u\log(u/a)-\delta\big]\,\partial_\tau H_L(u,u).  \tag{17}
$$
The partial temporal derivative is the periodic mean of the temporal character sum in $[0,2mL]$. Nonnegativity follows either by Taylor positivity on each diagonal or by monotonicity of the positive temporal convolution in form order. The correction lies between zero and $mL\delta^2/a$. In reverse order use $H_L(u)-H_L(a)-\delta H_L'(a)$ plus $(\delta-a\log(u/a))\,\partial_\tau H_L(a,a)$. The leading classical pressure terms are the relative entropies of the two entire periodic configuration measures in the indicated orientations. They are not the ordered relative entropies.

## 6. Actual pressure costs, in both directions

The following bounds apply also to the smaller spatial slice. In this section $V$ denotes the number of spatial vertices and $m=3V$ the number of spatial links on the chosen slice. Use even spatial sides at least four and even $L\ge2^{20}$. Let $b_0(t)=\int e^{t\chi}$, $\mu=(\log b_0)'$.

### Bounds for the pressure slope

On the schedule, for $t\in[a,b]$,
$$
 (1-1/L)\log b_0(a)/a\le H_L'(t)/(mL)\le2\mu(6b).             \tag{18}
$$
For the lower bound keep a chain of $L-1$ open temporal layers. In temporal gauge the integral on that chain is $b_0(t)^{m(L-1)}$. Every spatial slice is then product Haar, and the last temporal link layer is independently Haar. All omitted spatial and closing temporal faces have mean trace zero in this trial measure. Jensen and pressure convexity from zero prove the assertion. For the upper bound hold all links except one of a face. Its six oriented inverse returns have sum of length $r\le6$. The conditional mean trace of that face is $\mu(tr)$ times a scalar product of unit quaternions at most one, with zero mean at $r=0$. This is the true normalized one-bond conditional, divided by $b_0(tr)$.

For the SU(2) Haar integral, integration by parts with density $(2/\pi)\sqrt{1-z^2}$ for the real coordinate gives
$$
 \mu'=4-3\mu/t-\mu^2,\qquad
 \mu(t)\le\sqrt{4+9/(4t^2)}-3/(2t).
$$
Use $\mu'\ge0$ for the upper bound. A second pressure lower bound for $t\ge2$ is $4-16/t$ in the units of (18), by V (20). Specifically the unprojected trial on the chord ball of radius $(16t)^{-1/2}$ gives $\log\lambda_0(t)/m\ge 4t-1.5\log t-2-\log384$, and the convolution bound gives $\log\lambda_0(t/2)/m\le2t-1.5\log(t/2)$. Use $L\log\lambda_0\le H_L\le(L-1)\log\lambda_0+4mt$ in the secant from $t/2$ to $t$. The bracket $2+\log384-1.5\log2+(1.5/L)\log(t/2)$ is below eight on the schedule.

It follows that the normalized slopes, also for two distinct permitted periods on the **same** spatial volume, lie in a common interval of length at most
$$
                         R_a=\min(3.21,16/a).                 \tag{19}
$$
To verify the decimal use the lower polynomial $P(x)=1+x^2/2+x^4/12+x^6/144+x^8/2880\le b_0(x)$ and monotonicity of $\log b_0(x)/x$. On $l\le a\le r$ the length is bounded by
$2(\sqrt{4+1/[16(r+.153)^2]}-1/[4(r+.153)])-(1-2^{-20})\log P(l)/l$.
For consecutive endpoints $.32957,.47,.62,.8,1,1.23,1.54,2,3.4,\infty$ the rounded-up bounds are $3.114,3.175,3.209,3.210,3.191,3.164,3.116,3.071,2.956$, respectively. Use four for the upper term in the final interval.

### An unavoidable bulk payment in the direct bound

The crude volume power in (17) is not solely an artifact of upper estimates. On the very same Wilson torus,
$$
              H_L''(t) \ge .028\,VL/(1+6t)^2 .               \tag{20}
$$
To prove this, first $\mu(t)\ge t/(1+t)$ from the scalar equation above. Near zero $\mu=t+O(t^3)$, and at a positive contact with $t/(1+t)$ its derivative exceeds the derivative of that function. Also $\mu'(t)\ge(1+t)^{-2}$. Indeed $v=\mu'$ satisfies $v'=-(3/t+2\mu)v+3\mu/t^2$. At contact with $(1+t)^{-2}$, the difference of the slopes, multiplied by $t(1+t)^3$, is at least $5t+t^2$ by the first lower bound. Near zero $\mu'=1+O(t^2)$. Both comparisons follow.

Color links by direction and total base parity, eight classes. A plaquette contains at most one link of each class. Given all other links, the class variables are independent, and the conditional variance of the total action is the sum of $r_e^2\mu'(t r_e)$ over its links. Average the total variance lower bounds over the eight classes. In the original law $\sum_e 2U_e\cdot S_e=4S$ where $S$ is the full character sum and $S_e$ is the sum of the six inverse returns. Thus the mean $r_e$ over all $4VL$ links and configurations is at least $H_L'/(2VL)\ge1.5(1-1/L)\log b_0(a)/a>.239$. Use (18) and $\log(1+.32957^2/2)/.32957>.1604$. Jensen gives (20) since $.239^2/2>.028$.

For example, on the $2n$ slice the genuine upper expression in (17) and its reverse satisfy
$$
 \frac{.112 n^3 L\delta^2}{(1+6u)^2}
 \le\mathcal B_L\le24 n^3 L\big[\delta R_a+\delta^2/a\big].   \tag{21}
$$
The lower bound follows by integrating (20) with the triangular weight. At $L=2\lfloor .917 n/2\rfloor$ and $\delta\ge.01$ even the **lower** bound is more than $10^{10}$ times $.09448n$ already at $n=2^{21}$, using $u\le .2\log n$ and monotonicity thereafter. At $n=2^{21}$ the conservative lower ratio from $.112\,(.917-2/n)n^3(.01)^2/[.09448(1+1.2\log n)^2]$ exceeds $2.93\cdot10^{12}$. The ordinary pressure term by itself cannot preclude (13) on such a width. Formula (16) shows the missing cancellation in the pressure method. It is the weighted curvature of the ordered leading products, with the correct sign. There is no lower bound of this bulk size claimed here for the ordered divergence.

### A longer short-interval estimate for the high test

If failure occurs, (14)–(15) imply
$$
 \tfrac12[H_L(a)+H_L(u)]-H_L((a+u)/2)>.01725 n
$$
at $L=2\lfloor.65n/2\rfloor$. But the left side is at most $\delta (H_L'(u)-H_L'(a))/4\le\delta\cdot24n^3 L R_a/4$. Consequently on the original stopped test
$$
             d-a\le\frac{.00442}{R_a n^3}
              \quad\Longrightarrow\quad I_u^\circ\le.22w .  \tag{22}
$$
Indeed $.069/(24\cdot.65)>.00442$. This improves the constant in C (15) when $R_a=3.21$, and also gives the large-$a$ factor $.00442 a/16$ in place of $.001a/4$. The right endpoint in $\kappa$ remains the original $b$. This still covers only a vanishing fraction of a full step.

## 7. The quarter box at the same coupling

Here the spatial side is $n$, so $V=n^3$, $m=3n^3$, and the short and long periods are $h=n/2$ and $2h=n$. Denote these pressures and normalized moments by a superscript $Q$. The needed inequality is $A_Q(t)=A(t,n/2)=2H_h^Q-H_{2h}^Q\le n/254$ throughout $[a,d]$. It is neither the defect at parameter $n$ nor the half-power entropy on spatial side $2n$.

### Upper estimates valid for every width

From (19), $A_Q'=2h[(H_h^Q)'/h-(H_{2h}^Q)'/(2h)]\le3n^4 R_a$, retaining the signed difference. Thus
$$
 A_Q(t)\le.28+3n^4 R_a(t-a),\qquad
 t-a\le .001312/(R_a n^3)\ \Longrightarrow\ A_Q(t)< n/254. \tag{23}
$$
This uses $n\ge2^{21}$. For the full width one can also integrate the gauge projection. Write
$$
 G_V(t)=(V-1)\log b_0(3Vt/(V-1))-3V\log b_0(t).
$$
The resulting upper estimate independent of the coupling width is
$$
 \boxed{A_Q(t)\le
 \frac{2h\,G_V(t)-g_{2h}^Q(t)}{2h-1}\le\frac{n}{n-1}G_V(t).} \tag{24}
$$
To prove it, use the diagonal projected one-step kernel. At fixed spatial configuration $x$, the temporal integration is over independent Haar vertex gauges $U_v$. Each spatial edge $e=(v,w)$ contributes a character of $U_v x_e U_w^{-1} x_e^{-1}$ up to the choice of endpoint frame. Take any spanning tree of the spatial torus and average its images under translations and lattice rotations, ignoring edge orientation. Each undirected bond occurs with probability $(V-1)/(3V)$ by edge transitivity. Jensen for the exponential of the average tree sum with coupling $3Vt/(V-1)$ bounds the diagonal integration by $b_0(3Vt/(V-1))^{V-1}$, by successively integrating leaves. The two spatial halves contribute $\int W_t^2$. The constant Fourier mode of the positive temporal convolution gives $\lambda_0^Q\ge b_0(t)^{3V}\int W_t^2$ on this slice, as in C (10). Thus $g_1^Q\le G_V$. Interpolate $g_h^Q$ between $g_1^Q$ and $g_{2h}^Q$ by convexity in the power. This proves (24).

The scale failure of the last upper expression in (24) can be checked without asymptotic assumptions. $G_V$ increases because $\mu$ does, and $\log b_0(ct)/c$ increases in $c>0$ by convexity. Hence
$$
 G_V(t)/V\ge\log b_0(3\cdot.32957)-3\log b_0(.32957)>.235 .
$$
Use $1+t^2/2\le b_0(t)\le\exp(t^2/2)$ from the character series. The **bound** after dropping $g_{2h}^Q$ thus costs at least $.235 n^3$ even at the initial coupling. This is no lower bound for $A_Q$. Nor does the first expression save the two powers by its subtraction alone, since $g_{2h}^Q\le g_1^Q\le G_V$.

### An ordered test at the physical quarter period

Let $P=P^Q_{a,h}$, $Q=P^Q_{t,h}$, $p=P(0)$. Their purities are $\exp(-A_Q(a))$, $\exp(-A_Q(t))$. Since $p$ is the largest atom, $p\ge e^{-.28}>1/2$ and $p^2+(1-p)^2\ge e^{-.28}$, so $p>.8576$. Also $Q(0)\le\exp(-A_Q(t)/2)$. Coarsening to the vacuum and its complement therefore gives
$$
          A_Q(t)\le\frac{2}{p}\big[D(P\Vert Q)+H_2(p)\big],  \tag{25}
$$
where $H_2(p)=-p\log p-(1-p)\log(1-p)$. In particular a reverse ordered divergence at most $.001687 n$ would suffice for the quarter bound. For the constants use $\log2<.7$ and $.8576/508-.7/2^{21}>.001687$. This uses the actual normalized $h$th powers on the quarter slice. The upper pressure expression from (17) alone again costs at least $.028 n^3 h(t-a)^2/[2(1+6t)^2]$ by (20). Nothing in (25) licenses replacing the reverse divergence by the forward one.

### A direct Wilson test without a spectral correspondence

For a short period $p$ divisible by two, on either fixed spatial slice put $J_p=K_t^{p/2}$ and
$$
 \mu_p(x)=K_t^p(x,x)/Z_p,\qquad
 P_x(y)=J_p(x,y)^2/K_t^p(x,x),\qquad
 c(x,z)=\int\sqrt{P_x(y)P_z(y)}\,dy .
$$
These are the conditional distributions of the opposite slice on the short circle. On the circle of length $2p$, let $\bar F_p$ be the **opposite** pair, density $K_t^p(x,z)^2/Z_{2p}$. The adjacent pair at separation $p/2$ instead has density $J_p K_t^{3p/2}/Z_{2p}$, with the distinct start $K_t^{2p}(x,x)/Z_{2p}$ and its own transition. Composing the two square roots gives
$$
 \begin{aligned}
 c(x,z)&=\frac{K_t^p(x,z)}
 {\sqrt{K_t^p(x,x)K_t^p(z,z)}},\qquad
 \frac{d\bar F_p}{d(\mu_p\otimes\mu_p)}
            =\exp(A_p)c^2,\quad A_p=2H_p-H_{2p},\\
 \exp(-A_p)&=\mathbb E_{\mu_p\otimes\mu_p}c^2,\\
 \boxed{A_p=2\mathbb E_{\mu_p\otimes\mu_p}[-\log c]
                     -D(\mu_p\otimes\mu_p\Vert\bar F_p).}     \tag{26}
 \end{aligned}
$$
The last term is a negative full-period correction in this expression. All densities here are positive continuous at finite volume. The two starts on the right are independent **before** the single likelihood to the opposite full pair. They do not denote independent endpoints under either periodic joint.

At $p=h$ on spatial side $n$, a sufficient quarter-size estimate is
$$
  (\mu_h\otimes\mu_h)\{c\ge e^{-.001 n}\}\ge e^{-.00193 n}.   \tag{27}
$$
Indeed $.002+.00193<1/254$. The requirement permits a rare set of pairs. For an upper estimate using only a single starting slice law, write $I_p=D(p_H^{(p)}\Vert\mu_p\otimes\mu_p)$ for the mutual information of the two short cuts. Their affinity against independence is the Rayleigh quotient of $J_p/\sqrt{Z_p}$ at $\sqrt{\mu_p}$, at most $1/\sqrt{B_p}$. Jensen gives $I_p\ge -2\log\operatorname{Aff}\ge g_p\ge A_p/2$. Thus $I_h\le n/508$ would also suffice. Neither of these estimates is implied by the elementary projection bound.

## 8. A weaker requirement for the high arm alone

There is a more permissive condition when the sole goal is the $.22w$ high integral. Use (26) at $p=h$ now on spatial side **$2n$**. The opposite full pair in (26) is exactly the physical short pair in (1), and the half-period starting marginal in (26) uses its own normalization. At the same coupling $t_*$ as before,
$$
 A_h(t_*)=2g_h(t_*)-g_n(t_*)
 > 2\big[(.9263-.5)n/8-\log(5000n^3)\big]-\log1.167
 >.10652 n.                                                   \tag{28}
$$
This follows directly from (4) and $U\le W e^{hq}(B_h-1)$. The [transverse half-side theorem, lines 91–100](../LEAN/aperanton/Aperanton/ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D.lean#L91) at argument $n/2$ gives $A_h\le27 A_Q$ at **that same coupling**, so $A_Q>n/254$ follows as before. No reverse transverse inference has been used.

A direct sufficient estimate ruling out failure without requiring (27) is
$$
 \boxed{
 (\mu_h\otimes\mu_h)\{c\ge e^{-.03 n}\}\ \ge\ e^{-.0465 n}
 \quad\text{on spatial side }2n .}                           \tag{29}
$$
It suffices for this to hold at every candidate $t\in[a,d]$ satisfying (4) on the stated stopped paths. Indeed (26) then gives $A_h\le .1065n$, contradicting (28). More generally any $x,y\ge0$ with $2x+y\le .10652$ works with the respective exponents $x,y$. This criterion asks only for some overlap of the two normalized Wilson conditionals with enough mass of independent starts. It is a sufficient test, not a necessary criterion for all possible proofs. No uniform lower bound at every held exterior is required.

In terms of the signed entropy diagnostic, the sufficient numerical budget before rounding follows from (3), (7) and (9). With $\eta=\nu([a,d])$, $E_0=4\cdot10^{-9}w^2+10^{-29}w$, either choice of $\mathscr D$ suffices if
$$
 \int\mathscr D\,d\nu\le
 \frac{.0986n}{1.151}\left(.22w+U(a)-E_0-\eta e^{-.0000475n}\right)
                  -\eta e^{-.00007n}.                         \tag{30}
$$
A simpler sufficient budget is $.01883 n w$ on the paths outside C (15). The exact alternative using no auxiliary entropy bound at all is to control the two positive terms of (3) with their $-U(a)$ correction. None of (27), (29) or (30) has been established for unrestricted stopped durations. The direct pressure estimate demonstrably loses the needed cancellation. A useful next calculation would be a lower bound for the conditional overlap in (29) after integrating the two interiors with their separate endpoint normalizers, or a lower bound on the weighted leading-product curvature subtracted in (16) which removes the extensive pressure contribution.


### Precision of the rare-pair criterion

The free choice of exponent in (29) can be made separately at each candidate coupling. There is a simple check on how much this loses. For any one of the pairs in (26) put $D_*=\sup_{0<z\le1} z\,\Pr_{\mu_p\otimes\mu_p}(c^2\ge z)$. Integration of the tail from zero to one gives
$$
 D_*\le e^{-A_p}\le D_*(1+\log(1/D_*)).
$$
Thus the best single-threshold estimate measures $A_p$ within an explicit logarithmic correction on the negative log scale. For a test entirely at the physical spatial side $2n$ and a candidate $t$, a sharper sufficient version of (29) is obtained by proving
$$
 D_*\ \ge\ 1.167\,(5000 n^3)^2\exp(-(k(t)-h)/4).
$$
The bound is needed only when (4) holds there. Substitute it into (26) and use $g_n<\log 1.167$ to contradict the strict first inequality of (28). This involves only two conditioned interior integrals at that coupling, with a set of starting pairs measured under the actual short marginal. It does not require a comparison of all ordered labels or a claimed small derivative. The same experiment at spatial side $n$ with $D_*\ge e^{-n/254}$ suffices for the quarter-size goal. The two spatial orientations cannot be interchanged.

## 9. Verification and scope

I used the committed C paper at 8518b2fa44, with its signed complement and stopped comparison restored in (3). The source check included b3549811fb and the named Wilson files. The periodic normalization agrees with [SignedWilsonIntervals4D, lines 44–68](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44), using $N=n$ in that source for (1). The exact [two-coupling theorem, lines 695–729](../LEAN/aperanton/Aperanton/RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D.lean#L695) has a permutation and modewise log comparisons for eventual Gram truncations among its premises. Ordered probability matching in (5) does not furnish those comparisons. The two-cut projections used here do not substitute a radial collar update for time transfer. No auxiliary power is assumed cold at an extra coupling.

I independently checked the numerical margins with 43 integer interval comparisons and six invalid tightenings, using binary units $2^{-224}$, outward rounding, inverse bisection for logarithms and square roots, and the degree-80 exponential expansion at argument divided by 64 followed by six squarings. The series remainder before squaring is at most $3/81!$ on the reduced unit interval. For example at $n_0$ the lower arithmetic bounds from §4 for the forward divergences divided by $n$ are $.09448186694$ and $.03470927950$ rounded down. The two branches of the cut overlap bound use the same loss $(c_0^*+.25)/(2n_0)+(2.509+.141)/n_0$. These checks certify scalar inequalities only. No transfer spectrum was simulated.

This is a paper calculation. The arithmetic ran in memory. No worker, Lean file, shared queue, build or probe was requested or changed. The full-width high estimate, the quarter-size bound on the full path and the independent low-bias tests remain open. This establishes no cold ladder, continuum convergence, field survival, OS reconstruction or mass gap.
