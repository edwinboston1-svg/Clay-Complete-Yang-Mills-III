# Wilson innovation bias and transport of the spectral cap

**27 December 2026 · 6F42 · finite-volume paper proof**

This continues [D, the diagonal calculation](WILSON_DIAGONAL_FLUX_ON_THE_CROSSING_STRIP_20261227_0CFB29_6F42.md#L170), especially (11), (16) and (23). I also use [T, the two periods](WILSON_JOINED_RESPONSE_AND_THE_TWO_PERIOD_CANCELLATION_20261227_70FCED_6F42.md#L129), [S, the outward derivative](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md#L106) and [K, the angular insertion](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L19).

**Results.** A complete crossing with the terminal smaller ceiling forces the joined innovation bias above $.5007$ in an explicit positive weighting on exactly the band of D (16). A general failure of the $.4$ test with endpoint smaller control forces bias above $.3899$ with a cutoff at most $4\log N+28$. Only energies below $20$ are needed when the interval width is at least $.018$. There is a separate estimate for the signed cap on the smaller path. Its starting cost is below $.034w$ on the inductive ladder. A failure of the high test then forces an excess above $.085w$ after subtracting twice an explicit nonnegative spectral sum. The excess uses the original vacuum and the Wilson six-staple insertion. The signed high test is still open.

The new calculation is an obstruction. It does not exclude the required biases in the interacting theory. In particular the constants on the right of the new comparisons do not constitute bounds on the missing Wilson expectations.

## 1. Laws, normalization and audit of the diagonal

Use probability Haar on SU(2), $\chi=2\operatorname{Re}$ in the unit quaternion convention, and $e^{t\chi}$ once per unoriented face. Fix a dyadic $M\ge2^{22}$ and use every $i\ge0$ on that base. Write
$$
 N=2^i M,\quad s=N/2,\quad c_0=11/(6\pi^2),\quad t_{-1}=.32957,\qquad
 t_i=c_0\left(2+i\log 2+\frac{51}{121}\log(2+i\log2)\right).
$$
This is the defining-carrier [schedule, lines 604–620](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604) with intercept $2c_0$ and zero errors. For $[a,b]\subseteq[t_{i-1},t_i]$ put $0<w=b-a<.153$ as in D §1. At $n=N$ or $s$ we have $n\ge2^{21}$ and $t\le .2\log n$. All spatial sides are $2n$, $v=(2n)^3$, $m=3v$.

Use $K=Wk_t W$ with $W=\exp(tS_{\rm sp}/2)$, $S_{\rm sp}$ the spatial character sum and $k_t$ the temporal kernel with time links integrated. Keep the gauge projection. Write $T_0=K/\lambda_0$, $\Omega$ its positive Haar-unit vacuum, $\pi=\Omega^2 dx$. With $h=n/2$ and $L=K^h$ set
$$
 H=\operatorname{Tr}K^n,\quad F=\operatorname{Tr}K^{2n},\quad A=\log(H^2/F),\quad
 \begin{array}{lll}
 p_H=L(x,y)^2/H,& \mu=K^n(x,x)/H,& P=L(x,y)^2/K^n(x,x),\\
 p_F=L(x,y)K^{3h}(x,y)/F,& \nu=K^{2n}(x,x)/F,& Q=L(x,y)K^{3h}(x,y)/K^{2n}(x,x).
 \end{array}                                                     \tag{1}
$$
The common bridge divides by $L(x,y)$. Products of kernels in these densities are pointwise. The likelihood $d=p_F/p_H$ is on that record and has to be projected when the record is reduced. Both starts are retained. The unrelated tilt of [#1501, lines 44–68](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44) occurs in the raw balance $e^{-rt}(46F-45H^2)$, with $r$ there a real parameter.

Use real ordered positive modes $\psi_j=\Omega\varphi_j$, ratios $\rho_j=\lambda_j/\lambda_0$, $E_j=-n\log\rho_j$, $z_j=\rho_j^n$, $D_j=\partial_t\log\rho_j$. The vacuum is index zero, $D_0=0$. Unless indicated sums omit it. Write
$$
 X=\sum z_j,\quad Y_2=\sum z_j^2,\quad
 r=16384,\quad R=\sum_{j=1}^r z_j,\quad \alpha(y)=(r/y)^{1/n},
 \quad\Delta(y)=y(\alpha(y)-1),\quad B_n(y)=-\log(1-1/\alpha(y)).
$$
The large strip is $.035\le A(t,N)\le .10$ throughout. The smaller path goes from $a=t_{i-1}$ with $A(a,s)<.10$ to a first hit $A(b,s)=.28$. Only the latter path needs the inductive starting bound in §5.

### What cancels

For the full circle the four-cut joint is $\prod L(x_j,x_{j+1})/F$. Conditional on opposite cuts, the signed adjacent difference of an endpoint function $f$ is
$$
 \mathscr R f(x,z)=\int L(x,y)L(y,z)(f(x,y)-f(y,z))\,dy/K^n(x,z).
$$
The opposite-pair measure is $K^n(x,z)^2/F$. The adjoint back to the short pair uses **one** factor $d$, since each of the two adjacent pairs has marginal $p_F$. Multiplying the input by $L/\sqrt H$ and output by $K^n/\sqrt F$ gives the commutator with $L/\sqrt H$, scaled by $H/\sqrt F$. Reflection on the other half gives the two positive adjacent terms and two negative opposite terms. For the central action mark of T §3 this yields exactly $n^2[C_H(h)-2(\sqrt F/H)(C_F(h)-C_F(n))]$, with each covariance using its own periodic mean.

The operator $\mathscr T=I-(\sqrt F/H)\mathscr R^*\mathscr R$ thus multiplies entry $ij$ by $1-(\eta_i-\eta_j)^2$ where $\eta_j=\rho_j^{n/2}/(1+Y_2)^{1/4}$, with $\eta=0$ on the null block. The time-reflected central insertion uses $(K'K+KK')/2$ between $K^{h/2-1}$ factors. Its centered, scaled diagonal is $n\sqrt{p_j}(D_j-\sum p_uD_u)$ with $p_j=z_j/(1+X)$ including the vacuum. In T the actual multiplier is $\mathscr T^{1/2}P_k(\mathscr T)$ with $k=\lceil12\log n\rceil$ and $P_k(y)=\operatorname{Cheb}_k(32y/15-1)/\operatorname{Cheb}_k(17/15)$. It is one on every equal block.

For a **diagonal test at the same coupling**, every unequal pair drops out of the inner product exactly. This holds at any separation. The surviving derivative on a tied positive block is scalar almost everywhere. Indeed the ordered one-sided slopes there are the eigenvalues of the compressed derivative in opposite orders by the finite spectral projection and min–max argument. At simultaneous differentiability points they all coincide. The ordered positive ratios are locally Lipschitz and a common null set suffices for the countably many sizes and indices. Measurable bases may be chosen as in D §1. Cut expectations can depend on that choice before summation. The estimates below are uniform in it.

### What moves under differentiation

The preceding cancellation would be false as a rule for differentiating arbitrary weighted spectral projections. Here is the calculation needed for caps. Let $S(t)$ be $T_0^n$ or the interpolated positive trace-class polynomial in §5, with the vacuum included. Take $f_\tau(x)=\min(x,\tau)$, $\tau>0$, and a norm differentiable bounded test $W_1(t)$. Away from slope knots and almost everywhere at crossings,
$$
 \frac d{dt}\operatorname{Tr}(W_1 f_\tau(S))
 =\operatorname{Tr}(W_1' f_\tau(S))
 +\sum_{\lambda,\mu} f_\tau^{[1]}(\lambda,\mu)
       \operatorname{Tr}(W_1 P_\lambda S' P_\mu).                 \tag{2}
$$
Here $P_\lambda$ are whole eigenspaces including the kernel. The divided difference is $(f_\tau(\lambda)-f_\tau(\mu))/(\lambda-\mu)$ off the diagonal and the derivative on it. At a persistent cap one can use either derivative on the capped eigenspace since $P_\tau S' P_\tau=0$ almost everywhere there.

For precision, interpret the sum as the derivative of the linear part $S$ minus that of $(S-\tau I)_+$. At any fixed parameter only finitely many eigenvalues can exceed $\tau/2$ locally. Separate them by a locally fixed contour in the resolvent set. Their subspace and its orthogonal complement can be identified with fixed subspaces by the isometry from the polar decomposition of the overlap of the two nearby splittings. In these coordinates the positive part is a finite matrix. For distinct blocks differentiating $SP_\lambda=\lambda P_\lambda$ for a separated block, or the contour formula for the block, gives the divided difference in (2). On a block at the kink whose compression of $S'$ is zero the matrix deviates from $\tau I$ by $o(|dt|)$ after transporting the block. Its positive part then has zero derivative. Ordered slopes vanish almost everywhere on a level set by absolute continuity. The finite-dimensional positive part is locally Lipschitz in Hilbert–Schmidt norm, as the metric projection onto the closed positive cone. The uncapped linear part is differentiable in trace norm by the product rule for powers of the smooth Hilbert–Schmidt transfer. This proves the formula and local absolute continuity for the piecewise smooth weights used here. For a merely differentiable $W_1$ the derivative formula itself suffices.

For general $W_1$ the off-block terms survive even for a very narrow separation. For a Hilbert–Schmidt test their total absolute value after grouping in pairs of blocks is bounded by $\|W_{1,\rm off}\|_2\|S'_{\rm off}\|_2$ since $0\le f_\tau^{[1]}\le1$. This is a cost and gives no physical smallness. The high projector alone can jump. In the capped sum its jump is paired with the complementary $\tau P$ term. With $W_1=I$, or with a commuting weight, cyclicity kills the mixed blocks. A varying commuting weight still has the first term of (2). The vacuum contributes the constant $\tau$ for our caps $0<\tau<1$ and is subtracted.

All selected terminal weights used below are **scalars on ordered labels**. They are not fixed endpoint operators transported through the path. At a crossing of labels the ordered scalar primitive is continuous even if the projectors exchange. A split tie contributes its common slope with the stated scalar multiplicities. A test fixed in the terminal eigenbasis has no such justification. In the cap proof the moving weights are differentiated explicitly. No indicator is differentiated against a spatial insertion.

## 2. The joined insertion with one common cut

Use the open vacuum triple of [D §3](WILSON_DIAGONAL_FLUX_ON_THE_CROSSING_STRIP_20261227_0CFB29_6F42.md#L128). Given $x\sim\pi$, take independent neighbors $z,y$ by $k^\circ(x,y)g(y)\,dy/(\lambda_0 h_0(x))$, where $g=W\Omega$, $h_0=\Omega/W$ and $k^\circ(x,y)=\prod_e e^{2t x_e\cdot y_e}$. Temporal gauge fixes the common open frame. The projected transfer agrees on invariant functions after the far change of gauge. It remains projected in (1).

Write $\mu_1=\partial_t\log\int e^{t\chi}$, $\mathscr D=t^{-1}\partial_{\rm out}\mathcal U-\mu_1 I$ with $(\Delta-4t^2)\mathcal U=0$ in the unit four-ball on a link, and sum over links with subscript $\Sigma$. Set
$$
 \begin{aligned}
 V&= S_{\rm sp}+\tfrac12(\mathscr D_\Sigma g/g+\mathscr D_\Sigma h_0/h_0),\\
 B&=\mathscr D_\Sigma g_z/g_z-\sum_e(2x_e\cdot y_e-\mu_1),
       \qquad g_z=e^{tS_{\rm sp}}k^\circ(\cdot,z),\\
 \delta_j&=\varphi_j(y)-\rho_j\varphi_j(x).
 \end{aligned}
$$
The signed identity, with the vacuum removed, is
$$
 D_j=\mathbb E\left[(\varphi_j(x)^2-1)(V-\pi V)
                       +B\delta_j^2/(2\rho_j^2)\right].          \tag{3}
$$
Indeed Green's identity against $g_z k^\circ(\cdot,y)$ gives $\mathbb E[B\mid z,y]=0$. Conditional on $x,y$ replace $\mathscr D_\Sigma g_z/g_z$ by $\mathscr D_\Sigma g/g$ by the eigenfunction equation. The mixed term of the expansion then contributes $\int g\varphi_j\mathscr D_\Sigma(h_0\varphi_j)-\pi(\varphi_j^2\mathscr D_\Sigma g/g)$ after division. The last square adds $\pi[\varphi_j^2(\mathscr D_\Sigma g/g-\mathscr D_\Sigma h_0/h_0)]/2$. This uses $\mathscr D_e k^\circ=(2x_e\cdot y_e-\mu_1)k^\circ$. Adding the shift gives exactly the differentiated temporal weight and both spatial halves minus the vacuum derivative. The current term is nonnegative on the full law by the boundary minimum argument of [S (8)–(11)](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md#L130). No sign is used after cutting.

For a given size and coupling every summand uses the same event
$$
 R_t=84e^{16t},\quad L_*=44\log n,\quad
 A_*=6(\sqrt{96n^3R_tL_*}+2R_tL_*/3),\quad \mathcal G=\{|B|\le3A_*\}.
$$
Let $\epsilon=n^{-40}$, $M_t=mR_t\le2016 n^7$. By [S (13)–(15)](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md#L188), $\Pr(\mathcal G^c\mid z,y)\le\epsilon$, the bad mass with $\varphi_j(x)^2$ is at most $3n^{-20}/\rho_j^2$, and that with $\delta_j^2$ is at most $8n^{-20}$. These use the six conditional classes and the independent fresh pair for the middle square. Also $|V|,|B|\le M_t$.

Let $D_j^{\mathcal G}$ denote (3) with the indicator on both terms as in D. For an additional check define $D_j^\circ$ with the same indicator and with $\pi V$ replaced by $\mathbb E[V\mid\mathcal G]$ and $B$ replaced by $B-\mathbb E[B\mid z,y,\mathcal G]$. The expectation itself stays unnormalized on the event. These are signed corrections under the same vacuum law. Explicitly
$$
 \mathbb E[B\mid z,y,\mathcal G]=
 -\frac{\mathbb E[B1_{\mathcal G^c}\mid z,y]}{\Pr(\mathcal G\mid z,y)},\qquad
 \mathbb E[V\mid\mathcal G]-\pi V
 =-\frac{\mathbb E[(V-\pi V)1_{\mathcal G^c}]}{\Pr(\mathcal G)} .
$$
The first change costs at most $M_t\epsilon(1-\rho_j^2)/(2\rho_j^2(1-\epsilon))$ since $\mathbb E\delta_j^2=1-\rho_j^2$. The second costs at most $4M_t\epsilon/(1-\epsilon)$. Recentring the other factor in a centered product contributes zero under that same conditional law. In particular $\mathbb E[1_{\mathcal G}B\varphi_j(y)^2]$ was the negative of its complement, not zero. Using D (8) with these costs gives for either version
$$
 |n(D_j-D_j^\circ)|,\ |n(D_j-D_j^{\mathcal G})|
       \le 25000 n^{-12}/\rho_j^2 .                            \tag{4}
$$
We never apply a spherical derivative to the hard indicator.

For nonnegative weights $a_j(t)$ use
$$
 H_a^\circ=n\sum a_jD_j^\circ=n\Lambda_a\mathcal B_a^\circ,\quad
 \Lambda_a=\sum a_j(1-\rho_j^2)/(2\rho_j^2).
                                                                    \tag{5}
$$
The subscript $a$ denotes the weight list in (5), separate from the left endpoint. The bias $\mathcal B_a^\circ$ is precisely the joined shift divided by $\Lambda_a$ plus the cut current under density $\sum a_j\delta_j^2/(2\rho_j^2\Lambda_a)$, as in D (11), with the specified recentring. Use zero for the product at $\Lambda_a=0$. We also give the same bounds for D's original version.

Write $\int^\circ$ for integration off one optional common coupling set $|\mathcal T|\le10^{-10}w^2/N^4$. For simultaneous applications use the smallest allowance or the empty set. The denominator of a mean is always the original width. If using one fixed set for arbitrarily short intervals, the valid unconditional choice here is empty. This coupling loss and the configuration loss (4) use different measures.

## 3. A stronger obstruction on exactly the selected band of D (16)

Let $n=N$, $A(a,N)=.035$, $A(b,N)=.10$ on the large strip, and assume $A(b,s)\le.28$ only at the upper end. Then $R(a)<.01782$, $R(b)>.049327$ by [D (3)–(6)](WILSON_DIAGONAL_FLUX_ON_THE_CROSSING_STRIP_20261227_0CFB29_6F42.md#L86). Use the same labels $1\le j\le r$, $E_j(b)\le18$, and the same windows $I_j=1_{\{|E_j(t)-E_j(b)|<2\}}$ as D (16). For clarity normalize their terminal weights to sum to one,
$$
 Z=\sum_{\rm selected}z_j(b)\ge R(b)-r e^{-18}>.049077,\qquad
 v_j=z_j(b)/Z .
$$
This multiplies both the numerator and the denominator below by the same constant compared with D. It does not change any field law or conditional density.

Clip the displacement, keeping its sign, and define its mean attenuation
$$
 U_j(t)=E_j(b)+\operatorname{clip}_{[-2,2]}(E_j(t)-E_j(b)),\qquad
 M_E(t)=\sum_{\rm selected}v_j U_j(t).
$$
All $U_j$ lie between $2.94$ and $20$ because the large strip implies $z_j(t)\le X<.052732$ throughout. The boundary level sets have derivative zero almost everywhere. Thus $-M_E'=n\sum v_j I_j D_j$. The tangent inequality $\operatorname{clip}_{[-2,2]} d\ge2-e^{1-d}$ and the entropy of the selected probabilities give
$$
 M_E(a)-M_E(b)\ge2-e R(a)/Z>1.0129,\qquad
 M_E(b)=\sum v_j\log(1/v_j)-\log Z\le\log(r/Z)<12.719 .
$$
Use $a_j=v_j I_j$. The new signed calculation is
$$
 \int_a^b\frac{n\sum a_jD_j}{M_E}\,dt
 =\log\frac{M_E(a)}{M_E(b)}
 >\log(1+1.0129/12.719),\qquad
 0\le\frac{n\Lambda_a}{M_E}\le e^{40/N}.                     \tag{6}
$$
For the second inequality use $n(e^{2E_j/n}-1)/2\le E_je^{40/n}$ on active labels. Inactive clipped energies stay positive. Keeping the inactive contributions in $M_E$ avoids any differentiation of a moving active-set count.

The configuration error from (4) in the first integral is $<10^{-43}w$. For a pointwise bound on a removed coupling use $|D_j|\le 2\cdot12v/\rho_j$ since the raw one-step derivative kernel is bounded in modulus by $12v K$, and the vacuum is subtracted. On the band this gives $|n\sum a_jD_j|/M_E<66N^4$. Thus the additional loss is at most $66\cdot10^{-10}w^2$. Since $w<.153$,
$$
 \boxed{\int^\circ \frac{n\Lambda_a}{M_E}\mathcal B_a^\circ\,dt
    > .5007\int^\circ \frac{n\Lambda_a}{M_E}\,dt .}             \tag{7}
$$
The weight integral is strictly positive by (6) and the losses. This is a stronger numerical threshold with the **additional weight $1/M_E$**. D (17) used the weight $n\Lambda_a$ alone. All active terms satisfy $2.94<E_j(t)<20$. Equation (7) holds for the original D (11) cut as well. No assumption about the sign of an individual mode's speed was needed.

## 4. Arbitrarily short intervals on the large strip

Assume $A(a,s),A(b,s)\le.28$ for this result. No smaller bound is required inside. Write $R_*=.015707$ and $D_*=.198$. On the strip $R<.052732$, and the two endpoints have $R>R_*$ by D (3). The exact target is
$$
 \int_a^b \mathcal C_r\,dt
 =\int_a^b\frac{\sum_{j\le r} z_jD_j}{R(t)(\alpha(R(t))-1)}\,dt
 =[B_n(R)]_a^b.                                               \tag{8}
$$
One may insert $1_{\{R>R_*\}}$ in this integral by the clipped primitive. The actual inverse weight stays inside. We use a second primitive only with a **width-dependent** comparison.

Put
$$
 C_w=\max(20,\log(r/(.0019w))),\qquad C_N=4\log N+28 .
$$
If $C_w\le C_N$, set $C=C_w$, $\tau=e^{-C}$ and
$$
 L_r=r\tau+\sum_{j\le r}(z_j-\tau)_+ .
$$
Then $R\le L_r\le R+r\tau$. In particular $L_r<.05277$. The derivative of $B_n$ is $1/(n\Delta(y))$. On $R_*\le y\le.05277$, $n\Delta(y)\ge y\log(r/y)>.198$. Hence
$$
 [B_n(R)]_a^b\le[B_n(L_r)]_a^b+\frac{r\tau}{D_*}
 \le [B_n(L_r)]_a^b+.0096 w .                                \tag{9}
$$
Only the starting error costs here. By (2) or the scalar chain rule the latter increment integrates the weights
$$
 a_j(t)=\frac{1_{\{L_r>R_*\}}\,1_{\{j\le r,\ E_j<C\}} z_j}
                      {n\Delta(L_r(t))},\qquad
 [B_n(L_r)]_a^b=\int_a^b n\sum a_jD_j\,dt .
$$
In particular no denominator from the terminal coupling is used.

If $C_w>C_N$, use $C=C_N$ and **$L_r=R$** in the displayed weights, retaining the denominator of (8). By the one-step kernel bound from §3 the omitted portion on the active set now costs at most
$$
 \frac{192 N^4 r}{D_*}e^{-(1-1/N)C_N}\,w<.000012w.             \tag{10}
$$
Here $C_N/N$ decreases for the allowed $N$. The ratio test handles arbitrarily short intervals where an endpoint payment for $r e^{-C_N}$ would fail.

In both cases (4) costs less than $10^{-42}w$ since $\sum a_j\le .052732/.198$ and $C\le C_N$. The coupling-set loss is at most $52\cdot10^{-10}w^2$ by the same kernel bound. To bound the scale, extend to all $r$ entries with masses $\max(z_j,\tau)$ in (9), or $z_j$ in (10), before using concavity of $u^{1-2/n}$. Their sum is $L_r$. On the active set,
$$
 n\Lambda_a\le\frac{L_r(\alpha(L_r)^2-1)}{2\Delta(L_r)}
 =\frac{\alpha(L_r)+1}{2}<1.000002 .
$$
Thus on either branch
$$
 \boxed{\int_a^b\mathcal C_r\,dt\le
           \int^\circ n\Lambda_a\mathcal B_a^\circ\,dt+.00961 w.}        \tag{11}
$$
In particular a failure of the $.4$ mean requires $\int^\circ n\Lambda_a\mathcal B_a^\circ>.3899\int^\circ n\Lambda_a$, with a nonzero weight. This compares the joint quantity with no variation norm on the low levels. When $w\ge.018$ the cutoff is $20$. The weights here are instantaneous thermal masses. They differ from the terminal window in (7).

## 5. New initial information and a width bound for the moving cap

For this section $n=s$, $a=t_{i-1}$, $A(a,n)<.10$, and $b$ is any later coupling up to and including the first hit of $.28$ or the end of the step, whichever comes first. Assume
$$
 A(a,n/2)\le.28 .
$$
This is an additional premise on a single path. It is already available in the **joint induction** if the preceding step succeeded with the requested uniform smaller ceiling, because its smaller side was $N/4=n/2$. For $i=0$ the initial dyadic mirror calculation gives it as well. A preceding result only at the larger size would not imply this premise.

At $a$,
$$
 X(a)<.052732,\qquad D_{1/2}(a):=\sum_j e^{-E_j(a)/2}<11.29 . \tag{12}
$$
To check this use the time $n/2$ on three successive spatial doublings. With $p$ the old time probabilities the new defect is $-\log\sum p_j^4-2B_{\rm transverse}$, $B_{\rm transverse}\ge0$. The sharp fourth-moment bounds of [K §3](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L153) starting at $.28$ give $.61362,1.6717,4.965$. Consequently $1+D_{1/2}\le e^{4.965/2}\sqrt{1+X}$ at this coupling. The registered [half_side, lines 91–100](../LEAN/aperanton/Aperanton/ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D.lean#L91) supplies the coarser factor 27. Its later finite-cutoff cluster theorems have their own hypotheses. The constants in (12) use the sharper paper comparison. On the whole path $X<.167$.

### A pair of integer powers on the same transfer

The cap of interest is $C=24$, $\tau=e^{-24}$, $U_C(t)=\sum\min(z_j(t),\tau)$. Introduce the increasing parameter
$$
 \kappa(t)=(n+2)e^{-2(b-t)}-2,\qquad
 k=2\lfloor\kappa/2\rfloor,\quad \theta=(\kappa-k)/2,
$$
and define
$$
 y_j(t)=(1-\theta)\rho_j^k+\theta\rho_j^{k+2},\qquad
 Y(t)=\sum \min(y_j(t),\tau) .
$$
We have $k/n\ge e^{-2w}-4/n>.736$, and $Y(b)=U_C(b)$. At $b$ use the left derivative if needed. Integrals ignore the finite set of knots. The polynomial is continuous there. The coefficients are interpolated between integer powers, with no fractional-period Gibbs measure.

The quantity $Y$ is a spectral statistic on the same ensemble. For example an integer moment of power $p\in\{k,k+2\}$ inserts the weight $\rho_j^{p-n}$ against $(1+X)p_j$ in the short law. For a direct check put $L_0=T_0^h$. Then $\mathbb E_{p_H}[T_0^{p-h}(x,y)/L_0(x,y)]=(1+X_p)/(1+X)$, where $X_p=\sum_{j\ge1}\rho_j^p$. This follows by kernel composition, uses $p>h$ and requires subtracting one after multiplication by $1+X$ to recover $X_p$. The explicit finite formula for the insertion under the two-step vacuum law is given below. The full $F$ and short $H$ entering the defect and the single likelihood of (1) remain unchanged. There is no assumption of coldness or of a response estimate at another time period.

### Why the initial error is proportional to the width

For this calculation only, freeze each $E=E_j(a)$ and let $u$ run from zero to $w$ in the interpolation with $\kappa=(n+2)e^{-2u}-2$. Denote the polynomial by $y(u)$. Then $y(0)=e^{-E}$ and off the knots
$$
 y'(u)=(\kappa+2)e^{-k E/n}(1-e^{-2E/n})\ge0.
$$
If $E\le60$, then
$$
 \frac{y'}y\le(\kappa+2)(e^{2E/n}-1)
 \le 2(1+2/n)e^{120/n}Ee^{-2u}\le2.001 E e^{-2.001u}.
$$
Thus $y(w)\le e^{-qE}$, $q=e^{-2.001w}$. The increase after capping is zero for $E\le24$. For $24<E\le24/q$ its upper bound after multiplication by $e^{E/2}$ is $e^{-24+E/2}-e^{-E/2}$, increasing. Above $24/q$ the bound is $e^{-(q-1/2)E}-e^{-E/2}$, decreasing since $(2q-1)e^{(1-q)E}\ge1$ for $E\ge24/q$, $q\ge.736$. For the last inequality use $-\log(2q-1)\le2(1-q)/(2q-1)$. The maximum is therefore
$$
 e^{-24+12/q}\left(1-e^{-24(1/q-1)}\right).
$$
For $w\le.05$, bound the bracket by $24\cdot2.001 e^{2.001\cdot.05}w$. For $.05\le w\le.153$ bound it by one and maximize $e^{-24+12 e^{2.001w}}/w$ at $.153$ by its log derivative. After multiplication by $11.29$ both upper bounds are $<.034w$.

If $E>60$, use the derivative of $y$ itself. The increase times $e^{E/2}$ is at most $2.001 w E e^{-.236E}$, decreasing beyond $60$ and $<.001w/11.29$. Taking the larger of the bounds before summation against $e^{-E/2}$ and using (12) proves
$$
 \boxed{0\le Y(a)-U_C(a)<.034 w.}                             \tag{13}
$$
The upper comparison is strict by the numerical margins. This proof still works when $\kappa$ has moved by less than one. Merely bounding $Y(a)$ by a small constant would not give (13).

## 6. The signed high contribution

If $U_C(b)\le Y(a)$ take an empty comparison interval. Otherwise stop at the first $d_0\in(a,b]$ with $Y(d_0)=U_C(b)$. It exists by continuity and $Y(b)=U_C(b)$. Before this stop $Y\le.167$. Use the active set $J(t)=\{j:y_j(t)<\tau\}$ and put
$$
 \begin{aligned}
 f_j&=(1-\theta)(k/n)\rho_j^k+\theta((k+2)/n)\rho_j^{k+2},\\
 \mathscr F&=n\sum_{J(t)}f_jD_j,\qquad
 \mathscr M=\frac{\kappa+2}{2}\sum_{J(t)}\rho_j^k(1-\rho_j^2)\ge0 .
 \end{aligned}
$$
Throughout a nonempty comparison interval,
$$
 \boxed{Y'=\mathscr F-2\mathscr M,\qquad
 U_C(b)-U_C(a)\le .034w+\int_a^{d_0}(\mathscr F-2\mathscr M)\,dt .}       \tag{14}
$$
Indeed $\theta'=\kappa+2$ and $\rho^{k+2}-\rho^k=-\rho^k(1-\rho^2)$. The factor two and its sign are important. There is no error term from the changing number of active modes. Apply (2) with $W_1=I$ to the polynomial, or subtract the finite positive part at $\tau$ from its full trace. On a persistent equality $y_j=\tau$ the combined derivative is zero almost everywhere even if $D_j$ is nonzero. Both terms must be omitted together there. This is the weighted motion of the cap. In particular the projector is not held fixed in differentiating an unweighted count. In the empty case use zero for the integral and only the inequality for the endpoint change.

Every active mode has $E_j>24$, since $y_j\ge z_j$. Every excluded mode has $E_j\le24/.736<33$. These energies are for the original period $n$. All traces exist at the fixed cutoff. The estimate uses no uniform bound on $\sum\rho_j^{k-2}$.

### Exact outer experiment and its hard complement

In the same two-transition vacuum law of §2, before fixing the temporal frame the density is $\Omega(z)T_0(z,x)T_0(x,y)\Omega(y)$. Given the adjacent spatial slices sample the time links with the Wilson density divided by $k_t$ on that step. In the common open frame set
$$
 G_j=\rho_j^{-2}\varphi_j(z)\varphi_j(y)-1,\quad
 G^{(p)}=\frac{T_0^{p-2}(z,y)}{\Omega(z)\Omega(y)}-(1+X_p),\quad
 X_p=\sum_{j\ge1}\rho_j^p.
$$
The kernel in the numerator is the **projected** one. All positive modes are invariant, so the frame change preserves the factors. By composition with the projected two-step joint,
$$
 G^{(p)}=\sum_{j\ge1}\rho_j^p G_j,\qquad
 \mathbb E G^{(p)}=0,\qquad \mathbb E|G^{(p)}|\le2(1+X_p).
$$
The sum is justified at fixed volume by $\sum\rho_j^{p-2}<\infty$. The uniform inequality uses positivity of the kernel and trace composition first.

For the angular mark take $\bar Y=(4v)^{-1}\sum_e[6\mu_1(6t)-r_e\mu_1(tr_e)]$ over the positive middle stars. Here $r_e$ is the length of the sum of the six inverse returns in the link's endpoint frame. The conditional numerator is $\exp(2tU_e\cdot\sum u_{ep})$, divided by $b_0(tr_e)$ with $b_0(q)=\int e^{q\chi}$. One integrates each bond in its own summand. The outer factor is fixed, the spatial, earlier and later temporal incidences are $4,1,3$, and the two temporal insertions agree on a transfer diagonal by reversibility. Thus $D_j=-v\mathbb E[G_j\bar Y]$ as in [K (2)](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L48). The scalar term cancels by the vacuum subtraction. We have $|\bar Y|\le12$.

The needed charge is
$$
 G_*=(1-\theta)(k/n)G^{(k)}
      +\theta((k+2)/n)G^{(k+2)}-\sum_{j\notin J,\ j\ge1}f_jG_j,\qquad
 \mathscr F=-nv\,\mathbb E[G_*\bar Y].                       \tag{15}
$$
This uses the **same vacuum triple**. The powers in (15) are outer weights. In terms of a short-period triple the density factor for changing the complementary length in a numerator would be the ratio $T_0^{p-2}/T_0^{n-2}$ with its corresponding trace normalizers. Neither (15) nor (1) calls for a second application of the slab likelihood.

For the uniform estimate, let $Z_y=\sum y_j$. The active portion is $\le.167$. There are at most $.167e^{24}$ excluded excited indices by the stopped cap. Their $y_j$ sum is at most
$$
 \sum_{\rm excluded} z_j^{.736}
 \le (.167e^{24})^{.264}(.167)^{.736}<95
$$
by concavity and $X<.167$. Also $0\le f_j\le y_j$ since $k+2\le n$ off the knots. Thus the two full terms in (15) together cost at most $2(1+Z_y)$ in $L^1$. The subtracted terms cost at most $95(1+e^{66/n})$ since $\mathbb E|G_j|\le1+\rho_j^{-2}$. In particular
$$
 \mathbb E G_*=0,\qquad \mathbb E|G_*|<400 .                  \tag{16}
$$
No separate lower bound on a high-band $\rho_j$ has been used. The charge is assembled with signs first.

Use $\mathscr F^\circ=-nv\,\mathbb E[1_{\mathcal G}(G_*-\mathbb E[G_*\mid\mathcal G])(\bar Y-\mathbb E[\bar Y\mid\mathcal G])]$. For $G=G_*$, $Y_0=\bar Y$ the signed complement identity is
$$
 \mathbb E[GY_0]-\mathbb E[1_{\mathcal G}(G-\mathbb E[G\mid\mathcal G])
                          (Y_0-\mathbb E[Y_0\mid\mathcal G])]
 =\mathbb E[1_{\mathcal G^c}G(Y_0-\mathbb E[Y_0\mid\mathcal G])] .
$$
This follows from $\mathbb E G=0$. Since $G$ is outer measurable the error in $\mathscr F$ is at most $24nv\cdot400\epsilon<10^{-180}$. For D's original uncentered cut use $12$ in place of $24$. The conversion from (3) to (15) was performed before cutting. We do not identify two differently cut integrands. In particular the good-event sum of the spherical $D_j^\circ$ over arbitrarily high modes would require an extra estimate if used instead of the outer response (15).

On $\mathcal T$ one can omit the **negative** $-2\mathscr M$ for an upper bound and charge $|\mathscr F|\le38400 n^4$. This costs at most $2.4\cdot10^{-7}w^2$ at $n=s$. The fixed cap derivative $U_C'$ uses exactly the same argument with $k=n$, $\theta=0$, $J=\{E_j>24\}$, so the same bound suffices for its removal. Write $J_C^{\mathcal G}$ for the original [D (21)–(23)](WILSON_DIAGONAL_FLUX_ON_THE_CROSSING_STRIP_20261227_0CFB29_6F42.md#L317), or its recentered version as just proved. Combining the two comparisons yields the width-proportional estimate
$$
 \boxed{\int_{[a,b]}^\circ J_{24}^{\mathcal G}\,dt
 \ \le\ .034001 w+
       \int_{[a,d_0]}^\circ(\mathscr F^\circ-2\mathscr M)\,dt .}         \tag{17}
$$
The same upper bound holds for $U_{24}(b)-U_{24}(a)$. For an empty comparison the second term is zero. In particular a signed cap response above $.01834$ forces
$$
 \boxed{\int_{[a,d_0]}^\circ(\mathscr F^\circ-2\mathscr M)\,dt
             >.085w .}                                       \tag{18}
$$
Indeed $(.034001+.085)\cdot.153<.01834$. This gives a numerical obstruction on a higher-energy signed sum including the term from changing the two powers. A proof of nonpositivity of that sum, even only in the integrated sense, would be more than sufficient. I have no such proof. The original cap itself is never replaced by a bare count of levels.

### A second obstruction for a first smaller hit

There is an independent test with no cap, using the same construction with speed $.65$ in place of $2$. Take $\kappa=(n+2)e^{-.65(b-t)}-2$, $Y=\sum y_j$, all excited indices active. At $a$, $k/n>.9053$ and the interpolation inequality applied to (12) gives
$$
 Y(a)\le X(a)^{.8106}D_{1/2}(a)^{.1894}<.14572 .
$$
Indeed $\rho^k\le z^{.9053}=z^{.8106}(\sqrt z)^{.1894}$. At a smaller hit $Y(b)=X(b)>.15027$. Stop at the first time $Y=.15027$. Now $\theta'=.65(\kappa+2)/2$. Equations (14)–(16) on this path use no excluded terms and $\mathbb E|G_*|\le2(1+.15027)$. The same error estimates prove
$$
 \int^\circ_{\rm stopped}(\mathscr F^\circ-.65\mathscr M)\,dt>.00454>.029w . \tag{19}
$$
This consequence does not require any separate upper bound at $N/4$ during the step. The prices concern the starting point of the **same** inductive path.

## 7. Remaining estimates and inference through the ladder

### What an unsuccessful step must exhibit

For the rank, (11) proves the required mean under the signed bound with coefficient $.3899$ in §4. For induction it suffices to exclude (7) on the putative complete crossings, a different weighting using only $E_j<20$. For the smaller path D (19) at $C=24$ remains valid with either convention in (4). Indeed the coefficient in (4) changes the old negligible bound by a factor below $1.04$ and the total exceptional allowance there was $.001w$ against $<.000197w$ plus the configuration error. More explicitly, at a first hit either

* the labels with $E_j(b)\le24$ in D (9)–(11), using weights $z_j(b)/X(b)$ and their original windows, give $\int^\circ H_a^\circ>4.89w p_*$, with $p_*$ the selected terminal probability, or
* $U_{24}(b)-U_{24}(a)>.01835$.

The first arm forces bias $>.188$ with weight $n\Lambda_a$ because $n\Lambda_a\le26.001p_*$. The second forces (18) on the stopped moving cap. These two arms use one common $\mathcal G$ and one $\mathcal T$, with the full smaller path width. No $\mathcal T$ is enlarged at an intermediate stopping time. Alternatively (19) is forced independently. Bound (7), the two smaller alternatives, and (19) are **necessary readings conditional on a hit**, with the hypotheses stated separately above. No existence of a crossing is asserted.

The remaining physical obstruction is visible already in (15). The angular charge is measured against the whole background with both conditional normalizers. The $L^1$ bound (16) alone gives $38400n^4 w$ for its signed integral. The spacetime estimate [D (12)](WILSON_DIAGONAL_FLUX_ON_THE_CROSSING_STRIP_20261227_0CFB29_6F42.md#L211) gives order $n^2\sqrt w$ for the fixed cap. It need not even give that estimate for a smaller power, because the thermal comparison would require a sum with power $2k-n$. The pre-hit calculation above instead charges the complementary angular weight and subtracts the actual $\mathscr M$. To close the high arm one needs to control the **excess** in (18), for example by proving its integral at most $.085 w$ on the stated stopped paths. In per-site units the open upper test is
$$
 -\int^\circ_{[a,d_0]}\mathbb E[1_{\mathcal G}
     (G_*-\mathbb E[G_*\mid\mathcal G])(\bar Y-\mathbb E[\bar Y\mid\mathcal G])]\,dt
 \ \le\ \frac{.085w+2\int^\circ_{[a,d_0]}\mathscr M\,dt}{8s^4} .
$$
The compensation $2\mathscr M$ has not been proved to pay the signed excess. Likewise the sign of the isolated outward energy does not control its sum with the vacuum-subtracted slice shift. These are physical estimates on an actual Wilson law.

### Time marks and radial comparisons

For the temporal derivative alone [K (4)](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L90) discards labels $\ell>\lceil6\log n\rceil$ at omitted kernel price $120n^{-6}T_0$ in absolute value. The sign of the full spherical energy is used before that operation. On the bands of (6) and (11) its cost per unit coupling in the normalized integrals is at most $360n^{-5}$, by $n|D_j-D_j^L|\le120n^{-5}(1+\rho_j^{-1})$ and the weights there. For (15) first pair the omitted kernel against the positive kernel $T_0^{p-1}$. The resulting trace costs at most $120n^{-6}(1+X_p)$, before removing the vacuum diagonal and the derivative of the top normalization. Those two cost at most $120n^{-6}(1+X_p)$ together. After weighting, subtracting the excluded modes costs at most $120n^{-6}\cdot95(1+e^{33/n})$. Thus a conservative bound on the instantaneous error is $120\cdot400 n^{-5}$ after multiplication by $n$. These are comparisons to uncut derivatives. Add the appropriate hard price above when using a cut version. No division by a tiny ratio occurs in the high trace estimate.

The short rectangular radial masks remain the two retained parities of positive-link-base collars $(s_0+2j,s_0+2j+2]$, $1\le s_0\le N/16$, updating their complements. For $C_0=P_{s_0}Q_{s_0}P_{s_0}$, $d_1=\lfloor(N/4-s_0-2)/4\rfloor$ and $k_0=\lfloor d_1^2/(8\log N)\rfloor$, the earlier vector remains
$$
 -12\Pi\,1_{(0,8\log N/k_0)}(1-C_0)\ C_0^{k_0} S_{s_0}^{<},
 \qquad 1\le j<J_N=\lceil(8/5)\log N\rceil
$$
in its predictor labels, $\Pi$ last. The [vacuum-column correction and local comparison](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L78) use the distinct vacuum transition $T_0^{N/2}(x,y)\Omega(y)/\Omega(x)$ at $\lceil12\log N\rceil$, keeping the two parts of $\{\mu>N^8\Omega^2\}$ and its complement until cancellation. The cost before integration is $12[4N^{-8}+N^{-8}+6\cdot10^{12}(1+t)^8e^{19.34t-5J_N}/(J_N+1)^3]$ and the integrated $N^4$ cost is below $.00000278$, within the old $.019996$ to $.020000$ allowance. These are separate angular units. Neither $\mathscr T$ nor the moving polynomial acts as that collar update. The [parallel collar calculation](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L16) uses the $1/1000$ to $1/80$ strip. It is not an estimate for (7) or (18).

### Common base and physical order

The side-two estimate at $.32957$ is $A(t_{-1},2)\le.1549$ from the centered $.0804$ calculation in [#2882, lines 1539–1546](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1539) and [#2851, lines 130–173](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L130). By [#2850, lines 872–905](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L872), $(32/5)A$ squares on doubling under $.155$, and $.10$ strict takes the doubled side to $\le.035$. Since $(124/125)^{64}<.64$ this initializes $M/4$ and $M/2$ at the stated bases.

At every rung start with $A(t_{i-1},s)<.10$ and $A(t_{i-1},s/2)\le.28$. Exclude a first smaller hit by the estimates above, giving smaller control on the whole step. The larger size starts at most $.035$ and a first hit of $.10$ forces a complete strip from the last visit to $.035$. Excluding (7) precludes that hit. Alternatively the general rank bound on this strip would contradict [D (6)](WILSON_DIAGONAL_FLUX_ON_THE_CROSSING_STRIP_20261227_0CFB29_6F42.md#L118). The resulting larger and smaller successes are precisely the two premises at the next rung. This is a conditional induction on one $M$. A whole-step $.4$ rank mean is neither used nor inferred.

If closed it gives $A(t_i,4N)\le(32/5)(.035)^2=49/6250<1/80$ for [#1501, lines 125–141 and 199–208](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125), base $4M$, intercept $2c_0$, zero correction. With length $4\ell$ the spacing remains $a_i=\ell/N$. At fixed $i$, spatial sides $2L$ with $L=2^j(2N)$ have $A(t_i,L)\le(5/32)(28/125)^{2^j}$. Since $X\le e^A-1\le2A$ there, $\rho_1^L\le(28/125)^{2^j}$. Hence every integer power on the gauge-invariant vacuum complement is bounded by $\exp[-a_i k\log(125/28)/(2\ell)]$.

To use this implication, first extract the vacuum by sending the temporal period to infinity at fixed cutoff, side and separation, using the simple top and trace tail. Next pass to compatible infinite spatial volumes at fixed cutoff. Finally let $i\to\infty$ at times $\lfloor t_{\rm phys}/a_i\rfloor$. A diagonal limit needs its own controls. Require convergence of Gram forms, normalized vacuum overlaps and positive-time matrix elements on finite sums from a dense gauge-invariant generating family, vacuum identification, a strongly continuous self-adjoint positive time semigroup, and nonzero centered field survival. The spectral theorem and density would then give vacuum uniqueness and gap at least $\log(125/28)/(2\ell)$. OS positivity, regularity, locality, continuation, covariance, field normalization and nontriviality remain separate. See [#781, lines 122–170](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean#L122) and [#2908, lines 1375–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1375) for actual input hypotheses.

## 8. Evidence

The starting paper is e279dd8269. I inspected the tree through 6c58412c27. The [#2918 source, lines 762–885](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L762) and its [module report](../LEAN/aperanton/Probes/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D/Verification.txt) concern the cube projection and its signed histories. [#2926, lines 809–825](../LEAN/aperanton/Aperanton/AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D.lean#L809) requires a local energy saving and oscillation control of a positive tilt. Neither is supplied for the signed innovation or high charge here. The older 540-second request expired before Lean began. This paper has no isolated kernel check or registered root. I observed other builds and did not start a competing compiler.

The [arithmetic checker](../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/swi6f42/WilsonCapTransportArithmetic_E279DD_6F42.cjs) performs 39 outward integer interval comparisons and 12 tighter negative controls. It uses 32-place scaling, integer square root where needed, degree 99 for the reduced odd logarithm series, and degree 24 after division by 128 for exponentials followed by seven squarings. For $|x|<30$ the exponential remainder before squaring is below $10^{-32}$, and the reduced logarithm tail at argument at most $1/3$ is below the same unit. These checks test the numerical margins only. The Wilson bias and excess estimates remain open.
