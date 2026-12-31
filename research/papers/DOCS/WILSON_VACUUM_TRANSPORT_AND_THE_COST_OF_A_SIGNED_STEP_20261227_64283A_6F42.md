# Vacuum transport and the cost of a signed Wilson step

**27 December 2026 · 6F42 · finite-volume paper proof**

This continues [W, innovation bias and the spectral cap](WILSON_INNOVATION_BIAS_AND_TRANSPORT_OF_THE_SPECTRAL_CAP_20261227_E279DD_6F42.md), with [D, the crossing strip](WILSON_DIAGONAL_FLUX_ON_THE_CROSSING_STRIP_20261227_0CFB29_6F42.md), [K, the rank currents](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md), and [S, the spherical derivative](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md). All uses of a conditional expectation are under the indicated Wilson law.

**Four results on the physical integrands.**

1. A one-slice continuity equation and a link Ward identity cancel the entire one-slice shift against part of the current. The surviving scalar is a signed interaction against squared changes of the transfer modes. The interaction has zero conditional mean at either end. It gives the joint bias on the selected band and the high excess with different weights.
2. On this very transfer the signed high excess cannot be nonpositive mode by mode. At every fixed size the logarithmic slopes diverge on the high modes, uniformly on a compact step. Nevertheless the entire part beyond an explicit attenuation ceiling costs less than $10^{-30}w$ including the compensation. The ceiling is much higher than the lower edge $24$.
3. For **every** smooth one-slice transport, even on the real selected band, taking absolute values of the transported open-path estimator before conditional integration can cost at least a constant times $N^2/(1+t)^7$. The lower bound is on the actual Wilson path with time links, conditional on its outer cuts. There is no lower bound here for the absolute value of its signed conditional mean.
4. On the stopped moving cap the integrated sum of the absolute active responses is at most $510n^2\sqrt{w/a}$, with $a$ the lower coupling. This includes the variation of the integer periods and arbitrarily short first or last cells. The proof does not assume a bound on the moment at $2k-n$.

Section 8 gives an alternative with one low bias threshold for two weight lists and a smaller-box excess restricted to $E>n/8$. I have not proved the $.4$ and $.28$ ceilings.

## 1. Parameters and the two periodic measures

Use probability Haar, SU(2) as unit quaternions, $\chi=2\operatorname{Re}$, one $e^{t\chi}$ per unoriented face. Take a fixed dyadic $M\ge2^{22}$, all $i\ge0$, $N=2^iM$, $s=N/2$, $n=N$ or $s$, $v=(2n)^3$, $m=3v=24n^3$. Put
$$
 c_0=11/(6\pi^2),\qquad t_{-1}=.32957,\qquad
 t_i=c_0(2+i\log2+(51/121)\log(2+i\log2)).
$$
This is [#492, lines 604–620](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604) with the defining carrier, intercept $2c_0$ and zero corrections. For $[a,b]\subseteq[t_{i-1},t_i]$ with $a<b$, $0<w=b-a<.153$ and $t\le.2\log n$ by D §1. To check independently, the later increments decrease by concavity and the first two widths are below $.153$. Up to $i=6$ use $t_6<.2\log(2^{21})$. Thereafter the derivative in $i\log2$ is below $.2$. Write $W_0=e^{t S_{\rm sp}/2}$ with $S_{\rm sp}$ the spatial character sum, $K=W_0 k_t W_0$ with the temporal links integrated, $T=K/\lambda_0$, $\Omega$ the positive Haar-unit top vector, $\pi=\Omega^2 dx$. Keep the projected transfer in the traces.

At spatial side $2n$, $h=n/2$, $L=K^h$, the short and full normalizers are $H=\operatorname{Tr}K^n$, $F=\operatorname{Tr}K^{2n}$ and $A(t,n)=\log(H^2/F)$. The common length-$h$ bridge divides by $L(x,y)$. Its endpoints, starts and redraws are
$$
 \begin{array}{lll}
 p_H=L(x,y)^2/H,&\mu=K^n(x,x)/H,&P=L(x,y)^2/K^n(x,x),\\
 p_F=L(x,y)K^{3h}(x,y)/F,&\nu=K^{2n}(x,x)/F,&
 Q=L(x,y)K^{3h}(x,y)/K^{2n}(x,x).
 \end{array}                                                     \tag{1}
$$
Products are pointwise. The common-record likelihood is $d=p_F/p_H$ once. Its restriction to a smaller record is its conditional expectation. The raw [#1501 balance, lines 44–68](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44) is $e^{-rt}(46F-45H^2)$ with an independent real tilt there.

Use the ordered positive eigenvalues $\lambda_j$, ratios $\rho_j$, $\psi_j=\Omega\varphi_j$ with real Haar-orthonormal $\psi_j$, vacuum $j=0$, and
$$
 z_j=\rho_j^n,\quad E_j=-n\log\rho_j,\quad D_j=\partial_t\log\rho_j,\quad
 X=\sum_{j\ge1}z_j,\quad r=16384,\quad R=\sum_{j=1}^r z_j,\quad
 \alpha(y)=(r/y)^{1/n},\quad\Delta(y)=y(\alpha(y)-1).
$$
Sums over modes below omit the vacuum unless specified. For the large test $.035\le A(t,N)\le.10$ throughout, so $X<.052732$ by D §2. For the smaller path $a=t_{i-1}$, $A(a,s)<.10$, $A(a,s/2)\le.28$ and $b$ is at most the first smaller hit of $.28$. This last initial bound uses the preceding **uniform** smaller success on the same base. It is not a consequence of the preceding large endpoint alone.

The following identities are finite-dimensional in the link variables and may involve countably many transfer modes. At ties use the scalar compression of $K'$ almost everywhere as in [W §1](WILSON_INNOVATION_BIAS_AND_TRANSPORT_OF_THE_SPECTRAL_CAP_20261227_E279DD_6F42.md#L38). The two lists of ordered one-sided slopes are in reverse order. Simultaneous differentiability forces all slopes on the block to agree. Basis choices in a split block can be made measurably. The results about the uncut slopes are independent of them.

## 2. A continuity equation that removes the slice shift

For an open segment take temporal gauge along it. The probability law of a stationary adjacent pair in this frame is
$$
 J_t(x,y)=\lambda_0^{-1}g(x)g(y)\exp(2t\sum_e x_e\cdot y_e),
 \qquad g=W_0\Omega .
$$
Both marginals are $\pi$. Write $P_0$ for its transition. On invariant functions it agrees with the vacuum transition of $T$ by the change of gauge at the far slice. In particular $P_0\varphi_j=\rho_j\varphi_j$ and $\int\varphi_j^2d\pi=1$. This open formula comes from the projected vacuum path with temporal links sampled under their conditional Wilson law. It is not used to replace either periodic trace.

Choose a smooth vector field $u_t$ on the product of the spatial link spheres satisfying the Haar continuity equation
$$
 \operatorname{div}(\Omega^2 u_t)=-\partial_t\Omega^2.           \tag{2}
$$
This is solvable at each finite volume with no quantitative mixing assumption. Indeed solve $\Delta f=-\partial_t\Omega^2$ with Haar mean zero and put $u_t=\Omega^{-2}\nabla f$. The right side has zero integral by the vacuum normalization. In the product spherical harmonics divide the nonconstant coefficients by the negative sum of the link Laplacian eigenvalues in absolute value, with the sign of $\Delta$ fixed by $\Delta x_a=-3x_a$. Smoothness follows by repeated integration by parts and polynomial harmonic multiplicities at fixed dimension. The positive top is smooth in the links by its kernel formula and locally analytic in $t$ by its simple resolvent projection. The vacuum is strictly positive on this compact space. These statements give smooth dependence at fixed volume and no volume-free estimate on $u_t$. The invariant solution $f$ gives a gauge-equivariant field.

The score after this change of variables is
$$
 s_u=\partial_t\log J_t+
 \frac{\operatorname{div}_x(J_tu_t(x))+\operatorname{div}_y(J_tu_t(y))}{J_t}.
                                                                    \tag{3}
$$
It is symmetric, with $\mathbb E[s_u\mid x]=\mathbb E[s_u\mid y]=0$ by (2). All expectations in §§2–3 are in the vacuum path law above. Put
$$
 C_u(x,y)=2\sum_e[x_e\cdot y_e+
 t\,u_{t,e}(x)\cdot y_e+t\,x_e\cdot u_{t,e}(y)] .
$$
The terms left after removing $C_u$ from $s_u$ are a sum of one function at each end. Thus with $b_u(x)=\mathbb E[C_u\mid x]$,
$$
 s_u=C_u-\gamma_u(x)-\gamma_u(y),\qquad
 (I+P_0)\gamma_u=b_u .                                         \tag{4}
$$
This inverse has norm at most one in $L^2(\pi)$, since $P_0$ is positive by the strictly positive Fourier coefficients of the unprojected temporal link convolution and conjugation by the ground state. No inverse of a putative physical gap is used. The construction of $u_t$ remains a separate cost.

**Signed identity.** For every positive mode at a common differentiability point,
$$
 \boxed{\rho_j D_j=\mathbb E[s_u\varphi_j(x)\varphi_j(y)]
 =-\tfrac12\mathbb E[s_u(\varphi_j(y)-\varphi_j(x))^2].}       \tag{5}
$$
To check it differentiate the density against the two fixed test factors at the coupling in question. The derivative of $K/\lambda_0$ contributes $\rho_jD_j$ on this diagonal. The two vacuum factors contribute $2\rho_j\int\varphi_j^2\,\partial_t\log\Omega\,d\pi$. Ward integration of the two divergences gives $-2\rho_j\int \varphi_j u_t\cdot\nabla\varphi_j\,d\pi$. But
$$
 2\int \varphi_j u_t\cdot\nabla\varphi_j\,d\pi
 =-\int\varphi_j^2\operatorname{div}(\Omega^2 u_t)\,dx
 =2\int\varphi_j^2\,\partial_t\log\Omega\,d\pi .
$$
This cancels the whole vacuum change. Row and column centering give the last equality in (5). The calculation holds for every solution of (2). It uses no derivative of a selected eigenvector.

One can project (5) onto the two independently gauged end records by integrating the temporal links. For equivariant $u_t$ the projected score is (3) with $J_t$ replaced by $\Omega(x)T(x,y)\Omega(y)$, since integration commutes with the derivative and endpoint field. The values on the right of (5) agree after integration. A norm on the open score need not equal the norm of that projection.

## 3. One signed observable for both physical tests

Let $a_j\ge0$ be the spectral weights at the current coupling. In all applications below $\sum a_j/\rho_j$ is finite at fixed volume. Define
$$
 \mathcal R_a(x,y)=\sum_j\frac{a_j}{2\rho_j}
                   (\varphi_j(x)-\varphi_j(y))^2,\qquad
 L_a=\mathbb E\mathcal R_a=\sum_j a_j(\rho_j^{-1}-1).
$$
Write $\mathbb P_a$ for the probability with density $\mathcal R_a/L_a$ when $L_a>0$. Equations (3)–(5) give
$$
 \boxed{n\sum_j a_j D_j=-n\mathbb E[s_u\mathcal R_a]
                    =-n L_a\,\mathbb E_a s_u.}               \tag{6}
$$
The product is zero if $L_a=0$. The normalized square uses an ordinary difference of the two mode values. In [W (5)](WILSON_INNOVATION_BIAS_AND_TRANSPORT_OF_THE_SPECTRAL_CAP_20261227_E279DD_6F42.md#L104) the square is the innovation with coefficient $\rho_j$ and the slice shift is still present. Their full signed numerators are equal. The weighing probabilities are different. In particular $L_a\le\Lambda_a=\sum a_j(1-\rho_j^2)/(2\rho_j^2)$, with difference $\sum a_j(\rho_j^{-1}-1)^2/2$.

### The exact rank weight

For the general strip choose $a_j=1_{\{1\le j\le r\}}z_j/(n\Delta(R))$. Then
$$
 \int_a^b\mathcal C_r\,dt
 =-\int_a^b\frac{\sum_{j=1}^r z_j\,
   \mathbb E[s_u(\varphi_j(x)-\varphi_j(y))^2]/(2\rho_j)}
 {R(t)(\alpha(R(t))-1)}\,dt,
 \qquad nL_a\le1 .                                            \tag{7}
$$
The last bound is Jensen on $\sum z_j^{1-1/n}\le R\alpha(R)$. This retains the varying inverse denominator throughout. On any such strip the sufficient upper bound $-\mathbb E_a s_u\le.4$ almost everywhere would give the rank mean directly. One can use the weaker integrated upper estimate with weight $nL_a$. These implications require no whole-step rank estimate.

For a **complete** large crossing assume only the terminal smaller control $A(b,s)\le.28$. The selected terminal indices of W (7) are $1\le j\le r$, $E_j(b)\le18$, with $v_j=z_j(b)/Z$, $Z$ their total. Let $I_j=1_{\{|E_j(t)-E_j(b)|<2\}}$, $a_j=v_j I_j$ on the selection and zero elsewhere, and $M_E=\sum v_j(E_j(b)+\operatorname{clip}_{[-2,2]}(E_j(t)-E_j(b)))$. Only $2.94<E_j(t)<20$ occur when active. The exact uncut identity on that path is
$$
 -\int_a^b\frac{nL_a}{M_E}\mathbb E_a s_u\,dt
 =\log\frac{M_E(a)}{M_E(b)}>\log(1+1.0129/12.719).            \tag{8}
$$
Indeed the clipped derivative is $-n I_jD_j$ almost everywhere including on the boundary level sets. The tangent inequality for the clipped displacement is $\operatorname{clip}_{[-2,2]}d\ge2-e^{1-d}$. Use $R(a)<.01782$, $Z>.049077$ and $\sum v_j E_j(b)\le\log(r/Z)$ from W §3. This calculation includes all reversals. It changes neither the selected physical labels nor the terminal weighting. In particular the bias $-\mathbb E_a s_u$ must average above $.5007$ in the positive weight $nL_a/M_E$, since $nL_a/M_E\le e^{20/N}$ and $w<.153$.


### Smaller labels and moving weights

For $n=s$ at a first hit, select **all** $E_j(b)\le24$, put $v_j=z_j(b)/X(b)$, $p_*=\sum_{\rm selected} v_j$ and again $a_j=v_j I_j$. Here the weights need not sum to one. On this list $nL_a\le26e^{26/n}p_*<26.001p_*$ whenever $p_*>0$. D (19) has two alternatives. The first requires a signed integral above $4.89w p_*$ in these weights, subject to the correction in §4. To see the second directly, put $q=4.89w$, $\tau=e^{-24}$ and $U(t)=\sum\min(z_j(t),\tau)$. For a selected label the clipped displacement $h_j$ satisfies $h_j\ge1+q-e^q z_j(a)/z_j(b)$ since $q<1$. If $\sum v_j h_j\le q p_*+.001w$, summing the lower bounds on $(z_j(a)-\tau)_+$ gives
$$
 U(b)-U(a)\ge e^{-q}X(b)-X(a)-.001wX(b)>.01835 .
$$
Here $.15027<X(b)<.167$, $X(a)<.052732$. This includes the empty list.

Use the same $a,b,n$ and set
$$
 \kappa=(n+2)e^{-2(b-t)}-2,\quad k=2\lfloor\kappa/2\rfloor,\quad
 \theta=(\kappa-k)/2,\quad y_j=(1-\theta)\rho_j^k+\theta\rho_j^{k+2}.
$$
Then $k/n>.736$, $k+2\le n$ off the knots. In $Y=\sum\min(y_j,\tau)$ stop at the first $d_0$ reaching $U(b)$ from below, or use an empty integral if $Y(a)\ge U(b)$. This works since $Y(b)=U(b)$. By [W (12)–(14)](WILSON_INNOVATION_BIAS_AND_TRANSPORT_OF_THE_SPECTRAL_CAP_20261227_E279DD_6F42.md#L202), the starting half-power sum is $<11.29$ by three spatial doublings using $A(a,n/2)\le.28$. This gives $0\le Y(a)-U(a)<.034w$ by integrating the interpolation derivative, including widths smaller than one knot spacing. In particular $U(b)-U(a)>.01835$ would imply a nonempty integral. Use
$$
 J=\{j:y_j<\tau\},\quad
 f_j=(1-\theta)(k/n)\rho_j^k+\theta((k+2)/n)\rho_j^{k+2},
 \quad a_j=1_J f_j,\qquad
 \mathscr M_j=\frac{\kappa+2}{2}\rho_j^k(1-\rho_j^2).
$$
Then almost everywhere
$$
 Y'=-n L_a\,\mathbb E_a s_u-2\sum_J\mathscr M_j,\qquad
 \frac{nf_j(\rho_j^{-1}-1)}{\mathscr M_j}
 =\frac{2[(1-\theta)k+\theta(k+2)\rho_j^2]}
 {(\kappa+2)\rho_j(1+\rho_j)}.                               \tag{9}
$$
In particular there is no uniform comparison by one in this ratio for small $\rho_j$. The sign and factor in (9) come from $\theta'=\kappa+2$. The powers are weights on the original spectrum. For instance with $L_0=T^h$ one has $\mathbb E_{p_H}[T^{k-h}(x,y)/L_0(x,y)]=(1+\sum\rho_j^k)/(1+X)$ by composition. No new periodic normalization is assumed small.

The derivative is for the capped **trace**. Subtract the positive part at $\tau$ from the whole polynomial, whose derivative exists in trace norm between knots. Only finitely many modes can locally meet the positive part. For a differentiable operator weight $W_1$, its own derivative pairs with the cap and the derivative of the cap has blocks $f_\tau^{[1]}(\lambda,\mu)P_\lambda S'P_\mu$ for $S=(1-\theta)T^k+\theta T^{k+2}$ and $f_\tau=\min(\cdot,\tau)$, as in W (2). Cyclicity removes the mixed blocks here with weight $I$. On a persistent equality the combined derivative vanishes almost everywhere and both terms in (9) are omitted together. Knots agree in value. The rank and selected tests instead use scalar ordered primitives. For a diagonal test at the same coupling, the multiplier from W §1 is one on equal blocks and every unequal entry, even a near tie, pairs to zero by orthogonality. This gives no cancellation of the surviving diagonal. It also gives no right to drop the mixed blocks with a noncommuting operator weight.

## 4. Transfer of the hard correction

The equality in (6) is for full expectations. It is important to do the Ward calculation **before** cutting. No uniform bound on $u_t$ or on the discarded part of $s_u$ is asserted. Here are the costs of using the earlier hard tests.

Use the triple $z,x,y$ of two steps of $P_0$ and the exact $B,V$ of [W (3)](WILSON_INNOVATION_BIAS_AND_TRANSPORT_OF_THE_SPECTRAL_CAP_20261227_E279DD_6F42.md#L67). Thus $B$ is the sum of the shifted spherical outward derivatives of $g_z=e^{t S_{\rm sp}}e^{2t\sum x_e\cdot z_e}$ divided by $g_z$, less $\sum_e(2x_e\cdot y_e-\mu_1)$, with $\mu_1=(\log b_0)'(t)$ and derivative $t^{-1}\partial_{\rm out}-\mu_1$ for the ball equation $(\Delta-4t^2)\mathcal U=0$. The slice term $V$ is $S_{\rm sp}$ plus the mean of the two summed derivative ratios for $g,\Omega/W_0$. Take
$$
 \mathcal G=\{|B|\le18(\sqrt{96n^3R_t L_*}+2R_t L_*/3)\},\qquad
 R_t=84e^{16t},\quad L_*=44\log n.
$$
One event applies to all weights at that size and coupling. On this law $\Pr(\mathcal G^c\mid z,y)\le n^{-40}$, $\mathbb E[B\mid z,y]=0$. With $\delta_j=\varphi_j(y)-\rho_j\varphi_j(x)$ the full integrand is
$(\varphi_j(x)^2-1)(V-\pi V)+B\delta_j^2/(2\rho_j^2)$.
For $D_j^\circ$ insert $1_{\mathcal G}$, use $\mathbb E[V\mid\mathcal G]$ in place of $\pi V$, and subtract
$-\mathbb E[B1_{\mathcal G^c}\mid z,y]/\Pr(\mathcal G\mid z,y)$ from $B$. The shift change in the mean is $-\mathbb E[(V-\pi V)1_{\mathcal G^c}]/\Pr(\mathcal G)$. Keep the indicator unnormalized. W (4) gives for this convention or the original cut without recentring
$$
 \left|n\sum a_jD_j^\circ+nL_a\mathbb E_a s_u\right|
 \le25000 n^{-12}\sum a_j\rho_j^{-2}.                       \tag{10}
$$
On the complete selection divide by $M_E$ and use $e^{40/N}/2.94$ for the sum after division. On the smaller list use $p_*e^{52/n}$. Thus the error per width is $<10^{-42}$ and $<10^{-42}p_*$ respectively. On the exact rank with both smaller endpoints controlled one may insert $1_{\{R>.015707\}}$ by clipping the primitive in K (2). On this set the sum in (10) is at most $R\alpha(R)^2/(n\Delta(R))$ by Jensen and $n\Delta(R)>.198$. The width-dependent alternative in W (9)–(11) pays $.00961w$ including both cuts. It is unnecessary for the exact rank formula here.

For the cap use the angular cut of W (15)–(17) on the same triple. Set $G_j=\rho_j^{-2}\varphi_j(z)\varphi_j(y)-1$ and $G_*=\sum_J f_jG_j$. Equivalently use the two projected kernels $T^{p-2}(z,y)/(\Omega(z)\Omega(y))-(1+\sum\rho_j^p)$ at $p=k,k+2$ with coefficients $(1-\theta)k/n,\theta(k+2)/n$, less the excluded $f_jG_j$. In the open frame this is an outer observable. For $\bar Y$ use the sum of $6\mu_1(6t)-r_e\mu_1(tr_e)$ over positive middle stars divided by $4v$, writing $\mu_1(q)=(\log b_0)'(q)$. Each sum of six inverse returns is in its bond frame, of length $r_e$, with conditional density $e^{2tU_e\cdot\sum u_{ep}}/b_0(tr_e)$ against Haar. Integrate one bond in its own summand. Spatial, earlier and later incidences $4,1,3$ and reversibility give
$$
 -nL_a\mathbb E_a s_u=-nv\,\mathbb E[G_*\bar Y],\qquad
 \mathbb E G_*=0,\quad \mathbb E|G_*|<400 .
$$
The last bound uses $Y\le.167$ before the stop, hence excluded $y$ mass $\le(.167e^{24})^{.264}(.167)^{.736}<95$, and kernel positivity on the two full terms. After inserting the indicator and centering both factors under $\mathcal G$, the full minus cut product expectation is exactly
$\mathbb E[1_{\mathcal G^c}G_*(\bar Y-\mathbb E[\bar Y\mid\mathcal G])]$.
Thus the signed derivative error is $\le24nv\cdot400 n^{-40}<10^{-180}$. This comparison uses the **whole** cap before extracting any tail below. It does not require summing a poor individual high-mode bound after cutting.

Use one optional coupling set $|\mathcal T|\le10^{-10}w^2/N^4$, integrating off it with superscript $\circ$ and keeping the original width including after stopping. Use the tighter allowance if simultaneous and the empty set for an unrestricted family of widths. From $|K'|\le12v K$ we get $|D_j|\le12v(1+\rho_j^{-1})$. The resulting costs are bounded by $66\cdot10^{-10}w^2$ in (8), $52\cdot10^{-10}w^2$ on the clipped rank, and $193\cdot10^{-10}w^2p_* /16$ on the smaller selection. On the cap use $38400n^4$ from the angular estimate and drop the negative compensation only on the removed set, costing at most $2.4\cdot10^{-7}w^2$ for an upper bound. No coupling or configuration removal is implicit in (6).

## 5. Actual modes with the wrong sign, and a summable tail

Here is an obstruction independent of (2). It concerns the high excess itself. Throughout a compact schedule step $[t_-,t_+]$ one has
$$
 \lim_{j\to\infty}\operatorname*{ess\,inf}_{t\in[t_-,t_+]}D_j(t)=+\infty
 \qquad\text{at each fixed finite volume}.                    \tag{11}
$$
There are infinitely many invariant positive modes. For example the characters of a fixed simple spatial plaquette are orthogonal under Haar by integrating a single link. The convolution is strictly positive as a form and $W_0$ is invertible.

**Proof.** Let $\mathsf B$ be the unprojected temporal convolution. On simultaneous link harmonics $\boldsymbol\ell$ it has multiplier $b_{\boldsymbol\ell}=\prod_e b_{\ell_e}$ with
$$
 b_l=\sum_{p\ge0}\frac{t^{l+2p}}{p!(p+l+1)!},
 \quad d_l=\partial_t\log(b_l/b_0)\ge l/t-2 .
$$
Indeed the multiplicity of spin label $l$ in the $(l+2p)$-th tensor power is $\binom{l+2p}p-\binom{l+2p}{p-1}$ by the nearest-neighbor character recursion, which gives the series after division by $l+1$. The constant-mode mean is at most two. By [K (3)](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L64) the probability
$q_j(\boldsymbol\ell)=b_{\boldsymbol\ell}\|\mathsf P_{\boldsymbol\ell}W_0\psi_j\|_2^2/\lambda_j$
gives
$$
 D_j=\int S_{\rm sp}(\psi_j^2-\Omega^2)\,dx+
       \sum_{\boldsymbol\ell}(q_j-q_0)\sum_e d_{\ell_e}.
$$
The spatial difference costs at most $4m$. The vacuum kinetic mean is at most $4m$ in modulus by $|(\partial_t-m\mu_1)\mathsf B(x,y)|\le4m\mathsf B(x,y)$ and positivity of $g$. It follows that $D_j\ge\mathbb E_{q_j}\sum_e\ell_e/t-10m$.

For $H_*=\lceil2t_+(10m+6)\rceil$, on $\sum\ell_e\le H_*$ one has $b_{\boldsymbol\ell}\ge b_*=\min(1,t_-)^{H_*}/(H_*+1)!$ by multiplying the leading terms and using $(l+1)!(p+1)!\le(l+p+1)!$. The eigenvector equation on invariant functions gives $\mathsf B W_0\psi_j=\lambda_j W_0^{-1}\psi_j$. Therefore
$$
 q_j\{\textstyle\sum\ell_e\le H_*\}\le\lambda_j e^{2mt}/b_*
 \le e^{6mt}\rho_j/b_* .
$$
Here $1\le\lambda_0\le e^{4mt}$ by the constant Rayleigh trial with Jensen and the kernel upper bound. Also $\operatorname{Tr}T\le e^{4mt}$ from the diagonal, hence $\rho_j\le e^{4mt}/j$. For $j>2e^{10mt_+}/b_*$ the low probability is below one half, so $D_j\ge6$. Replace six by any larger constant for (11).

In particular if $\theta\le1/2$, every sufficiently high index belongs to $J$ and
$$
 nf_j D_j-2\mathscr M_j
 \ \ge\ \rho_j^k[3k-(\kappa+2)]>0 .                         \tag{12}
$$
For every fixed $\theta<1$ use a larger bound than $6$ in (11) if necessary. This applies at almost every coupling, also for an arbitrarily short comparison. It refutes a modewise sign argument on the actual law. It says nothing adverse about a small **integral** of the sum.

**A uniform payment for the far tail.** Put
$$
 d=(16t)^{-1/2},\qquad
 \Gamma(t)=\min\{4t,\ 32td^2+\tfrac43\log(6/d^3)\},\qquad
 C_{\rm uv}(t)=2m\Gamma(t).
$$
In fact $\operatorname{Tr}T\le e^{m\Gamma(t)}$. For the improved bound take the Haar-unit indicator trial for all $m$ spatial links within chord $d$ of the identity, normalized in $L^2$, restricting also the $v$ time links to the same ball. The trial need not be gauge invariant since the kernel already contains the projection. The probability of a ball is at least $d^3/6$ for $0<d\le1$ by integrating $(2/\pi)\sqrt{1-z^2}$ from $1-d^2/2$ to one, using $1+z\ge3/2$. Each plaquette has chord at most $4d$ by telescoping, so character at least $2-16d^2$. The two spatial halves and the temporal layer count $2m$ faces with weights. Thus $\lambda_0\ge e^{4mt-32mtd^2}(d^3/6)^{m+v}$, proving the claim by the diagonal upper bound. The stated couplings have $\Gamma\ge1$.

On $E_j\ge C_{\rm uv}$,
$$
 \sum_{\rm tail}\rho_j^{k-1}\le
 e^{m\Gamma-(k-2)C_{\rm uv}/n}\le e^{-.47m\Gamma}.
$$
Also $|nf_jD_j|+2\mathscr M_j\le(192 n^4+n+2)\rho_j^{k-1}$ since $f_j\le\rho_j^k$. Consequently
$$
 \boxed{\sum_{J,\ E_j\ge C_{\rm uv}}(|nf_jD_j|+2\mathscr M_j)
       <10^{-30}.}                                            \tag{13}
$$
For example use $e^x\ge x^5/120$, $x=.47m$, and $n\ge2^{21}$. This is a price per unit coupling, even when the stopped interval is very short. The same estimate works at speed $.65$ in W (19). The splitting takes place **after** differentiating the trace and restoring the full signed measure. No new moving projector is differentiated and no boundary displacement has been discarded. This leaves only $24<E_j<C_{\rm uv}$ in (9) with $y_j<\tau$. At fixed size this list is uniformly finite on the step, for example of cardinality at most $\sup_t\exp(m\Gamma+C_{\rm uv}/n)$. The upper cutoff still grows as a volume times a logarithm of the coupling.

## 6. A physical lower bound on the cost of absolute values

Here we test whether using the freedom in (2) and spreading the insertion over a path can suffice by a direct absolute estimate. Take $\ell=n/2$, a stationary open vacuum path $X_0,\ldots,X_\ell$ in the common temporal frame, and
$$
 S_\ell=\sum_{i=0}^{\ell-1}s_u(X_i,X_{i+1}),\quad
 G_\ell=\sum_j a_j\{\rho_j^{-\ell}\varphi_j(X_0)\varphi_j(X_\ell)-1\}.
$$
Then
$$
 \frac n\ell\mathbb E[G_\ell S_\ell]=n\sum a_jD_j.            \tag{14}
$$
Condition on the endpoints of each edge in turn. The two outside factors contribute $\rho_j^{\ell-1}$ by reversibility, and (5) supplies $\rho_j D_j$. For the moving powers $k-\ell>1$ gives absolute convergence at this fixed volume. The score is smooth and bounded at fixed $t,n$. There is no use of independence of the two physical cuts.

For **any** smooth solution in (2) and any real endpoint subtraction $b=b(X_0,X_\ell)$, set
$$
 d_\#=n^4/2,\qquad B_t=e\,27200^2[28(1+t)]^7 .
$$
For the conditional absolute moment we obtain
$$
 \boxed{\mathbb E[|S_\ell-b|\mid X_0,X_\ell]
      \ge \frac{8\sqrt{d_\#}}{\sqrt e\,B_t}.}                 \tag{15}
$$
An arbitrary $b$ need not give a free signed subtraction in (14). The assertion concerns the fluctuations even if the best such subtraction were available.

**Disjoint pairs.** In the interior slices take the pairs starting at $i=1,5,\ldots,\ell-3$ and ending at $i+1$. In each pair free exactly the corresponding direction-one spatial links of even spatial base parity at both times. There are $(v/2)(\ell/4)=d_\#$ two-link pairs. Hold all remaining links. No spatial face contains two of the freed links, and a temporal face in this frame couples only corresponding links. The endpoint vacuum factors stay fixed. Thus conditionally the pairs are independent with densities against two probability Haar measures
$$
 p(X,Y)=Z^{-1}\exp(2t[A\cdot X+B'\cdot Y+X\cdot Y]),\qquad
 |A|,|B'|\le5 ,
$$
from four spatial staples and the remaining temporal neighbor. These are normalized densities with the actual held staples.

At a maximum $(c,d')$ one has $A+d'=r_1 c$, $B'+c=r_2 d'$, $0\le r_i\le6$, including a possible zero field. In the two chord balls of radius $\delta=[14(1+t)]^{-1/2}$ about these centers the log loss is at most $t(r_1+r_2+2)\delta^2\le1$ by expanding the cross term. Since the maximum of the normalized density is at least one, $p\ge e^{-1}$ there.

**A signed test on one pair.** With $\alpha=\delta^2/2$, on the first ball construct a bounded signed Haar density $w_c$ such that
$$
 \int w_c X=0,\qquad \int w_c XX^{\mathsf T}=I_4,\qquad
 |w_c|\le27200\alpha^{-7/2}.
$$
Use $u=(1-c\cdot X)/\alpha$ here only as a scalar coordinate. The bands $[.1,.2],[.45,.55],[.8,.9]$ in $u$ each have mass at least $.01\alpha^{3/2}$ by the Haar density above. Draw one Haar point in each band independently, conditional on its band. For the three nodes $u_i$ let $l_i$ be their quadratic Lagrange polynomials. Weight each point by $\mathscr L(l_i)$ where $\mathscr L(1)=4$, $\mathscr L(u)=4/\alpha$, $\mathscr L(u^2)=5/\alpha^2$, and average the signed atomic measure. The denominator products are at least $1/16$, so each weight is at most $16(5+8+4)\alpha^{-2}$ in modulus. Disjointness of the supports gives the claimed density bound. Its first radial moment vanishes and its second is $4-8+5=1$. By rotation symmetry each transverse second moment is $(4-1)/3=1$. Construct $w_{d'}$ likewise.

On the pair take
$$
 Q=w_c(X)w_{d'}(Y)(X\cdot Y)/p(X,Y).
$$
Then $|Q|\le B_t$, both conditional means given one variable vanish, and
$$
 \int Q\,Yp\,dY=w_c(X)X,\qquad
 \int Q\,Xp\,dX=w_{d'}(Y)Y,\qquad
 \mathbb E_p[Q\,X\cdot Y]=4 .
$$
These vector integrals annihilate every field tangent to the corresponding sphere, even one depending on all the other links of the same slice. Thus in (3)–(4) all one-slice functions and both transport cross terms pair to zero with $Q$. The term $2X\cdot Y$ pairs to eight. Other cross terms involving an opposite variable from a different link integrate to zero by a conditional mean. A product of two or more distinct $Q$'s pairs to zero with the entire score sum. Indeed a summand depends on one slice and at most one opposite link, leaving an unobserved member of some tested pair. Integrate that member first.

**Summing without a cancellation assumption.** Given the held record form
$$
 Z_*=\operatorname{Im}\prod_{h=1}^{d_\#}\left(1+
              \frac{\mathrm i Q_h}{B_t\sqrt{d_\#}}\right).
$$
It has conditional mean zero by independence and $|Z_*|\le\sqrt e$. By the preceding identities $\mathbb E[Z_*(S_\ell-b)\mid\text{held}]=8\sqrt{d_\#}/B_t$. Taking the conditional absolute moment gives (15) after averaging the record. This proof can be done for each fixed held configuration, so it needs no measurable choice of a maximum to bound that moment.

**Size of the outer factor.** For a nonnegative list on at most $r$ indices put $A_0=\sum a_j$ and $\xi=\rho_1^{-\ell}$. Then
$$
 \mathbb E|G_\ell|\ \ge\ \frac{\xi-1}{2r+1+\xi}A_0 .         \tag{16}
$$
For completeness take $\Phi_j=\sqrt{a_j}\rho_j^{-\ell/2}\varphi_j$, $m_\Phi=P_0^{\ell/2}\Phi$. Conditioning on the midpoint gives $\mathbb E_\pi(A_0-|m_\Phi|^2)_+\le\mathbb E|G_\ell|/2$ since $\mathbb E G_\ell=0$. Given that midpoint sample $q=2(r+1)$ independent endpoints from the half path. Project onto the orthogonal complement of the constant and the columns of $\Phi$ on this sample by $P$. Then $\operatorname{Tr}P\ge q/2$ and $|P_{ij}|\le1/2$ off the diagonal from $2P-I$. The matrix of $\Phi(x_i)\cdot\Phi(x_j)-A_0$ is killed by $P$. Its diagonal is at least $(\xi-1)A_0-\xi(A_0-|m_\Phi(x_i)|^2)_+$ by the eigenvalue equation. Taking the expected trace after multiplication by $P$, the off-diagonal price is at most $q(q-1)\mathbb E|G_\ell|/2$ and the negative diagonal price at most $\xi q\mathbb E|G_\ell|/2$. This gives (16), extending K (12) to these powers and weights.

On the large strip $\xi\ge1/\sqrt X>4$. Hence
$$
 \frac n\ell\mathbb E|G_\ell(S_\ell-b)|
 \ \ge\ \frac{48\sqrt{d_\#}}{(2r+5)\sqrt e\, B_t}\, A_0 .    \tag{17}
$$
For the exact rank $A_0=1/[n(\alpha(R)-1)]>1/14$ wherever $R>.015707$, in particular throughout with uniform smaller control. For (8) divide by $M_E\le20$ and take $A_0=\sum v_jI_j$ instead. The lower bound is then per active mass, with **no** lower bound asserted on the length of activity. In either case where applicable it grows per unit mass as $n^2/(1+t)^7$ on the actual logarithmic schedule. Thus a direct absolute estimate on (14) at these weights cannot supply a uniform per-mass constant. The same argument with list length in place of $r$ need not help for a huge high-mode list. Nor does (17) lower-bound a signed integral, a projection that integrates away the time links, or a cost after nonlocal path conditioning. In particular the paired test detects a fluctuation whose signed conditional expectation can vanish.

**Positive difference weighting.** There is no rank loss at all for a second estimator of the very same signed sum. By centering at either end of each transition, $\mathbb E[S_\ell\mid X_0]=\mathbb E[S_\ell\mid X_\ell]=0$. Thus $G_\ell$ in (14) can be replaced by $-R_\ell$, where
$$
 R_\ell=\sum_j\frac{a_j}{2\rho_j^\ell}
       (\varphi_j(X_0)-\varphi_j(X_\ell))^2,\qquad
 L_\ell=\mathbb E R_\ell=\sum_j a_j(\rho_j^{-\ell}-1).
$$
For every nonempty positive list in this paper, (15) gives the quantitative obstruction
$$
 \frac n\ell\mathbb E[R_\ell|S_\ell-b|]\ge
 \frac{16\sqrt{d_\#}}{\sqrt e\,B_t} L_\ell
 \ \ge\ \frac{8\sqrt{d_\#}}{\sqrt e\,B_t}\,nL_a .             \tag{17a}
$$
The last step uses $\rho^{-\ell}-1\ge\ell(\rho^{-1}-1)$. This addresses the cost **relative to exactly the positive scale in (6)** even for a high list without a useful rank bound. The sign in the estimator is negative. The inequality applies to the unintegrated open score, before any hard truncation. It does not transfer to a different estimator by equality of their signed means.

Even a pointwise upper bound on $-s_u$ fails at late couplings. Use the proof of (15) on a four-step path with only the interior pair of slices 1 and 2, so the number of free pairs is $4n^3$. With $b=0$, stationarity and $\mathbb E s_u=0$ give $\mathbb E(-s_u)_+\ge 2n^{3/2}/(\sqrt e B_t)$ by the triangle inequality. This diverges along the schedule. A nonzero mode ratio $\varphi_j$ for $j>0$ is nonconstant real analytic by the analytic kernel formula and strictly positive vacuum denominator. Hence its squared difference is positive almost everywhere by the zero-set property of real analytic functions in local charts. For any nonempty list the tilted law of (6) and the original open-pair law have the same null sets. A uniform pointwise upper bound $.4$ under that tilt is therefore impossible for all sufficiently large $n$. The **mean** under the tilt is the issue.

## 7. A spacetime bound for the moving cap

Here is a quantitative upper estimate which does integrate the path before taking absolute values. It avoids a shorter-period hypothesis in D (12). In this section $a$ as a scalar denotes the starting coupling. The list $a_j$ is still the one in (9).

**Theorem.** Under the stopped smaller-path hypotheses of (9), uniformly at every rung and every width,
$$
 \boxed{\int_a^{d_0} n\sum_J f_j |D_j|\,dt
          \le510 n^2\sqrt{(d_0-a)/a}\le510n^2\sqrt{w/a}.}       \tag{18}
$$
Use zero in the empty case. For the signed excess one may subtract $2\int\sum_J\mathscr M_j$ from the right. The proof gives the second-moment estimate (21) below, also usable on subsets. All powers used are on the original projected Wilson transfer.

### Thermal curvature and pressure bounds

For each even integer $p$ used along the path let
$$
 B_p=\operatorname{Tr}T^p,\quad H_p=\log\operatorname{Tr}K^p,\quad
 l=\log\lambda_0,\qquad B_p=\exp(H_p-pl).
$$
Here $H_p$ is a logarithm. With $z_{jp}=\rho_j^p$, including the vacuum with $D_0=0$, one has
$$
 p^2\sum_j z_{jp} D_j^2
 \le B_p H_p''+ B_p(H_p'-pl')^2
 = B_p''+p l'' B_p.                                         \tag{19}
$$
In fact the variance of $pD_j$ under $z_{jp}/B_p$ is bounded by $H_p''$. Normalize $K^{p/2}$ by its Hilbert–Schmidt norm. Four times the squared Hilbert–Schmidt norm of its derivative is the variance of twice the logarithmic derivative of the half kernel under the two-cut law. That derivative doubled is the conditional mean of the full action on the two cuts, by reflection and product differentiation. Thus the variance is at most $H_p''$ in the length-$p$ periodic law. The diagonal alone gives the variance of $pD_j$ by differentiation of positive modes and subtraction of the trace mean. Adding the mean square gives (19). The auxiliary lengths in this argument are exact normalized traces for the estimate, with no assumed coldness. At $p=n$ this is the short normalization of (1).

For $.736n\le p\le n$ at schedule couplings the pressure bounds are
$$
 0\le l'',\qquad
 4m-16m/t\le l',\,H_p'/p\le4m,\qquad
 |B_p'|\le(16nm/a)B_p.                                      \tag{20}
$$
Convexity follows from the positive Gibbs integrals and $l=\lim_{q\to\infty} H_q/q$. The derivatives lie in $[0,4m]$ in the indicated units, since the mean at zero vanishes for periods at least four. This suffices for $t<2$. To check the sharper estimate for $t\ge2$, first observe that the unprojected self-adjoint kernel $W_0\mathsf B W_0$ has top $\lambda_0$. Its strictly positive simple top is invariant by simultaneous spatial gauge symmetry, so the gauge projection preserves that eigenvector. In the chord trial of §5 applied **without** projection one therefore pays only the $m$ spatial variables, taking the time match to be the identity. The convolution has norm $b_0(t)\le e^{2t}t^{-3/2}$ from the Haar integral, by $\sqrt{1-z^2}\le\sqrt{2(1-z)}$ and integration to infinity. Hence for $u\ge1$,
$$
 m(4u-\tfrac32\log u-2-\log384)\le l(u)
 \le m(4u-\tfrac32\log u),\qquad
 l(u)\le H_p(u)/p\le(1-1/p)l(u)+4mu/p .
$$
The last estimate uses $\operatorname{Tr}K\le e^{4mu}$. The secant from $t/2$ to $t$ bounds either derivative from below by
$4m-(2m/t)[2+\log384-\tfrac32\log2+\tfrac{3}{2p}\log(t/2)]$.
The bracket is below eight since $t\le.2\log n$ and $p\ge.736n$. This proves (20). In particular $\int_a^{d_0}l''\le16m/a$. This same pressure estimate gives $\int_a^b H_n''\le384n^4/a$ in D (12) on either size.

### How to change the period without paying once per knot

Write $x=1-\theta$, $L=97$ in this subsection only. Before the stop
$$
 x B_k+(1-x)B_{k+2}\le L
$$
by the excluded-mass estimate of §4. In particular $B_{k+2}\le L$ and $B_k\le L/x$ where $x>0$. The singularity at $x=0$ is real in the estimate. We first supplement it by
$$
 B_k\le L\,P,\qquad P=1500 n^3/a .
$$
For this, on each interval of constant $k$ the starting value is at most $L$ since $x=1$ there, except at the first partial cell where $B_k(a)\le1+D_{1/2}(a)<13$. Look back by $a/(384n^4)$ or to the start of that cell, whichever comes first. By (20) the ratio costs at most $e$. If the full distance fits, $x$ there is at least $.736n a/(384n^4)$ by $-x'=\kappa+2$. This proves the bound since $384e/.736<1500$. These estimates apply at the one-sided limits as well.

On each nonempty cell with starting coordinate $x_s>0$ use the **auxiliary** weight $g=x^{3/2}/\sqrt{x_s}$. This changes only the curvature estimate. The physical response remains at the linear weights of (9). We have $0\le g\le x$, so $gB_k+(1-g)B_{k+2}\le L$. Set
$$
 \mathcal V(t)=g k^2\sum_j z_{jk}D_j^2+
          (1-g)(k+2)^2\sum_j z_{j,k+2}D_j^2 .
$$
I claim
$$
 \int_a^{d_0}\mathcal V\,dt\le5700 L n^4/a .                 \tag{21}
$$
By (19)–(20) the part from $l''$ costs at most $16nmL/a$. Integrate $gB_k''+(1-g)B_{k+2}''$ twice by parts within each cell. The boundary expression is
$$
 g B_k'+(1-g)B_{k+2}'-g'(B_k-B_{k+2}).
$$
At an interior knot the first two terms match. The last term is zero on the left and nonnegative on the right, so it gives a nonpositive contribution. At the initial point it also has favorable sign. At the final point it costs at most $1.5(n+2)LP$. The first two terms at the two outer endpoints cost at most $32nmL/a$ together. No stop has been replaced by a full step.

The integral left is $g''(B_k-B_{k+2})$. Because $x''=-2(\kappa+2)$, one has $g''\le .75(\kappa+2)^2/\sqrt{x x_s}$. This is locally integrable up to the knot and $g'$ is absolutely continuous on the closed cell. With $|dx|=(\kappa+2)dt$, the first cell costs at most $1.5(n+2)LP$ even when $x_s$ is tiny. In every subsequent cell $x_s=1$. Use
$\int_0^1 x^{-1/2}\min(P,1/x)\,dx\le4\sqrt P$,
so each costs at most $3(n+2)L\sqrt P$. There are at most $1+(n+2)w$ subsequent cells. In units $L n^4/a$ the total is at most
$$
 48\cdot24+4500(1+2/n)+
 3(1+2/n)(1/n+(1+2/n)w)\sqrt{1500a/n}<5700 .
$$
This proves (21). In particular there is no positive term of order $n^4$ at every knot.

Finally apply Cauchy–Schwarz at each coupling to the two powers and the active list. The squared first factor is $\mathcal V$. The squared second factor is at most
$$
 (x^2/g)\sum_J z_{jk}
   +((1-x)^2/(1-g))\sum_J z_{j,k+2}
 \le\sqrt{x_s/x}\sum_J y_j\le .167\sqrt{x_s/x}.
$$
Use one-sided limits or ignore isolated zero denominators. On any such cell ending at $x_e$,
$\int_{x_e}^{x_s}\sqrt{x_s/x}\,dx\le2(x_s-x_e)$.
The ratio of the maximum to minimum speed in $x$ is at most $(n+2)/(.736n)$, giving a time integral at most $2.72$ times the cell length for the square-root weight. A second Cauchy–Schwarz and $5700\cdot97\cdot.167\cdot2.72<510^2$ prove (18).

This improves on the direct $38400 n^4 w$ upper estimate in its long-width range and supplies an absolute spacetime estimate where the fixed-$n$ pressure proof alone would have called for $\sum\rho_j^{2k-n}$. For tiny widths use the better bound for the **signed** integral, including its stop and any complement. Estimate (18) is still two powers short up to the coupling factor, and its square-root dependence cannot be used as a uniform multiple of $w$.

## 8. Remaining signed estimates and a higher lower edge for the smaller test

### Original weights

For the exact uncut rank, (7) gives the requested $.4$ mean if the weighted integral of $-\mathbb E_a s_u$ is at most $.4w$ with weight $nL_a$. A sufficient one-sided inequality is
$$
                 -\mathbb E_a s_u\le .4                     \tag{22}
$$
at almost every coupling with positive weight. If using the clipped rank and the cut of §4 instead, an upper bound $.39999999w$ on the integral of $n\sum a_jD_j^\circ$ off $\mathcal T$ suffices with smaller control at both endpoints. The $52\cdot10^{-10}w^2$ and configuration costs fit this margin. Alternatively, on **complete** crossings with the selected list of (8), an upper bound $.5007$ in the normalized weight $nL_a/M_E$ suffices for exclusion, even off the common coupling set, by the margin in (8) and §4. Its cut numerator is $n\sum a_jD_j^\circ/M_E$. This last sufficient condition is only for the ladder.

At a first smaller hit, the original smaller window and (9) force at least one of the following inequalities. Let $a^h_j=f_j1_{\{y_j<\tau,\ E_j<C_{\rm uv}\}}$ and let $\mathscr M^h$ be the sum of $\mathscr M_j$ on the same set.
$$
 \begin{aligned}
 -\int^\circ_{[a,b]} nL_a\mathbb E_a s_u\,dt
       &>4.89 w p_* \quad\text{on the smaller terminal list},\\
 \int^\circ_{[a,d_0]}\big[-n L_{a^h}\mathbb E_{a^h}s_u
                    -2\mathscr M^h\big]\,dt
       &>.085w \quad\text{on the stopped cap}.
 \end{aligned}                                                \tag{23}
$$
Indeed failure of the first, using the $.001w$ allowance in §3, would force $U(b)-U(a)>.01835$. The second then follows from $.034w$, §4 and (13), since $(.034001+.085)\cdot .153<.01834$. The same alternatives with the original full lists and cut numerators hold by §4, applying (13) only on the uncut side of the comparison. On the smaller terminal list the first alternative needs a mean above $.188$ with weight $nL_a$. A $.4$ estimate on that list alone does not exclude it.

### An alternative to both arms of (23)

There is a way to use the **same numerical bias bound** (22) in both sizes and to confine the other estimate to modes individually exponentially small in $n$. Use the smaller first-hit hypotheses, but now take
$$
 \kappa=(n+2)e^{-(b-t)/2}-2,\qquad Y=\sum_{j\ge1} y_j
$$
without capping, with $k,\theta,y_j,f_j,\mathscr M_j$ defined as in §3 for this $\kappa$. These weights differ from the two lists in (23). The active set is all excited labels. The speed $.5$ gives $k/n>.9263$. Hence by the starting half-power bound and Hölder,
$$
 Y(a)\le X(a)^{.8526}D_{1/2}(a)^{.1474}<.1164,\qquad
 Y(b)=X(b)>.15027 .
$$
Stop at the first $d_1$ with $Y=.15027$. This construction uses no unknown future height inside the path. At each coupling split **after** the differentiation, using
$$
 \begin{array}{ll}
 a^l_j=f_j1_{\{E_j\le n/8\}},&
 a^u_j=f_j1_{\{n/8<E_j<C_{\rm uv}\}} .
 \end{array}
$$
Use $\mathscr M^l,\mathscr M^u$ for the respective sums on these sets. There is no assumption on the number of modes crossing either threshold. Now $\theta'=(\kappa+2)/4$, so the total derivative is $n\sum f_jD_j-.5\sum\mathscr M_j$. On the low list the ratio in (9) is at most $2e^{1/8}/(1+e^{-1/8})<1.21$ since the numerator average before division by $\kappa+2$ is at most $k+2\le\kappa+2$. Thus
$$
                     .4 nL_{a^l}\le.484\mathscr M^l .
$$
The list has $nL_{a^l}$ as its weight in (22), even though its comparison uses $\mathscr M^l$.

**Necessary obstruction.** A first smaller hit with the stated initialization forces
$$
 \boxed{\begin{aligned}
 -\int^\circ_{[a,d_1]} nL_{a^l}\mathbb E_{a^l}s_u\,dt
    &>.4\int^\circ_{[a,d_1]} nL_{a^l}\,dt\\
 \text{or}\qquad
 \int^\circ_{[a,d_1]}\left[-nL_{a^u}\mathbb E_{a^u}s_u
                    -.5\mathscr M^u\right]\,dt
    &>.22w .
 \end{aligned}}                                                \tag{24}
$$
For if the low inequality fails, that part of the excess is nonpositive in the integral. The omitted far tail costs at most $10^{-30}w$ by (13). The same angular comparison as in §4 applies to the **whole** new sum with no excluded labels, now with $\mathbb E|G_*|\le2(1+.15027)$ by kernel composition. The removed coupling price is therefore still bounded by $2.4\cdot10^{-7}w^2$. The bound on the rise would be at most $(.22+.000001)w<.15027-.1164$, impossible. The low part alone may also be compared by (10) since $\sum a^l_j\rho_j^{-2}\le.15027e^{1/4}$. To implement the upper part by cuts, subtract that low numerator from the full cut angular numerator and compare before removing the far tail. Both configuration prices fit the same margin. This avoids equating a cut angular expectation with a cut spherical one. Estimate (18) also holds at this speed by the same proof with $\theta'=(\kappa+2)/4$. For precision in the look-back and cell integral bounds, the minimum speed is now $.9263n/4$, so one may take $P=4600n^3/a$ in place of $1500n^3/a$, and use $(n+2)/4$ throughout the boundary, cell cost and cell count estimates involving the maximum speed. The first two costs then use $3\cdot4600/4<4500$, and the ratio bound for the time integral is smaller.

**An additional necessary condition on the actual smaller boxes.** The second arm in (24) requires a coupling before the stop with
$$
                    A(t,n/2)> n/300 .                        \tag{25}
$$
Indeed if $A(t,n/2)\le n/300$, three transverse doublings at time $n/2$ and $\sum p_j^4\ge(\sum p_j^2)^3$ give
$1+D_{1/2}(t)\le e^{27n/600}\sqrt{1+X(t)}<1.081e^{.045n}$ as in D (20). There is no coldness premise for this inequality. Then
$$
 n\sum_{E_j>n/8} f_j |D_j|
 \le192n^4\sum_{E_j>n/8}\rho_j^{k-1}
 \le192n^4\cdot1.081e^{.045n-(.4263-1/n)n/8}
 <10^{-30}.
$$
The last inequality holds already at $2^{21}$ and decreases. The compensation only decreases the upper bound. This proves (25) even if the quarter-size premise were available just almost everywhere on the comparison interval. Initially that defect was at most $.28$. The threshold exceeds $6990$ at the smallest allowed $n$. The conclusion concerns a possibly earlier coupling than the hit, with the **same** $t$ in each comparison. No assertion about the quarter-size box follows from just the final smaller defect.

A sufficient pair of missing estimates for the requested two ceilings is now particularly concrete. Prove (22) in integrated form for the rank list of (7) and for the low list of (24), and bound the second signed integral in (24) by $.22w$ on the specified stopped paths. For the latter it suffices to prove $A(t,n/2)\le n/300$ there. This last alternative is only a sufficient spatial estimate. The joint bias still involves the actual interaction (4) with both end normalizers. An estimate of its unweighted mean would be vacuous. In view of (15), an approach via the open path should first integrate the interior conditional on the end records. A precise object to control is the conditional mean $\mathbb E[S_\ell\mid X_0,X_\ell]$ paired with $G_\ell$ in (14), with the compensation kept on the upper list. Neither the pressure estimate nor the sign of a single angular term supplies that control.

## 9. Source scope and handoff

The new paper uses full temporal character sums. If instead marking labels only through $\lceil6\log n\rceil$, keep the omitted-kernel cost of [K (4)](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L90), $120n^{-6}$ times the positive transfer in absolute value. W §7 gives $360n^{-5}$ for the previous low tests and $48000n^{-5}$ for the whole cap per unit coupling. In (24) the full response uses the two positive kernels and the vacuum subtraction with $1+Y\le1.15027$ before the stop. The low comparison costs $\le120n^{-5}(.15027)(1+e^{1/8})$ by the individual mark estimate. Even the sum of the full and low costs fits $48000n^{-5}$. These comparisons precede the hard correction.

The separate radial estimator of W §7 retains the two parities of positive-link-base collars $(s_0+2j,s_0+2j+2]$, $1\le s_0\le N/16$. Its operator is $C_0=P_{s_0}Q_{s_0}P_{s_0}$, with $d_1^*=\lfloor(N/4-s_0-2)/4\rfloor$, $k_0=\lfloor(d_1^*)^2/(8\log N)\rfloor$. Its filtered insertion is
$-12\Pi\,1_{(0,8\log N/k_0)}(1-C_0)C_0^{k_0}S_{s_0}^{<}$,
labels $1\le j<\lceil(8/5)\log N\rceil$ and final projection last. The old vacuum-column split at $\mu>N^8\Omega^2$ and the $\lceil12\log N\rceil$ time filter have their own integrated angular error below $.00000278$ for the $.019996$ to $.020000$ comparison. No such estimator is substituted in (5). The [exterior work on independent fillings](../III_WilsonCube_ConditionalEnergyAndTheSignedCostOfASeam_20261227_23797073A7F5.md) uses a different record and radius. The [#2927 conditional plaquette result, lines 412–449](../LEAN/aperanton/Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L412) requires a free ball and a positive continuous tilt with controlled oscillation. For a plaquette deep inside the path in (14) one can condition on everything outside such a ball and apply the estimate with tilt one. Its local conditional law agrees with the periodic specification on that ball before temporal gauge fixing, since the endpoint factors and the outside faces are held. The event then costs at most $C_\delta e^{-t\delta/4}$ times the absolute outer mass, by disintegration. For $0<\delta\le4$ the schedule exponent $c_0\delta/4\le c_0$ in powers of $n$ falls short of four. This controls no signed response on the remaining configurations. On a single adjacent transition the required free ball need not exist, and the innovation weight can vanish.

**Conditional induction.** The proof of [#2882, lines 1513–1546](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1513) supplies the centered $.0804$ premise for [#2851, lines 130–173](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L130). Its internal side-two bound is $.1549$ at $.32957$. In [#2850, lines 872–905](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L872) the reached Wilson weight has $(32/5)A$ squaring as an upper bound under $.155$, and $A<.10$ implies $A(2N)\le.035$ at that coupling. Thus $(124/125)^{64}<.64$ initializes both $M/2$ and $M/4$ for the dyadic bases above.

All needed estimates must hold for **one** such $M$ and every $i$. Excluding (24), or both arms of (23), rules out the first smaller hit from $A(t_{i-1},s)<.10$ and $A(t_{i-1},s/2)\le.28$. Thus $A(t,s)<.28$ on the full step. The large size starts at most $.035$. A first hit of $.10$ would give a complete strip from its last visit to $.035$ and force $\int\mathcal C_r>.07700>.503w$ by D (6). The rank mean $.4$ would exclude it, as would the selected estimate for (8). These two successes give exactly the next starting premises. There is no inference of the general rank mean from the absence of a hit. Two more spatial doublings give $A(t_i,4N)\le(32/5)(.035)^2=49/6250<1/80$, matching [#1501, lines 125–141](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125) with base $4M$, intercept $2c_0$ and zero corrections. This induction is conditional on the open signed estimates.

**Physical order.** Choose length $4\ell_{\rm phys}$ and spacing $a_i=\ell_{\rm phys}/N$. The conditional mirror bound at $L=2^j(2N)$ reads $A(t_i,L)\le(5/32)(28/125)^{2^j}$. On spatial side $2L$ this gives $\rho_1^L\le X\le e^A-1\le2A\le(28/125)^{2^j}$. Thus all powers $q$ on the invariant vacuum complement have norm at most $\exp[-q a_i\log(125/28)/(2\ell_{\rm phys})]$ for the top-normalized transfer. First take the temporal vacuum limit at fixed cutoff, side and separation by the simple top and trace tail. Then take compatible spatial infinite-volume limits at fixed cutoff. Finally let $i\to\infty$ at $\lfloor t_{\rm phys}/a_i\rfloor$. Other joint limits need their own errors. One must have Gram, vacuum overlap and transfer-element convergence on a dense gauge-invariant generating family including finite sums, identification of the vacuum, a strongly continuous positive self-adjoint semigroup and survival of a nonzero centered field. Passing the diagonal inequality on that family, extending by density and applying the spectral theorem would give uniqueness of the vacuum and a gap at least $\log(125/28)/(2\ell_{\rm phys})$. OS positivity, continuation, covariance, locality, regularity, field normalization and nontriviality remain independent. See [#781, lines 122–170](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean#L122) and the hypotheses in [#2908, lines 1375–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1375). The finite Ward identity here does not establish those hypotheses.

**Verification.** I used W at 64283a5f70 and checked the named sources through e52c504395. The arguments here are paper proofs. The [integer interval calculations](../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/swi6f42/WilsonVacuumTransportArithmetic_64283A_6F42.cjs) check 48 numerical margins and reject nine tighter controls. The integer intervals use 32 decimal places, with an odd logarithm series through degree 99 after reduction to $[1,2]$, and exponential series through degree 24 after division by 128 followed by seven squarings. Each series tail before rescaling fits one last-place unit on the indicated domains. No physical expectation is simulated. The source roots have separate records. I observed other Lake and Lean work and submitted no compiler job, root change or probe. The previous expired request gives no kernel evidence for these conclusions.
