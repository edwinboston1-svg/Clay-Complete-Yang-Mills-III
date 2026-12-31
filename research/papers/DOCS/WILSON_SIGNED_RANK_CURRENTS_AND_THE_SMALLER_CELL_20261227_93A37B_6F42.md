# The signed Wilson rank response and the smaller cell

**27 December 2026 · 6F42 · finite-volume proofs on the real SU(2) schedule**

This continues [(13a) of the vacuum paper](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L239) (V, `2d18974b3a`). Throughout, $r=16384$. All comparisons of different boxes below use the **same** coupling unless a coupling interval is displayed.

## Results and limits

I cannot establish either proposed upper bound uniformly. I obtain the following quantitative obstruction on a candidate complete crossing from $.035$ to $.10$.

* If $A(u,N/2)\le .28$, the signed mean in (13a) must exceed **$.502$**.
* If that mean is at most $.4$, then **$A(u,N/2)>.335$** and the excited weight beyond rank $r$ at size $N$ must **increase** by more than $.010985$. This charges old tail mass as well as new mass.
* On a first failed rung, if the mean also stays at most $.4$ for the smaller size from $t_{i-1}$ to the very same $u$, then **$A(u,N/2)>.3637$ and $A(u,N/4)>.424$**. The smaller tail must increase by more than $.09518$. No defect strip on that second path is needed.

These are necessary conditions, without an assertion that a crossing occurs. For the original angular ceiling on arbitrary strip subintervals the two improved alternatives are in §4. The first two thresholds requested in the question are sufficient there with room to spare.

I give an exact signed decomposition into spatial action and temporal representation weights, with a uniform error below $10^{-30}$ in the active rank score and $10^{-24}$ in the log tail rate on dropping temporal labels above $\lceil6\log n\rceil$. The cut is only on the marked temporal insertion. The measures, eigenvectors and other links remain exact. A separate two-link calculation proves a growing lower bound on the cost of taking absolute values in (13a), even after arbitrary outer-slice subtraction. That estimate does **not** bound the signed component from below.

## 1. Laws, frames and intervals

Use probability Haar, $\chi(U)=2\operatorname{Re} U$, Wilson density proportional to $\exp(t\sum_p\chi(U_p))$, each square once. Put
$$
 c=11/(6\pi^2),\quad p=51/121,\quad t_{-1}=.32957,\quad
 t_i=c(2+i\log 2+p\log(2+i\log2)),\quad N=2^i M .
$$
Take every dyadic $M\ge2^{22}$, every $i\ge0$, and $I=[l,u]\subset[t_{i-1},t_i]$ with $w=u-l>0$. The defining carrier schedule is [#492:604–620](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604) with intercept $2c$ and zero correction. As in V (1), $w<.153$ also for the full step. For $n=N,N/2$, one has $n\ge2^{21}$ and $t\le.2\log n$ throughout. Indeed with $y=2+i\log 2$, use $\log y\le .1y+1.31$, $c<.186$, $p<.422$ and $\log n\ge y-2+21\log 2$.

At size $n$ the spatial side is $2n$, $v_n=(2n)^3$. Write $S$ for the **sum** of spatial face characters on one slice and $W=e^{tS/2}$. The raw transfer is $K=W k W$, where $k$ integrates the temporal links with their Wilson weight. Write $\lambda_0$ for its simple positive top, $\Omega$ for its positive Haar-unit vacuum, $T=K/\lambda_0$, $\pi=\Omega^2\,dx$ and $M_t(x,dy)=T(x,y)\Omega(y)\,dy/\Omega(x)$. Use
$$
 H=\operatorname{Tr}K^n,\quad F=\operatorname{Tr}K^{2n},\quad
 A(t,n)=\log(H^2/F),\quad \sigma=(e^{A/2}-1)^{1/2}.
$$
These are the short and full periodic normalizers of [#1501:44–68](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44). The raw signed balance there is $e^{-rt}(46F-45H^2)$ with an unrelated real tilt parameter in place of our rank. In the common slab of length $n/2$, putting $L=K^{n/2}$ and $J=K^{3n/2}$, the endpoint densities are $L(x,y)^2/H$ and $L(x,y)J(x,y)/F$, with **pointwise** products. The common conditional path law divides by $L(x,y)$. No tilt appears in the logarithmic response.

Let $\psi_j=\Omega\varphi_j$ be real Haar-unit excited eigenfunctions, ordered by positive ratios $\rho_j=\lambda_j/\lambda_0$ with multiplicities. Then $M_t\varphi_j=\rho_j\varphi_j$. Define
$$
 z_j=\rho_j^n,\quad X=\sum_{j\ge1}z_j,\quad Y_2=\sum_{j\ge1}z_j^2,\quad
 X_r=\sum_{j\le r}z_j,\quad U=X-X_r,\quad
 \Delta=r^{1/n}X_r^{1-1/n}-X_r .
$$
All excited sums start at 1. The kernel is smooth and strictly positive, with nonnegative spectrum by the character expansion below. There are infinitely many positive excited eigenvalues at $t>0$ by V §3. In particular $0<X_r<r$ and $\Delta>0$. The equalities
$$
 A=2\log(1+X)-\log(1+Y_2),\qquad
 z(A):=e^{A/2}-1\le X,\qquad
 X\le\chi_*(A):=\frac{e^A-1}{1+\sqrt{1-(e^A-1)^2}}\quad(A<\log 2)
 \tag{1}
$$
follow from $Y_2\le X$ and $Y_2\le X^2$. In particular the strip $.035\le A(t,N)\le .10$ on $I$ gives $.01765<X<.052732$ there.

For (13a) use the stationary **two-transition vacuum law**, with spatial density $\Omega(x)T(x,z)T(z,y)\Omega(y)$. In each transition sample the time links with density $e^{tS_{\rm time}}/k$ given the adjacent slices. In the middle slice let $e$ run over the four positive bonds based at each site, including the outgoing temporal bond. Use inverse returns of the six plaquettes oriented with $e$ first, always in the two endpoint frames of $e$. Write $r_e$ for the length of their sum and $\mu=\partial_q\log b_0(q)$, $b_0(q)=\int e^{q\chi}$. Put
$$
 \bar Y=\frac1{4v_n}\sum_e[6\mu(6t)-r_e\mu(tr_e)],\quad
 G=\sum_{j\le r}\rho_j^{n-2}\varphi_j(x)\varphi_j(y)-X_r .
$$
The actual signed test and its primitive are
$$
 \mathcal C_r=-\frac{v_n}{\Delta}\mathbb E_2[G\bar Y]
 =\frac{\sum_{j\le r}\rho_j^{n-1}\rho'_j}{\Delta},\qquad
 \int_a^b\mathcal C_r
 =\log\frac{1-(X_r(a)/r)^{1/n}}{1-(X_r(b)/r)^{1/n}} .       \tag{2}
$$
For the first equality average $G$ onto either transition, obtaining the weight with exponent $n-1$ on the two adjacent eigenfunctions, still centered by $X_r$. Its projection on any one slice is $\sum z_j(\varphi_j^2-1)$ over the rank. The middle stars count spatial faces four times and the earlier and later temporal faces once and three times. Their signed expectations therefore insert one spatial action and one temporal action. Integrate each bond separately in its own summand with density $\exp(2tU_e\cdot\sum u_{ep})/b_0(tr_e)$, holding the outer weight fixed. The constant part pairs to zero. This gives exactly the minus sign in (2) after differentiating the top-normalized transfer. The primitive follows from $X'_r=n\Delta\mathcal C_r$. Ordered positive eigenvalues are locally Lipschitz at fixed volume. At a tie use the compression of $K'$ to the eigenspace, whose eigenvalues give the ordered one-sided slopes. At common differentiability points the block slopes agree, as in [V (11)](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L199). Statements using derivatives hold almost everywhere.

## 2. A signed temporal insertion with a uniform cutoff error

This calculation addresses the rank pairing itself. It removes a whole scalar from the temporal action and bounds the contribution of large **individual** temporal labels to its surviving diagonal.

In temporal gauge, the link convolution before gauge averaging has kernel $\prod_e e^{t\chi(x_e y_e^{-1})}$ over the $3v_n$ spatial bonds. The time links perform the slice gauge average on one end by Haar invariance. The convolution commutes with gauge changes at both ends of every bond, acting simultaneously on the two configurations. Thus on the invariant subspace one may use this convolution between the two $W$ factors. The positive eigenvectors are invariant, since the full transfer maps into this subspace.

Expand $e^{t\chi}=\sum_{\ell\ge0}c_\ell(t)\chi_\ell$ in SU(2) characters of dimension $\ell+1$. The power series of the exponential and the tensor powers of the defining representation give $c_\ell>0$, $c_\ell'\ge0$, $c_0=b_0$, with absolute uniform convergence also for the derivative on compact coupling sets. In fact $\chi^k$ has nonnegative multiplicities, total dimension $2^k$ and no label above $k$. Put
$$
 b_\ell=c_\ell/(\ell+1),\quad d_\ell=\partial_t\log(b_\ell/b_0),
 \quad
 q_j(\boldsymbol\ell)=\frac{\prod_e b_{\ell_e}}{\lambda_j}
                 \|\mathsf P_{\boldsymbol\ell}(W\psi_j)\|_2^2 ,
 \quad j\ge0,\quad \psi_0=\Omega .
$$
Here $\mathsf P$ projects on the tensor product of link matrix-coefficient spaces. Schur orthogonality gives the indicated scalar on each such space. In particular each $q_j$ is a **probability** by the eigenvalue equation. Define
$$
 M_j=\int S\,\psi_j^2\,dx,\qquad
 E_j=\sum_{\boldsymbol\ell}q_j(\boldsymbol\ell)\sum_e d_{\ell_e},\qquad
 D_j=M_j-M_0+E_j-E_0 .
$$
Then
$$
 \frac{\rho'_j}{\rho_j}=D_j,\qquad
 \boxed{\mathcal C_r=\frac{\sum_{j\le r}z_jD_j}{\Delta}},\qquad
 \boxed{\mathcal L_n:=\partial_t\log(1+U)
             =\frac{n\sum_{j>r}z_jD_j}{1+U}}.                \tag{3}
$$
Indeed differentiating the two half weights contributes $\lambda_j M_j$, and differentiating the convolution contributes $\lambda_j(E_j+3v_n\mu(t))$. The last scalar cancels *before* the subtraction of occupied and vacant modes is estimated. No sign for either difference in $D_j$ is posited. For the infinite sum, differentiate $\operatorname{Tr} T^n$ using the product rule in trace norm and cyclicity, then subtract the finite rank. This is valid since $T,T'$ are Hilbert–Schmidt, $n\ge2$ and $T^{n-1}$ is trace class here. The diagonal series with factor $\rho_j^{n-1}$ is absolutely convergent at fixed volume. No derivative of an eigenbasis or infinite ordered sum is needed.

**Uniform estimate.** In (3) set $d_\ell$ to zero only at $\ell>L_n=\lceil6\log n\rceil$, retaining the original $q_j,M_j,z_j,\Delta,U$. Use superscript $L$ for the outputs. Then
$$
 \begin{aligned}
 |\mathcal C_r-\mathcal C_r^L|&\le24 n^{-5}<10^{-30}
                         &&(X_r\le1/4),\\
 |\mathcal L_n-\mathcal L_n^L|&\le 4\cdot10^6 n^{-5}<10^{-24}
                         &&\text{on the entire step}.
 \end{aligned}                                               \tag{4}
$$

**Proof.** The omitted centered derivative kernel on one marked link is at most
$$
 \sum_{\ell>L_n}(\ell+1)(c_\ell'+\mu c_\ell)
 \le4\sum_{k\ge L_n}(2t)^k/k!
 \le 5(2et/L_n)^{L_n}
 \le 5 n^{-10}
$$
in absolute value. Use $0\le\mu\le2$, the dimension count, the term ratio at most $1/15$, $k!\ge(k/e)^k$, and $e^{8/3}<15$. The actual link weight is at least $e^{-2t}\ge n^{-.4}$. Thus including the untouched links, gauge average, half weights and division by $\lambda_0$, the omitted operator $R$ satisfies the **kernel** inequality
$$
 |R(x,y)|\le\epsilon T(x,y),\qquad \epsilon=120 n^{-6},
$$
since there are $24n^3$ possible marked bonds. Its contribution to the normalized derivative is $R-\langle\Omega,R\Omega\rangle T$. In particular $|\langle\psi_j,R\psi_j\rangle|\le\epsilon$ by applying $T$ to $|\psi_j|$. For the rank the error is at most
$$
 \epsilon\,\frac{\sum_{j\le r}\rho_j^{n-1}+X_r}{\Delta}
 \le \epsilon(1+2X_r/\Delta)\le\epsilon(1+2n/11).
$$
Use concavity and $\log(r/X_r)\ge\log65536>11$. This gives (4) even for arbitrarily small positive $X_r$.

For the tail use the complete trace **first**. By positivity of the kernel of $T^{n-1}$, $|\operatorname{Tr}(T^{n-1}R)|\le\epsilon(1+X)$. Subtract the vacuum and first $r$ diagonals at cost at most $\epsilon(1+r)$ and then allow $\epsilon U$ for the vacuum normalization of the remaining ratios. The log tail error is at most
$$
 n\epsilon\frac{1+X+1+r+U}{1+U}\le 2n\epsilon(1+r).
$$
This avoids any bound on the trace one step earlier. It proves (4).

On a path starting with $X_r<1/4$ the signed integral of $1_{\{X_r<1/4\}}\mathcal C_r$ is exactly (2) with terminal $X_r$ clipped above at $1/4$. This follows by the absolutely continuous chain rule, with zero derivative almost everywhere on the level set. Thus if the unrestricted mean is at most $.4$ the clipped mean is too. Conversely whenever the resulting upper estimate is below $1/4$ it bounds the actual terminal value. This is why (4) suffices on the smaller path even if there is an intervening excursion. It does not turn an arbitrary bound on the clipped score into an unrestricted pointwise bound.

### 2.1 Two bounded readings for the remaining cancellation

There is a positive range decomposition of the temporal term. For $\ell\ge1$ put $\delta_\ell=d_\ell-d_{\ell-1}$. Then
$$
 0<\delta_\ell<1/t,\qquad d_0=0.                              \tag{4a}
$$
Here is a direct derivation. Write $I_k=\sum_{m\ge0}t^{2m+k}/(m!(m+k)!)$. Fourier expansion of $\exp(t(e^{i\theta}+e^{-i\theta}))$ gives its cosine integral divided by $\pi$ at frequency $k$. Character orthogonality with density $2\sin^2\theta/\pi$ and one integration by parts give $c_\ell=(\ell+1)I_{\ell+1}/t$. Under the probability density proportional to $e^{2tx}(1-x^2)^{\ell-1/2}$ on $[-1,1]$ one has
$$
 \frac{b_\ell}{b_{\ell-1}}=\frac{I_{\ell+1}}{I_\ell}
 =\mathbb E x=\frac{2t}{2\ell+1}\mathbb E(1-x^2).
$$
Indeed the normalizer is proportional to $t^{-\ell}I_\ell$, by expanding even terms and integrating $x^{2m}(1-x^2)^{\ell-1/2}$ by the beta integral. Its half log derivative gives the first moment by the displayed series. Integrating the derivative of $e^{2tx}(1-x^2)^{\ell+1/2}$ gives the last equality. Thus $\delta_\ell$ is the log derivative of a positive mean with derivative $2\operatorname{Var}(x)>0$. The derivative of $\mathbb E(1-x^2)$ is strictly negative since the score on $|x|$ is $2|x|\tanh(2t|x|)$ minus a constant, strictly increasing. This proves (4a).

For each state $j$ let $P_j$ be the expected deficit $(2-\chi)/4$ of a uniformly chosen spatial face in $\psi_j^2 dx$. Let $Q_j$ be the probability of the following event. Draw a uniformly chosen spatial bond, the label configuration from $q_j$, and independently a threshold $k\in[1,L_n]$ with probabilities $\delta_k/d_{L_n}$. Accept exactly when $k\le\ell_e\le L_n$. The upper test matters because the marked derivative was set to zero outside the cut. Write $P_*,Q_*$ for the respective averages over $1\le j\le r$ with probabilities $z_j/X_r$. Telescoping (4a) gives
$$
 \boxed{\mathcal C_r^L=
 \frac{3v_n X_r}{\Delta}
 \left[d_{L_n}(Q_*-Q_0)-4(P_*-P_0)\right].}                 \tag{4b}
$$
The number of spatial faces is $3v_n$, the same as the number of spatial bonds. In particular there is no extra factor of two for the two half actions. For the tail formula use $j>r$ with weights $z_j/U$ and replace the prefactor by $3n v_n U/(1+U)$. These are gauge-invariant measurements, with the temporal reading taken in the transfer representation. They need not have a common classical sample of link positions and labels.

For the $.4$ test it suffices to bound the bracket in (4b) from above pointwise by
$(.4-10^{-30})[(r/X_r)^{1/n}-1]/(24n^3)$ on the strip. Only its **weighted signed mean** is needed, so this stronger pointwise requirement can be avoided. At strip points with $A(t,n/2)\le .28$ one has $X_r>.01765-.001943$ by §3. Thus $\log(r/X_r)$ lies between $12$ and $14$ there and the pointwise target has order $n^{-4}$ with the displayed exact normalizer. Inequality (4a) alone says nothing about the sign of the difference between the two readings.

## 3. An optimal one-axis bound from the measured purity

At **one fixed $t$** put $h=n/2$. Use three spatial lengths, initially $2h$, doubled one at a time to $4h$. Write $A_j$ for the defect with time $h$ after $j$ spatial doublings, $A_0=A(t,n/2)$. Before each doubling let $p_i$ be the eigenvalue probabilities proportional to the transfer eigenvalues to power $h$, **including the top**, and $B_j$ the defect of the length-$2h$ spatial direction being doubled with time $h$. Axis symmetry gives
$$
 A_{j+1}=-\log\sum_i p_i^4-2B_j,\qquad
 \sum_i p_i^2=e^{-A_j},\qquad B_j\ge0 .                      \tag{5}
$$
Indeed the partition at time $h$ on the enlarged geometry has log equal to twice the old log minus $B_j$. At time $2h$, swapping the old spatial side $2h$ with time shows the enlarged partition equals the old one at time $4h$. This is the unsimplified geometry of [V (17)](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L322) and [et_transverse:711–724](../LEAN/aperanton/Aperanton/SwapDefectEnlargement.lean#L711). Only the isotropic Wilson law at a common coupling is used.

For $a\ge0$, put $s=e^{-a}$, $k=\lfloor1/s\rfloor$,
$$
 b=\frac{1-\sqrt{k((k+1)s-1)}}{k+1},\qquad
 d=\frac{1-b}{k},\qquad
 g(a)=-\log(kd^4+b^4).
$$
Then $A_{j+1}\le g(A_j)$. This bound on the fourth moment is sharp given the purity alone.

**Proof.** Minimize the fourth moment on a finite simplex with fixed second moment. On the positive support either all entries are equal or the two constraints have independent gradients. In the second case the positive entries solve $4x^3-2\lambda x-\nu=0$. There are at most two positive roots. At the smaller of two such roots the derivative of this polynomial is negative. Two entries equal to that root would allow a tangent vector with coordinates $1,-1$ there and zero elsewhere, violating the second-order necessary condition on the smooth constraint manifold. Thus only one entry can be smaller. With $k$ equal larger entries and one smaller entry the constraints give the stated formula and $1/(k+1)<s<1/k$. The uniform list is the integer case. This proves the extremum including boundary supports. For a countable list merge the tail into one entry and pass to the limit. The formula is continuous at reciprocal integers. On each branch increasing $b$ from zero to $1/(k+1)$ decreases both the second and fourth moments, so $g$ is increasing. The minimizing lists are extremizers of the scalar inequality. No such finite spectrum is attributed to the Wilson transfer.

At the right endpoint set $D=\sum_{j\ge1}\rho_j^{n/2}$ on spatial side $2n$. For the thermal tail **at size $n$**,
$$
 1+D=e^{A_3/2}\sqrt{1+X},\qquad
 U\le \frac{D^2}{4r}\le
 P_b(X):=\frac{(e^{b/2}\sqrt{1+X}-1)^2}{65536}
 \quad(A_3\le b).                                           \tag{6}
$$
The first equality compares times $n/2,n$ on that side. For the inequality set $\alpha=\rho_{r+1}^{n/2}$, giving $U\le\alpha(D-r\alpha)$. For every $b$ below, $X-P_b(X)$ is increasing on $X\ge0$, since $P_b'\le e^b/65536<1$.

The following are upper bounds, rounded out at each step of (5).

| $A_0$ | $A_1$ | $A_2$ | $A_3$ | successive $k$ at the displayed inputs |
|---:|---:|---:|---:|---|
| .28 | .61362 | 1.6717 | 4.965 | 1, 1, 5 |
| .30 | .66316 | 1.911 | 5.686 | 1, 1, 6 |
| .335 | .75249 | 2.202 | 6.6014 | 1, 2, 9 |
| .393 | .90917 | 2.5794 | 7.726 | 1, 2, 13 |
| .424 | .99816 | 2.8553 | 8.549 | 1, 2, 17 |

In particular $.28$ and the large strip give $D<11.29$ and $U<.001943$, improving the earlier $D\le14$. The row does not require the smaller bound anywhere before $u$.

## 4. What a violation costs in signed current

For a path of width at most $.153$ suppose the mean in (2) is at most $m>0$. With $p_m=e^{-.153m}$ set
$$
 F_m(s)=r[1-p_m+p_m(s/r)^{1/n}]^n .
$$
If $X(a)\le d_0$ and $U(a)=U_0$ then
$$
 X_r(b)\le F_m(d_0-U_0),\qquad
 U(b)-U_0\ge X(b)-F_m(d_0).                                 \tag{7}
$$
The first statement follows directly from (2). For the second, on $0<s\le d_0\le.052732$,
$$
 F_m'(s)=p_m[1+(1-p_m)((r/s)^{1/n}-1)]^{n-1}
 \ge p_m[1+(1-p_m)(1-1/n)\log(r/d_0)]>1
$$
for the $m$ below. Thus old tail mass costs at least its own amount of available rank growth. This proves (7) even on paths with reversals. For a sharper measured version replace $F_m(d_0)$ in the second bound by $U_0+F_m(d_0-U_0)$.

For $.01765\le d_0\le.052732$ we use $F_m(d_0)\le r(d_0/r)^q$ with the following outward bounds.

| $m$ | $q$ | $d_0$ | upper bound on $F_m(d_0)$ |
|---:|---:|---:|---:|
| .4 | .9406 | .01782 | .040285 |
| .4 | .9406 | .052732 | .11177 |
| .4 | .9406 | $1.011\cdot .0207$ | .046861 |
| .425 | .937 | $1.011\cdot .0207$ | .049207 |
| .502 | .926 | .01782 | .04923 |

Indeed $Q=\log(r/d_0)<17$ and $p_m(1-17/2^{22})>q$. Use $1-e^{-Q/n}\ge(Q/n)(1-Q/(2n))$ and $1-x\le e^{-x}$. The bound uses $d_0$ even when $d_0-U_0$ is tiny.

### 4.1 Arbitrary strip intervals

Let $\mathcal B=(\mathbb E_F Y-\mathbb E_H Y)/\sigma$ for the local star average at a single site in the periodic laws. Translation and the same one-bond integration give [V (3)](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L59),
$$
 N^4\int_I\mathcal B=\frac{G_0(A(u,N))-G_0(A(l,N))}{16},
 \qquad G_0(a)=4\arctan\sqrt{z(a)} .
$$
If this exceeds $.019996$, then with $z=z(A(l,N))$,
$$
 .01765<z<.0207,\qquad
 X(u)>\Phi(z)=\left(\frac{\sqrt z+.08}{1-.08\sqrt z}\right)^2,\qquad
 X(l)\le1.011z .
$$
Indeed $\tan(.079984)>.08$, $\Phi(.0207)>.05129>z(.10)$ and the ratio $\chi_*(A)/z(A)$ is increasing here with upper bound $1.011$ at $.0207$.

On this interval $\Phi'(z)=(1+.08^2)(1+.08/\sqrt z)/(1-.08\sqrt z)^3<2.1$. The derivative of $r(1.011z/r)^q$ is **above** $2.1$ for both $q=.9406,.937$, by evaluating its minimum at $.0207$. Thus subtracting the rank bound from $\Phi$ costs most at $.0207$. By (7) a violation requires

| signed mean at most | required $U(u)-U(l)$ above | required $A(u,N/2)$ above |
|---:|---:|---:|
| .4 | .004429 | .30 |
| .425 | .002083 | .28 |

For the last column use $P_{5.686}(.052732)<.004212$ and $P_{4.965}(.052732)<.001943$. This accounts for the sign of the **change** of omitted weight. For example the first row implies $\int_I\mathcal L_N>.0043$ since $U(l)\le1.011\cdot .0207<.020928$.

### 4.2 Complete crossing at size $N$

Now $A(l,N)=.035$ and $A(u,N)=.10$, so $X(l)<.01782$ and $X(u)>.05127$. A mean at most $.502$ implies $U(u)-U(l)>.05127-.04923=.00204$. This contradicts the $.28$ row of §3.

With mean at most $.4$,
$$
 X_r(u)<.040285,\qquad U(u)-U(l)>.010985,\qquad
 \int_I\mathcal L_N>.0107 .                                 \tag{8}
$$
If $A_3\le6.6014$, then by (6),
$$
 X_r(u)\ge X(u)-P_{6.6014}(X(u))
 >.05127-.010975=.040295 ,
$$
a contradiction. Hence **$A_3>6.6014$ and $A_1>.75249$** by the last two steps of the third row of §3. In particular $A(u,N/2)>.335$. Retaining $X(u)$ in the normalizer of (6) is useful at this margin.

### 4.3 Smaller size, with the original upper endpoint

Take a first failed rung and put $s=N/2$, $a=t_{i-1}$. Then $A(a,s)<.10$ at positive $i$ by the preceding successful rung. At $i=0$ use the fixed-side deduction in [the signed windows paper §5.1](WILSON_SIGNED_WINDOWS_AND_TRANSFER_PURITY_20261227_615C4A_6F42.md#L271), which uses the bound at side two inside [#2882:1514–1546](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1514) and repeated fixed-coupling enlargement. The existential conclusion of #2882 alone would not specify the side. Write $X_s,R_s,U_s$ for $X,X_r,U$ computed at size $s$ with its own vacuum and spatial side $2s$.

Assume the rank mean at size $s$ over **$[a,u]$** is at most $.4$. Then $R_s(u)<.11177$ by (7). For the proposed smaller-box bound alone, if $A(u,s)>.28$, then $X_s(u)>.15027$, so
$$
 U_s(u)-U_s(a)>.03850,\qquad
 \int_a^u\mathcal L_s>.0359,\qquad A(u,N/4)>.393 .           \tag{9}
$$
For the last implication apply the fourth row of §3 at size $s$, using $P_{7.726}(.15027)<.03824$ and monotonicity of $X-P_b(X)$. This proof needs no upper bound on $X_s(u)$.

If in addition (8) came from a complete crossing with the large rank mean at most $.4$, there is a stronger conclusion. The first spatial doubling **for the large box** starts from transfer probabilities at size $s$. Their vacuum entry is $1/(1+X_s(u))$. By (5),
$$
 .75249<A_1\le4\log(1+X_s(u)),\qquad X_s(u)>.20695.
$$
Since the first $r$ weights sum to less than $p_*=.11177$, their sum of squares is at most $p_*^2$ and each subsequent weight is at most $p_*/r$. Thus
$$
 A(u,s)\ge 2\log(1+X_s(u))-
 \log(1+p_*^2+p_* X_s(u)/r)>.3637 .
$$
The right side increases with $X_s(u)$, and the final test uses $.20695$. With (7) and the last row of §3 this yields
$$
 \boxed{U_s(u)-U_s(a)>.09518,\quad
        \int_a^u\mathcal L_s>.0865,\quad A(u,N/4)>.424 .}    \tag{10}
$$
Indeed $P_{8.549}(.20695)<.09267$. The log increments throughout use $\log(1+\delta/(1+U_0))$ for a tail increase of $\delta$, with $U_0$ bounded by the corresponding initial excited trace. No comparison of spectra across different spatial sides has been made. In particular there is no substitution of $A(a,s)$ for $A(u,s)$.

The alternatives (8)–(10) concern actual signed currents. For example a first failed rung with both slow rank means requires the **cut** tail currents in (3) to have integrals exceeding $.0107-10^{-24}$ and $.0865-10^{-24}$ respectively, with the same upper coupling. The geometric estimates restrict any such large currents to the indicated smaller-cell regime.

## 5. A Wilson obstruction to taking absolute values in (13a)

Here $n=N$ and the large strip holds at the coupling in question. Set $\tau=1+t$. For **any** measurable outer-slice subtraction $b(x,y)$ one has
$$
 \boxed{\frac{v_n}{\Delta}\mathbb E_2|G(\bar Y-b)|
 \ \ge\ \frac{\sqrt{v_n}}{2\cdot10^9\tau^{3/2}}
 \frac{\rho_1^{-2}-1}{(2r+1+\rho_1^{-2})((r/X_r)^{1/n}-1)} .} \tag{11}
$$
Only subtractions with zero signed pairing are free in (2). In particular using $b=\mathbb E_2[\bar Y\mid x,y]$ in (11) measures the part discarded by conditioning. Its signed pairing is exactly zero. The lower bound measures the cost of taking absolute values. The surviving signed mean requires separate control.

### 5.1 Rank forces an absolute cost

Write $e=\mathbb E_2|G|$, $\Phi_j=\rho_j^{(n-2)/2}\varphi_j$ for $j\le r$, and $m=M_t\Phi$. Given the middle slice $z$, both outer slices are independent with law $M_t(z,\cdot)$ by reversibility. Thus $\mathbb E_2[G\mid z]=|m(z)|^2-X_r$. Its mean vanishes, so
$\mathbb E_\pi(X_r-|m|^2)_+\le e/2$.

Conditionally draw $k=2(r+1)$ such slices $x_i$. Project in $\mathbb R^k$ onto the orthogonal complement of the constant column and the $r$ columns $(\Phi_j(x_i))_i$, using the orthogonal projection $P$. It has trace at least $k/2$. The matrix $G_{ij}=\Phi(x_i)\cdot\Phi(x_j)-X_r$ satisfies $PG=0$. For $i\ne j$, $|P_{ij}|\le1/2$ by the norm of $2P-I$. Put $a_1=1/\rho_1$. Since $m_j=\rho_j\Phi_j$,
$$
 G_{ii}\ge(a_1^2-1)X_r-a_1^2(X_r-|m(x_i)|^2)_+ .
$$
In the trace of $PG$, the expected absolute off-diagonal cost is at most $k(k-1)e/2$. Each replica has marginal $\pi$. Using $0\le P_{ii}\le1$ in the negative term gives
$$
 e\ge \frac{(a_1^2-1)X_r}{2r+1+a_1^2}.                       \tag{12}
$$
This uses the actual two-transition law. Independence of the outer slices without conditioning would give a different Gram experiment.

### 5.2 Two incoming time links isolate one star

We show, uniformly for held $x,y$,
$$
 \mathbb E_2[|\bar Y-b(x,y)|\mid x,y]\ge
 \frac1{2\cdot10^9\sqrt{v_n}\tau^{3/2}}.                    \tag{13}
$$
The mechanism is a signed mixed variation. Select the pair of incoming time links immediately below the endpoints of a middle direction-one spatial edge. Among all the middle stars, only this spatial star contains **both** varied links. The earlier temporal plaquette contributes its back staple. The outgoing temporal stars see no incoming links. No other middle spatial edge joins these two sites at these side lengths.

Fix every other link for now. The selected pair has the exact normalized conditional density $p$ proportional to the exponential of the incident earlier faces, counting their shared face once. Denote by $F$ the sum of the affected deficits without $1/(4v_n)$. It is the sum of two single-variable functions, a constant and
$$
 6\mu(6t)-f_t(|W_5+u|^2),\qquad f_t(q)=\sqrt q\,\mu(t\sqrt q),
$$
where $W_5$ is the sum of the five other staples and $u$ the back staple. We use $f_t'\ge1/12$ on $[0,36]$ for $t\ge.32957$, proved by the one-bond Ward identity and concavity in [the bond paper (8) and proof](WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md#L141).

Take $h=1/(12\sqrt\tau)$, $c_h=\cos h$, $s_h=\sin h$. At a fixed base pair rotate each post independently by angle $h$ about a uniform imaginary unit axis. Since the back staple is a product of the two posts, with one inverted, and a fixed earlier spatial link, in the bond frame the varied staple can be written
$$
 u'=(c_h+s_h A)(c_h+s_h B)u
$$
with independent uniform axes $A,B$ on $S^2$. For example for $u=U^{-1}x_e V$ use right rotations of the posts, invert the first rotation and conjugate the second by the **base** $u$. For fixed base these are independent changes of axes. In the density comparison below the original independent rotations are used, so no moving-frame Jacobian is omitted.

Write $W_5u^{-1}=w_0+w$ with $w$ imaginary. Take perpendicular components relative to $w$, choosing any fixed axis when $w=0$. For $W_5\ne0$ put
$$
 H_*=\frac{-w_0 A_\perp\cdot B_\perp+w\cdot(A\times B)}{|W_5|}.
$$
This bilinear form has zero mean in either argument, $|H_*|\le1$ and $\mathbb E H_*^2=2/9$. On the perpendicular plane its matrix is orthogonal up to the removed length factor, and each axis has second moment $I/3$. Reflecting $B_\perp$ to $-B_\perp$ changes its sign. In $|W_5+u'|^2$ the only part odd under this reflection is $2s_h^2|W_5|H_*$. Indeed the other terms involve only the two parallel coordinates and the constant. The single-post functions vanish against $H_*$ by its two zero means. Pairing reflected samples and using the derivative bound therefore gives, for every scalar $b_0^*$,
$$
 \mathbb E_{A,B}|F(\text{rotated})-b_0^*|
 \ \ge -\mathbb E_{A,B} H_* F(\text{rotated})
 \ \ge |W_5|s_h^2/27 .                                      \tag{14}
$$
For $W_5=0$ the claimed lower bound is trivial. The sign here comes from the deficit.

The sum of the two expected squared log-density gradients is at most $72t$. Indeed Haar integration by parts gives minus the expected Laplacian of $\log p$ in each post, each of its six face characters having Laplacian $-3\chi$. Hence with probability at least $3/4$ the **sum of the gradient lengths** is at most $24\sqrt\tau$. Along simultaneous unit-speed rotations the second derivative of $\log p$ has magnitude at most $28t$ by ten single-post faces of cost two and one double-post face of cost eight. On the good base set the rotated density is at least $e^{-3}$ times the base density, since $24\sqrt\tau h+14th^2<3$. For fixed original rotations Haar is invariant. Integrating (14) over good bases and changing variables gives
$$
 \mathbb E_p|F-b_0^*|\ge(3/4)e^{-3}|W_5|s_h^2/27
                  \ge |W_5|/(500000\tau).                   \tag{15}
$$
This pays the change of the **normalized** pair law. The calculation never treats the two posts as conditionally independent.

To average $|W_5|$, vary one middle spatial link in a transverse spatial staple of this edge, holding the other links fixed. It appears only once among the five, by the distinct elementary squares. Its contribution is an orthogonal image of a unit quaternion and its conditional density is a tilt of parameter $q\le6t$. The Haar mass of a chordal ball of radius $d\le1$ is between $d^3/6$ and $d^3/4$, by radial density $(2/\pi)d^2\sqrt{1-d^2/4}$. Integrating in the cap of radius $(1+q)^{-1/2}$ at the maximum gives
$$
 b_0(q)\ge e^{2q}/[18(1+q)^{3/2}].
$$
Thus the conditional density is at most $265\tau^{3/2}$. If $|W_5|<1/(16\sqrt\tau)$ is possible, the corresponding link values lie in a chordal ball of twice that radius around one such value, of conditional probability less than $1/2$. It follows that $\mathbb E_2[|W_5|\mid x,y]\ge1/(32\sqrt\tau)$.

Take the pairs based on the spatial grid of multiples of four, $m_*=v_n/64$ pairs. No earlier face joins different pairs and no middle star involves two different pairs. Conditional on all remaining links they are independent, and $4v_n\bar Y$ is a constant plus the sum of their $F_i$. Use independent conditional copies $F_i'$ and $Z_i=F_i-F_i'$. For any fixed shift the conditional first absolute moment of the sum is at least $\frac12\mathbb E|\sum Z_i|$. By symmetry insert independent random signs. For fixed coefficients the second and fourth sign moments are $\sum Z_i^2$ and at most $3(\sum Z_i^2)^2$, hence by interpolation the first absolute moment is at least $(\sum Z_i^2)^{1/2}/\sqrt3$. Bound this below by $\sum|Z_i|/\sqrt{3m_*}$. Apply (15) with shift $F_i'$ and then average over the remaining links. After division by $4v_n$ the lower bound is
$$
 \frac{\sqrt{m_*}}{8\sqrt3\,v_n\cdot500000\cdot32\,\tau^{3/2}},
$$
which proves (13). The outer factor $G$ is held fixed in (13), so (12) finishes (11).

### 5.3 A volume-independent lower bound on the first ratio

To see that (11) really grows on the real schedule, even if the largest retained weight is very small, we prove
$$
 \rho_1\ge10^{-22}\tau^{-12}.                                \tag{16}
$$
Use the plaquette character $h$ on a spatial square, $f=h-\pi h$, $g=W\Omega$. In temporal gauge let $B_L$ be the convolution on those four links, $B_R$ on the remainder. Then
$$
 \rho_1\ \ge\
 \frac{\langle gf,(B_L\otimes B_R)gf\rangle}
 {\langle g,(B_L\otimes B_R)g\rangle\int f^2\,d\pi}.
$$
Indeed $\Omega f$ is orthogonal to the top. The squared norm $\int f^2d\pi$ is positive and at most four, or one can keep it in the denominator as below. The first ratio is a maximum on the complement, including possible null modes.

On the four links $1,h$ are orthonormal by Haar integration and are eigenfunctions with eigenvalues $b_0(t)^4,b_1(t)^4$. Here $b_1/b_0=\mu(t)/2\ge1/16$ by monotonicity and $\mu(t)\ge t e^{-2t}$ at $.32957$ from the exponential series and $\int\chi^2=1$. Also $b_1/b_0\le1$. Therefore $B_L\ge (b_1^4/5)|f\rangle\langle f|$ since $\|f\|_{\rm Haar}^2\le5$. Put $G_R=\int g\,dL$, $J_R=\int gf^2\,dL$ where $dL$ is four-link Haar. Positivity of $B_R$ as an operator bounds the numerator below by $(b_1^4/5)\langle J_R,B_R J_R\rangle$. The unmultiplied transfer denominator is at most $e^{8t}\langle G_R,B_R G_R\rangle$ by pointwise positivity.

The eigenfunction equation gives $g=\lambda_0^{-1}W^2(B_L\otimes B_R)g$. With all but one plaquette link held fixed, the positive density proportional to $g$ on that link is thus a mixture of tilts of parameter at most $5t$, from four spatial squares and one convolution factor. Each density is bounded by $216\tau^{3/2}$ by the cap argument. Haar $h$ on this link has real density at most $1/\pi$ (here $\pi$ is the circle constant). Thus $|f|\le 1/(300\tau^{3/2})$ has conditional probability less than $1/2$, giving $J_R\ge G_R/(180000\tau^3)$. Using pointwise positivity of $B_R$ and the cap estimate again gives
$$
 \rho_1\ge [20\cdot288^4\cdot180000^2]^{-1}\tau^{-12}
          > 10^{-22}\tau^{-12}.
$$
This proves (16) without a lower bound on the vacuum density in the whole spatial volume.

On the strip $a_1=1/\rho_1\ge e^{2.9/n}$ by (1). Since $X_r\ge\rho_1^n$, $(r/X_r)^{1/n}-1\le r^{1/n}a_1-1<5(a_1-1)$, using $r^{1/n}-1<10/n$ and $n\ge2^{22}$. The last factor in (11) is therefore at least $1/[5(2r+1+a_1)]$. Consequently
$$
 \frac{v_n}{\Delta}\mathbb E_2|G(\bar Y-b)|
 \ \ge\ \frac{\sqrt{v_n}}{2\cdot10^{32}\tau^{27/2}} .        \tag{17}
$$
For $\rho_1\ge1/2$ one can instead use $(a_1+1)/[5(2r+1+a_1^2)]>1/82000$ in (11), giving $\sqrt{v_n}/(1.64\cdot10^{14}\tau^{3/2})$. This condition holds at any strip point where $A(t,n/2)\le.28$, since $X\le\rho_1^{n/2}D$ and $D<11.29$. The general lower bound exceeds $.4$ for $n\ge2^{128}$ and the stronger one for $n\ge2^{33}$ under its additional pointwise condition. Substitute $\tau\le1+.2\log n$ and use monotonicity beyond those thresholds. The general bound therefore applies also to absolute time averages on any such strip interval. Neither bound implies failure of the signed inequality. For example the mixed component used in (14) is invisible after conditioning on the outer slices and subtracting its conditional mean.

## 6. Remaining test and the physical boundary

At the rank in question a sufficient **unproved** pair on arbitrary strip intervals is
$$
 \frac1w\int_l^u
 \frac{\sum_{j\le r} z_j
    [M_j-M_0+E_j^L-E_0^L]}{\Delta}\,dt\le .4249,\qquad
 \int_l^u\mathcal L_N^L\,dt\le .0020 .                      \tag{18}
$$
To check it, the first part gives mean below $.425$ by (4). A violation would give $U(u)-U(l)>.002083$ with $U(l)<.020928$, hence $\int_I\mathcal L_N>\log(1+.002083/1.020928)>.00203$, contradicting the second part with (4). The tail alternative can instead use $A(u,N/2)\le.28$ at this rank speed. At mean $.4$, §4.1 allows $.30$. If the specific smaller target $.28$ is desired on first failures, one can test (9) on the smaller path. A signed clipped mean at most $.3999$ there together with $\int_{t_{i-1}}^u\mathcal L_s^L\le.0358$ suffices by (4), (7) and (9).

The part still needing a Wilson estimate is the **signed sum of the spatial and temporal excited-minus-vacuum differences** in (3). For the exact $.4$ goal the rank numerator divided by $\Delta$ must average at most $.4$. On the strip $\Delta/v_n<.103/n^4$ by V §4. This constrains the correlation at physical volume scale. Either bulk energy can be much larger. A direct target for first failures alone is to rule out (8) at the slow rank speed, or rule out (10) if both rank speeds are available. The rate cutoff in (4) controls the error for these tests even for a short interval. It does not bound the signed contributions of the retained labels. The spin cutoff, rank cutoff and spatial averaging have three distinct meanings.

**Relation to the earlier filters.** The two-transition law in (2) is a vacuum law. The two-link radial collar heat baths $P_s,Q_s$ in [V (7)–(8)](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L126) act in the short periodic law with the fixed positive link bases of [the rectangular paper](WILSON_RECTANGULAR_CROSSING_AND_TERMINAL_HISTORY_20261227_B5E59E_6F42.md). They are distinct from $M_t$ and the conditional kernels obtained by holding a single endpoint. No operator identification is used. The vacuum block cancellation in V (5)–(7) keeps both starting marginals, including the exceptional part. The comparison of the original local angular integral with the projected low radial history retains the V (8) cost below $.00000278$ in $N^4$ units, including the clipped prefix, high radial modes and the earlier differentiated-character cutoff $J_N=\lceil(8/5)\log N\rceil$. No collar is moved here. Thus $.019996$ for the local angular integral would still fit $.020000$ for the filtered one. The new $L_n$ cut is paid inside (18), without truncating any physical path law.

**Conditional cold implication.** Failure to stay below $.10$ at a rung after a successful preceding rung forces a complete crossing by continuity and the fixed-coupling $.035$ doubling bound. For the initial step use the common-size argument in §4.3. Excluding first failures for every $i$ on one common dyadic base would give, at the same $t_i$, $A(t_i,2N_i)\le.035$ and $A(t_i,4N_i)\le49/6250<1/80$ by [#2850:872–905,922–934](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L872). This would give [#1501:125–141](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125) at base $4M$ with reference length $4\ell$ preserving $a_i=\ell/N_i$. These hypotheses are still open here.

As detailed in [the bond paper §7](WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md#L384), a physical conclusion separately requires taking spatial volume to infinity at fixed cutoff with vacuum normalization, then a common continuum limit of Gram, vacuum and positive-time matrix elements for a dense gauge-invariant family, a uniform rate in physical units and a nontrivial covariant reconstruction with surviving fields. An estimate for finitely many modes or a periodic trace by itself supplies none of these convergence arguments. This paper proves no continuum gap.

## Checks and source scope

I read the local statements on snapshot `93a37b614a9db478c0c6bb958656ff26b6e930a2`, including the displayed roots, and checked the earlier paper formulas against their normalizers. The new arguments are paper proofs. No Lean module, root list or queue entry was changed. Earlier document checks and an earlier queue wait that expired before Lean started give no Lean verification of this paper.

For reproducibility, all strict decimal tests above admit integer checks. For $0\le x\le17$ enclose $e^x$ between its degree-48 Taylor sum and that sum plus $(x^{49}/49!)/(1-x/50)$. In §3 use the two reciprocal bounds for $s$, bracket the square root by adjacent multiples of $10^{-15}$ using squared integers, then check $e^y(kd^4+b^4)>1$ from below for each proposed next upper bound $y$. For $P_y(X)<p$ compare $e^y(1+X)$ with $(1+256\sqrt p)^2$. In §4 raise the two sides of the rank-power comparisons to $5000,1000,1000$ respectively. In §5.3 square the threshold tests and use $\log 2<.694$. I checked these inequalities with rational arithmetic. These checks do not estimate any unmeasured Wilson matrix element.
