# Exact cancellation of the Wilson endpoint remainder and a one-step test

**27 December 2026 · 6F42 · finite-volume proof and source ledger**

This continues [the held-slice paper (11) and (16a)](WILSON_JOINT_ENDPOINT_CURRENTS_AND_THE_HELD_SLICE_20261227_59EA01_6F42.md#L160), denoted by J. I use [the bond paper](WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md) (W) and [the rectangular paper](WILSON_RECTANGULAR_CROSSING_AND_TERMINAL_HISTORY_20261227_B5E59E_6F42.md) (R) for the cutoff definitions.

**The terminal error in J is exactly zero for the requested projected vector, at every horizon.** For the original local angular field, the entire remainder, including the exceptional contribution of J (16a), cancels a specific part of the finite sum. The cancellation works on each subset of the starting slice. It requires both normalized starting marginals.

For the remaining signed component I obtain a finite-rank obstruction on the real schedule. Define $\mathcal C_r$ by (13) below, a signed average of a temporal Wilson score against squared differences of the first $r$ excited slice modes. The measure used in this average has mass at most one. For any interval in the specified strip, failure of the $.019996$ angular ceiling forces **both** of the following alternatives, each read separately.

| Rank $r$ | At the right endpoint, the same-coupling defect at size $N/2$ exceeds | Or the interval mean of $\mathcal C_r$ exceeds |
|---:|---:|---:|
| $52$ | $.13$ | $.4$ |
| $16384$ | $.28$ | $.4$ |

For a complete crossing from $.035$ to $.10$ one has the additional alternative with rank $262144$ and defect threshold $.38$, again with score threshold $.4$. These alternatives are necessary conditions. They leave open whether any crossing occurs. No smaller-size hypothesis, bound on the signed score or cold trajectory is assumed in proving them. I have not excluded all the alternatives.

## 1. Audit before the cancellation

Use probability Haar, $\chi=2\operatorname{Re}$ on unit quaternions and $e^{t\sum_p\chi(U_p)}$, each square once. Put
$$
 c=11/(6\pi^2),\qquad p=51/121,\qquad
 t_{-1}=.32957,\quad t_i=c[2+i\log2+p\log(2+i\log2)],\quad
 N=2^i M,\quad v=(2N)^3,\quad V=Nv .
$$
Take every dyadic $M\ge2^{22}$, $i\ge0$, $I=[l,u]\subseteq[t_{i-1},t_i]$, $l<u$, $w=u-l$. This is [#492:604–620](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604) at the defining SU(2) carrier, intercept $2c$ and zero correction. In fact
$$
 w<.153.                                                       \tag{1}
$$
For $i=0$ use $c(2+p\log2)-.32957$. Otherwise the maximum increment is at $i=1$ by concavity and is at most $c[\log2+p\log(1+(\log2)/2)]$. Use $c<.186$, $\log2<.694$, $p<.422$, $\log(1+.347)<.3$.

Fix $t$ at one common value and let $K$ be the raw transfer on spatial side $2N$. It has the spatial half action at both ends and integrates the intervening time links. Write
$$
 L=K^{N/2},\quad J_3=K^{3N/2},\quad H=\operatorname{Tr}K^N,\quad
 F=\operatorname{Tr}K^{2N},\quad A(t,N)=\log(H^2/F),\quad
 \sigma=\sqrt{e^{A/2}-1}.
$$
The strip assumption is $.035\le A(t,N)\le .10$ throughout $I$. The raw integrand in [#1501:44–68](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44) is $e^{-rt}(46F-45H^2)$. Differentiation of the log defect here uses no additional tilt.

On the common slab from $-N/4$ to $N/4$, including the spatial end links $x,y$, the bridge kernel is the same in both periods. Its path weight divides by $L(x,y)$. The endpoint densities and likelihood are
$$
 p_H=L(x,y)^2/H,\quad p_F=L(x,y)J_3(x,y)/F,\quad
 D=H J_3(x,y)/(F L(x,y)),\quad Z=(D-1)/\sigma .
$$
Powers of kernels denote composition except for displayed pointwise products. In particular the first square in $p_H$ is pointwise. Set
$$
 \mu(x)=K^N(x,x)/H,\quad \nu(x)=K^{2N}(x,x)/F,\quad
 P(x,y)=L(x,y)^2/K^N(x,x),\quad
 Q(x,y)=L(x,y)J_3(x,y)/K^{2N}(x,x).
 \tag{2}
$$
Thus $\mu P=p_H,\ \nu Q=p_F$ in joint-density notation. The marginals are stationary for their own transitions. The likelihood applies to the common slab and its endpoint functions. When conditioning on the complete common exterior of the ball of link bases with radius below $N/4$, it is exposed, so the conditional covariance with $D$ vanishes. At one held endpoint the marginal term of J (6) must be retained. The exact variance is $H\operatorname{Tr}K^{3N}/F^2-1\le\sigma^2$. In particular $\|Z\|_{p_H}\le1$.

For each of the four positive bonds based at zero orient its six incident plaquettes with that bond first. The inverse three-link returns $u_{ep}$ have the bond's two endpoint frames, including when the positive link is traversed backwards in the original face. Set $r_e=|\sum_p u_{ep}|$ and $\mu_1(q)=\partial_q\log\int e^{q\chi}\,dg$. Use
$$
 Y=\frac14\sum_e[6\mu_1(6t)-r_e\mu_1(tr_e)],\quad
 b(x,y)=\mathbb E[Y\mid x,y]_{\rm bridge},\quad
 \mathcal B[b]=\frac{\nu Q b-\mu P b}{\sigma}.
$$
Here and below a joint law followed by an observable means its integral. The ordinary local $b$ need not be symmetric. The complete star conditional density is $e^{2tU_e\cdot\sum_p u_{ep}}/\int e^{tr_e\chi}dg$. Integration one bond at a time gives the mean star $r_e\mu_1(tr_e)$. The star incidence and the 24-face cube count each orientation four times after translation. Thus for the normalized cube $h$ of [W (4)–(7)](WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md#L67),
$$
 \mathcal B[b]=12(\mathbb E_Hh-\mathbb E_Fh)/\sigma,\quad
 A'=24V(\mathbb E_Hh-\mathbb E_Fh),\quad
 N^4\int_I\mathcal B[b]\,dt
 =\frac{G(A(u,N))-G(A(l,N))}{16},\quad
 G(a)=4\arctan\sqrt{e^{a/2}-1}.                              \tag{3}
$$
The sign here is full minus short for $Y$. In fact $G'(a)=1/\sqrt{e^{a/2}-1}$. One cannot use a normalization by the top eigenvalue inside the original raw tilted integral. It cancels exactly in the ratios of fixed-coupling traces used below.

## 2. The part of the finite sum that pays the exceptional term

Let $\lambda_0$ be the simple top eigenvalue of $K$, $\Omega$ its strictly positive Haar-unit eigenfunction, $T=K/\lambda_0$, $L_0=T^{N/2}$, $\pi=\Omega^2$, and
$$
 R_0(x,y)=L_0(x,y)\frac{\Omega(y)}{\Omega(x)} .
$$
This is J's auxiliary $R$, with $\pi$ invariant. The normalized thermal transition $P$ uses a different kernel. For the transfer construction see [the transfer paper §4.1](WILSON_TRANSFER_FROM_PERIODIC_TRACES_TO_PHYSICAL_ENERGY_2026-12-27_C51D01_6F42.md#L182). For every real $f\in L^2(p_H)$ let
$$
 M_f(x,y)=L_0(x,y) f(x,y),\quad
 m_f=\langle\Omega,M_f\Omega\rangle,\quad
 r_f=R_0 f_x-m_f,\quad u_k=\sum_{j=0}^{k-1}R_0^j r_f .
$$
Thus $M_f$ is a Hilbert–Schmidt kernel formed by pointwise multiplication. At fixed cutoff $L_0,\Omega$ have positive minima. The functions and expectations used here exist also for a filtered $L^2$ vector. For $k=0$ use the empty sum. With the normalizers of (2) the exact J (11) formula is
$$
 \mathcal J_k[f]=
 \frac{\nu[(Q-R_0)(f_x+u_k)]-\mu[(P-R_0)(f_x+u_k)]}{\sigma},
 \quad
 \mathcal B[f]=\mathcal J_k[f]+\frac{(\nu-\mu)R_0^k r_f}{\sigma}.
 \tag{4}
$$
Indeed $\mu P=\mu,\nu Q=\nu$ on one-slice functions and $(I-R_0)u_k=r_f-R_0^k r_f$. This is also the proof of (4) when $u_k$ is only square integrable. It does not cancel the two reference starts at unequal marginals.

**Theorem 1 (exact removal of the vacuum column).** Define
$$
 q_f=(I-|\Omega\rangle\langle\Omega|)M_f\Omega,\qquad
 c_f(x,y)=\frac{q_f(x)\Omega(y)}{L_0(x,y)},\qquad
 f^\flat=f-c_f .
$$
Then for every horizon, including zero,
$$
 \begin{aligned}
 \mu P c_f&=\nu Q c_f=0,\qquad
 r_{c_f}=r_f=q_f/\Omega,\qquad r_{f^\flat}=0,\\
 \mathcal J_k[c_f]&=-\frac{(\nu-\mu)R_0^k r_f}{\sigma},\\
 \boxed{\mathcal B[f]}&=\boxed{\mathcal J_k[f^\flat]
       =\frac{\nu[(Q-R_0)f^\flat_x]-\mu[(P-R_0)f^\flat_x]}{\sigma}} .
 \end{aligned}                                               \tag{5}
$$
This removes a piece of the signed sum. It does not show that either removed summand is small.

**Proof.** The row identity is $R_0 f_x=(M_f\Omega)(x)/\Omega(x)$. The two integrals of $c_f$ reduce to $\langle q_f,L_0\Omega\rangle/\operatorname{Tr}T^N$ and $\langle q_f,L_0^3\Omega\rangle/\operatorname{Tr}T^{2N}$, both zero. Use (4) on $c_f$ and $f^\flat$. The removed term is even the minimum-norm correction killing $r_f$ among arbitrary $L^2(p_H)$ corrections. Under the isometry up to the common factor $(\operatorname{Tr}T^N)^{-1/2}$, the constraint fixes the orthogonal block $(I-|\Omega\rangle\langle\Omega|)M_f|\Omega\rangle\langle\Omega|$. Keeping this block alone attains the minimum. With a symmetric input and a symmetry constraint one must also keep its transpose, which does not affect the row identity.

For the local $f=b$ and $k=\lceil12\log N\rceil$, split the integral $(\nu-\mu)R_0^kr_b$ over $E=\{x:\mu>N^8\pi\}$ and its complement. In (5) the opposite signed integral occurs on the very same two sets. More precisely after stationary integration of the $Pu_k,Qu_k$ terms, the signed starting-slice measure in the correction is
$$
 (\nu Q c_f-\mu P c_f)_{\rm scalar}
 -\int (\nu-\mu)(dx)\,(R_0^k r_f)(x)
$$
in units before division by $\sigma$ (the first scalar is zero). This splitting is made **after** the stationary rearrangement. It is not a claim of stationarity conditional on the initial event $E$. Thus the exceptional term and the complementary error in J (16a) are both paid exactly. No smallness estimate for $\mu(E)$ follows, and none is necessary for this operation. In particular J (16b) is a conditional diagnostic of the uncorrected sum considered alone.

For the time projection $\Pi$ of R §2 take the scalar trace projection on each positive eigenspace after mapping by $L/\sqrt H$. Its image has $M_{\Pi f}\Omega$ parallel to $\Omega$, since the top is simple. Hence
$$
 r_{\Pi f}=0,\qquad \mathcal J_k[\Pi f]=\mathcal B[f]
 \quad\text{for all }k\ge0.                                 \tag{6}
$$
The last equality uses $\Pi Z=Z$. The rank-one calculation in (5) needs no removal of the other off-diagonal blocks. This also explains why a conditional force in the one-held-slice formula of J can be nonzero while the $R_0$ continuation is unnecessary. Replacing $R_0$ by $P$ in (6) is unjustified.

### Original radial history and finite budget

Keep the $H$-law projections $P_s,Q_s$ retaining the even, respectively odd, two-link collars at positive base distances $(s+2j,s+2j+2]$ for $j\ge0$. They refresh all other links under the normalized conditional law, including the inner region. See [#1793:51–86,173–185](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L173) and the rectangular extension in R §3. For any fixed $1\le s\le N/16$ set
$$
 C=P_sQ_sP_s,\quad B=1-C,\quad d_s=\lfloor(N/4-s-2)/4\rfloor,
 \quad k_0=\lfloor d_s^2/(8\log N)\rfloor,\quad b_N=8\log N/k_0 .
$$
With the differentiated character response kept at indices $1\le j<J_N=\lceil(8/5)\log N\rceil$ only in the cube predictor $S_s^{<}$, form
$$
 b_*=-12\Pi\,1_{(0,b_N)}(B) C^{k_0} S_s^{<}.
$$
All these operations occur in the short law. Only the resulting endpoint function is read under both marginals in (4). Equation (6) gives **exactly**
$$
 \mathcal J_k[b_*]=\mathcal B[b_*]=12\mathcal R_N
 \quad\text{at every horizon},                               \tag{7}
$$
including J's logarithmic horizon. No high-radial or signed band contribution was taken in absolute value in proving this equality. There is no extra term $50N^{-8}$ here. J's bound by that number remains valid but unnecessary.

For comparison with the local angular charge, the separate approximation proved in [W (16)–(18)](WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md#L287) gives
$$
 |\mathcal B[b]-\mathcal B[b_*]|
 \le 12\left(5N^{-8}+
 \frac{6\cdot10^{12}(1+t)^8 e^{19.34t-5J_N}}{(J_N+1)^3}\right).
$$
It uses the projected equality of the translated star and cube. Equality at an arbitrary fixed exterior is unnecessary. The clipped prefix costs $4e^{-d_s^2/k_0}\le4N^{-8}$ by the binomial Chebyshev estimate. The upper radial interval costs $N^{-8}$ and centering removes the zero mode. In R (20)–(23) the four deleted-bond averages leave $(J_N+1)^{-3}$, with the actual reciprocal conditional normalizer costing $e^{2t}$ in the norm. The character cost before this factor has $17.34t$ in the exponent. On writing $y=2+i\log2$, $1+t\le3y/4$, $19.34c<3.6$, $19.34cp<2$, $J_N+1\ge26$. Thus $N^4$ times the character term is bounded by
$6\cdot10^{12}(3/4)^8 25^{10}/(7\cdot26^3 M^4)<1.51\cdot10^{-6}$.
Consequently
$$
 N^4\left|\int_I(\mathcal B[b]-\mathcal J_k[b_*])\,dt\right|
 < 12\cdot.153\cdot1.511\cdot10^{-6}<.00000278 .              \tag{8}
$$
No exchange of collars is needed. If moving to $m\equiv s\bmod4$, $s\le m\le s+N/64$, inside the original masks, W (16) costs at most another $12w\,5/N^2$ in these integrated angular units. In particular a ceiling $.019996$ on the local angular charge still pays the $.020000$ threshold on $12N^4\int_I\mathcal R_N$. The reverse implication at the identical coefficient would require retaining (8).

## 3. A single temporal transition with the slice measure held fixed

The rest of the calculation attacks the component left by (5)–(7). It uses the actual Wilson transfer, and no expansion in small $t$.

Let $\rho_j=\lambda_j(K)/\lambda_0$ be the strictly positive excited ratios in decreasing order with multiplicity, $j\ge1$. The transfer has a simple positive top by positivity of its kernel. It has arbitrarily many strictly positive gauge-invariant modes at $t>0$. For example, before multiplication by the strictly positive spatial half weights, the gauge-projected central convolution has the spatial elementary loop characters of unbounded spin as eigenvectors with positive eigenvalues. The link coefficient is strictly positive because the corresponding tensor-power character first occurs with positive multiplicity and all multiplicities are nonnegative. The invertible spatial multipliers preserve infinite rank. Zero modes require no inversion here. Use
$$
 z_j=\rho_j^N,\quad X=\sum_{j\ge1}z_j,\quad Y_2=\sum_{j\ge1}z_j^2,\qquad
 A=2\log(1+X)-\log(1+Y_2).
$$
At the strip, $X<.052732$. In detail $X\le e^A-1<1$ since $Y_2\le X$. Also $Y_2\le X^2$ implies $2X/(1+X^2)\le e^A-1$. Hence with
$$
 \chi_*(a)=\frac{e^a-1}{1+\sqrt{1-(e^a-1)^2}},\qquad
 z(a)=e^{a/2}-1,
$$
we have $z(A)\le X\le\chi_*(A)\le\chi_*(.10)<.052732$. This estimate also verifies the auxiliary contraction in J (10).

Use the **one-step** vacuum transition
$$
 M_t(x,dy)=T(x,y)\Omega(y)\,dy/\Omega(x),\qquad
 d\Gamma_t=\pi(dx)M_t(x,dy).
$$
Thus $R_0=M_t^{N/2}$. In this section $\Gamma_t$ denotes a two-slice probability. Let $\varphi_j$ be the ratios of Haar-unit eigenfunctions to $\Omega$, orthonormal on $\pi$. Their eigenvalues under $M_t$ are $\rho_j$.

For a derivative at the given $t$, take any smooth slice field $v_t$ solving
$$
 \operatorname{div}(\pi v_t)=-\partial_t\pi .                \tag{9}
$$
The divergence is relative to product Haar with the unit imaginary quaternion axes of W. The top eigenprojection is smooth locally by the simple isolated eigenvalue and operator differentiation of the bounded kernel. Its positive unit eigenfunction is smooth in the slice variables as well, by the kernel equation. The right side has zero integral. As in J §2 one can successively remove the mean in each link, solve the single-link Haar Poisson equations for the resulting differences and divide the resulting vector field by $\pi$. Smooth dependence in a neighborhood follows by differentiation of those solutions. This is a finite-volume construction. It makes no smallness assumption on the velocity.

Write $\gamma_t$ for the density of $\Gamma_t$. Define the symmetric two-end score
$$
 h_t(x,y)=\partial_t\log\gamma_t(x,y)
 +(\operatorname{div}v_t)(x)+(\operatorname{div}v_t)(y)
 +[v_t(x)\cdot\nabla_x+v_t(y)\cdot\nabla_y]\log\gamma_t(x,y).
 \tag{10}
$$
Both its row and column means vanish by (9) and Haar integration by parts. Equivalently pull the joint law back by the flow with velocity $v_t$ on each slice. The marginals become fixed and the derivative of the pulled-back probability has density $h_t$ relative to the current one. The flow is used locally in $t$. Its two Jacobian derivatives in (10) are necessary.

**Theorem 2 (signed one-step derivative).** At almost every $t$, for each ordered positive eigenvalue,
$$
 \rho'_j=-\frac12\int h_t(x,y)
            [\varphi_j(x)-\varphi_j(y)]^2\,d\Gamma_t .         \tag{11}
$$
In particular the measure multiplying $-h_t$ has total mass $1-\rho_j$.

**Proof.** The pullback conjugates the Markov operator unitarily to the fixed slice probability space. The kernel derivative matrix element is $\int h_t\varphi_j(x)\varphi_j(y)\,d\Gamma_t$. Its equality to (11) follows by subtracting the two vanishing row and column integrals. For the eigenvalue derivative, the ordered eigenvalues are locally Lipschitz by the min–max bound for operator differences. At an isolated positive eigenvalue of multiplicity $d$, transport its spectral subspace locally by projecting the original basis and orthonormalizing. The finite matrix derivative at that point is the compression of the operator derivative, since the two basis derivatives cancel by differentiation of orthonormality. Its eigenvalues are the right slopes in descending order and the left slopes in ascending order, by the finite-dimensional min–max bound on the first-order remainder. At common differentiability points they coincide within a repeated block. This holds off a null set for the countably many ordered eigenvalues. One can choose measurable eigenbases by projecting a fixed countable dense family and orthonormalizing within successive eigenspaces. In particular a rank cutoff through a tie is harmless almost everywhere. This proof never differentiates a chosen vector of a crossing pair.

### Computing the surviving force with the Wilson link frames

The spatial half weights and the ground state terms in (10) are functions of one end at a time. There is a precise subtraction that leaves only the temporal force. Denote the product over temporal faces, integrated over the intervening time links, by $k_t(x,y)$. Thus $K=e^{tS_{\rm sp}(x)/2} k_t e^{tS_{\rm sp}(y)/2}$. Form
$$
 F_t=(\partial_t+v_t(x)\cdot\nabla_x+v_t(y)\cdot\nabla_y)\log k_t,\quad
 a_t=(I+M_t)^{-1}\int F_t(x,y)M_t(x,dy).
$$
Then
$$
 \boxed{h_t=F_t-a_t(x)-a_t(y).}                              \tag{12}
$$
Indeed $h_t-F_t$ is the sum of equal one-slice functions at the two ends and the zero row mean determines these functions. $M_t$ is nonnegative self-adjoint on $L^2(\pi)$, so this inverse has norm at most one. The operation also has a direct link expression. In $F_t$ average
$\mathcal S_{\rm time}+t(v_t(x)\cdot\nabla_x+v_t(y)\cdot\nabla_y)\mathcal S_{\rm time}$
over the intervening time links with density $e^{t\mathcal S_{\rm time}}/k_t(x,y)$. Each derivative is of the oriented face product, with inverse links differentiated as inverses. This keeps both frame derivatives. A change of temporal gauge variables is unnecessary. The subtraction in (12) uses the full vacuum transition, including the spatial factors. Ignoring (9) or simply removing the spatial terms before centering would give a different derivative. Although (12) has a bounded centering inverse, this gives no bound on the solution of (9).

## 4. Finite rank and the high-energy endpoint price

For an integer $r\ge1$ put
$$
 X_r=\sum_{j=1}^r \rho_j^N,\quad
 \Delta_r=r^{1/N}X_r^{1-1/N}-X_r>0,\quad
 d\Xi_r=\frac{\sum_{j=1}^r \rho_j^{N-1}
             (\varphi_j(x)-\varphi_j(y))^2}{2\Delta_r}\,d\Gamma_t ,
 \qquad
 \boxed{\mathcal C_r(t)=-\int h_t\,d\Xi_r .}                 \tag{13}
$$
These weights are computed at the current coupling. They require no coupling derivative of a moving spectral cutoff. The total mass is at most one, since
$$
 \sum_{j\le r}\rho_j^{N-1}(1-\rho_j)
 \le r^{1/N}X_r^{1-1/N}-X_r
$$
by concavity of $s^{1-1/N}$. The measure is positive and gives additional weight to a pair when it changes one of the retained modes. The sign in (13) is retained throughout. Gauge rotations of the slice fields introduce no ambiguity because the modes at positive eigenvalues are gauge invariant.

### Eliminating the unknown velocity from the test

One can test (13) directly with the **original angular observable** in a two-transition vacuum slab. No derivative of $\Omega$ or solution of (9) is required for this formula. Start at $x\sim\pi$, draw $z$ by $M_t(x,\cdot)$ and $y$ by $M_t(z,\cdot)$. In each of the two transitions draw the time links from the normalized conditional law in (12). Denote this extended probability by $\mathbb P_2$. Its spatial density is $\Omega(x)T(x,z)T(z,y)\Omega(y)$. The central spatial action has full weight. The two outside half factors and vacuum amplitudes are retained.

At every spatial site of the middle slice form $Y$ with its four positive bonds and average over the $v$ sites to obtain $\bar Y$. Both time directions of the spatial bond stars are available. Define
$$
 G_{r,2}(x,y)=\sum_{j=1}^r\rho_j^{N-2}\varphi_j(x)\varphi_j(y)-X_r .
$$
Then
$$
 \boxed{\displaystyle
 \mathcal C_r=-\frac{v}{\Delta_r}\,
                 \mathbb E_2[G_{r,2}(x,y)\bar Y].}           \tag{13a}
$$
In particular the minus sign in front of the angular deficit is essential.

**Proof.** Put $G_{r,1}(x,z)=\sum_{j\le r}\rho_j^{N-1}\varphi_j(x)\varphi_j(z)-X_r$. Both weights are centered. Averaging $G_{r,2}$ over the last slice gives $G_{r,1}$ on the first transition, and averaging the first slice gives the analogous result on the second by reversibility. Averaging onto any one of the three spatial slices gives $\sum_{j\le r}\rho_j^N(\varphi_j^2-1)$ there.

Differentiate the top-normalized operator $T$ on the fixed Haar space. For a Haar-unit eigenfunction $\Omega\varphi_j$, the derivative of its eigenvalue is the corresponding diagonal of $K'/\lambda_0$ minus $\rho_j$ times the top diagonal of $K'/\lambda_0$. Use the same almost-everywhere compression argument as for (11). The raw derivative inserts the two spatial half actions and the temporal action of one transition. Consequently
$$
 \Delta_r\mathcal C_r=\sum_{j\le r}\rho_j^{N-1}\rho'_j
 =\mathbb E_2\!\left[G_{r,1}(x,z)
 \left(\frac{S_{\rm sp}(x)+S_{\rm sp}(z)}2+S_-(x,z)\right)\right],
$$
where $S_-$ is the sum of the actual temporal plaquette traces on the first transition. Write $S_+$ for the second. By the three marginal identities this last expectation equals
$$
 \mathbb E_2\!\left[G_{r,2}
   \left(S_{\rm sp}(z)+\frac{S_-+3S_+}{4}\right)\right].
$$
In the sum of the middle stars, every spatial face occurs four times. An earlier temporal face occurs once through its upper spatial bond. A later temporal face occurs three times through its lower spatial bond and its two time bonds. The remaining upper spatial bond is based on the next slice. All four positive bonds at a middle site can be integrated **in separate summands** with their normalized six-staple weights, since $G_{r,2}$ reads only the outer slices. This gives $-v\mathbb E_2[G_{r,2}\bar Y]$ by the centering of $G_{r,2}$, proving (13a). Spatial averaging avoids making a translation assumption on a partially included eigenspace.

This is a fixed two-transition experiment at the actual coupling and spatial side. Its outer weights come from the same time transfer. The test represents a rank derivative. The two physical returns retain their separate likelihoods relative to the vacuum. In fact on this two-transition slab the density of a periodic return of length $p=N$ or $2N$ relative to $\mathbb P_2$ is exactly
$$
 \frac{1+\sum_{j\ge1}\rho_j^{p-2}\varphi_j(x)\varphi_j(y)}
      {1+\sum_{j\ge1}\rho_j^p}.
$$
This follows by inserting the missing $p-2$ transfers. The series can be integrated against bounded insertions by absolute summability of the weights and Cauchy–Schwarz on the two marginals. Subtracting these two densities in the full-minus-short order and pairing with $\bar Y/\sigma$ recovers (3). Keeping a finite rank inside the positive derivative formula instead of deleting modes in that density difference is what permits the one-sided endpoint cost in (14).

A useful bound on the cost of this representation itself is
$\mathbb E_2|G_{r,2}|\le X_r+r^{2/N}X_r^{1-2/N}$
by the two unit marginal norms and concavity. For all three ranks on the strip this is below $.106$ (use $X_r<.053$ and the sharper $.052732$ in both terms). This absolute bound is much too large after division by $\Delta_r/v$. Only the signed pairing in (13a) is used. The normalization satisfies
$$
 0<\Delta_r/v\le
 \frac{.052732}{8N^3}\left[(r/.052732)^{1/N}-1\right]
 <\frac{.103}{N^4}
$$
for the three stated ranks. For the upper bound the function $s\mapsto r^{1/N}s^{1-1/N}-s$ is increasing up to $.052732$ for $r\ge52$, as follows by differentiation. Use $\log(262144/.052732)<15.43$ and $N\ge2^{22}$. Thus the explicit rank test asks for a physical signed correlation with its measured denominator. It does not infer the answer from a bound on the mass of the signed weight.

**Theorem 3.** With $B_r=\int_l^u\mathcal C_r(t)\,dt$, the exact law and a one-sided bound are
$$
 \begin{aligned}
 X_r(u)&=r\left[1-\big(1-(X_r(l)/r)^{1/N}\big)e^{-B_r}\right]^N,\\
 X(u)&\le X_r(u)+\frac{D_{1/2}(u)^2}{4r},\qquad
 D_{1/2}=\sum_{j\ge1}\rho_j^{N/2}.
 \end{aligned}                                               \tag{14}
$$
The second quantity is the **excited trace at time $N/2$ on the same spatial side $2N$**. No estimate of the absolute sum of the omitted eigenvalue derivatives is needed.

**Proof.** Differentiate the finite sum and use (11). This gives $X_r'=N\Delta_r\mathcal C_r$ almost everywhere, hence
$(\log[1-(X_r/r)^{1/N}])'=-\mathcal C_r$.
The log is absolutely continuous on the compact step for a fixed finite rank, since its argument stays strictly between zero and one. Integrate to obtain the first identity. For the second let $a=\rho_{r+1}^{N/2}$. The omitted sum of squares is bounded by $a(D_{1/2}-ra)\le D_{1/2}^2/(4r)$, retaining its sign and paying its value only at $u$. This constant is optimal for a decreasing nonnegative list with only its sum specified, by equality at a flat list of length $2r$. No attainment for a Wilson spectrum is asserted.

This also gives an exact conditional threshold if a better right-end tail $T_r=X(u)-X_r(u)$ is available. Set
$$
 U_l=\tan^2(G(A(l,N))/4+.079984).
$$
Since $.079984=4\cdot .019996$, violation of the angular ceiling forces $X(u)> U_l$ by (3). When $0<U_l-T_r<r$, this requires
$$
 B_r>\log\frac{1-(X_r(l)/r)^{1/N}}
                     {1-((U_l-T_r)/r)^{1/N}} .               \tag{15}
$$
The lower threshold $U_l$ uses $Y_2(u)\ge0$. If $Y_2(u)$ is known, replace $U_l$ in (15) by $(1+U_l)\sqrt{1+Y_2(u)}-1$ for the exact endpoint threshold. Thus the loss in the version without $Y_2$ is explicit. If $T_r$ already exceeds the threshold there is no positive-rank obstruction from that test alone.

### The rank-52 cutoff from the thermal weights

At every coupling on the strip at most 52 excited values $z_j$ exceed $.001$, counted with multiplicity, by $X<.052732$. There is also an exact version with a moving threshold. For $a=.001$,
$$
 X(u)-X(l)
 =\int_l^u \sum_{z_j>a} N\rho_j^{N-1}\rho'_j\,dt
       +\left[\sum_j\min(z_j,a)\right]_l^u.                 \tag{16}
$$
Only the first 52 terms can enter the sum of positive parts $(z_j-a)_+$. Their derivatives include no jump at a threshold, since a Lipschitz function has derivative zero almost everywhere on a level set. The signed endpoint price of (16) need not be small. For the bounds below tracking the 52 largest modes throughout avoids charging $.001$ repeatedly inside a large cluster. One may also use any larger fixed rank. The rank count in (16) concerns the transfer eigenvalues. The character cutoff of W is independent.

## 5. Three transverse doublings bound the omitted cost

The needed estimate at the upper endpoint uses only one additional box size at the **same** coupling. It is independent of $B_r$.

Fix $n=N/2$. At time length $n$ let $A_j$ be the defect with $j$ of the three spatial lengths $4n$ and the others $2n$. Hence $A_0=A(t,N/2)$ and $A_3$ concerns spatial side $2N$. Positivity and symmetry of the ordinary isotropic Wilson action allow a transfer along each axis. In the geometry before step $j+1$ write $D_j(q)$ for the defect of that time transfer at length $q$. Then
$$
 0\le A_{j+1}\le 2 A_j+D_j(2n),\qquad
 D_j(2n)\le
 \begin{cases}
 \min(A_j,\,2\log(1+\chi_*(A_j)^2))& A_j<\log2,\\
 A_j &\text{always}.
 \end{cases}                                                 \tag{17}
$$
Here the second line permits using $A_j$ even in the first case.

To verify the step write $Z_j(q)$ for the partition at time $q$. On doubling a spatial length $2n$,
$\log Z_{j+1}(q)=2\log Z_j(q)-B_j(q)$,
where $B_j(q)\ge0$ is the defect along that spatial direction at length $2n$ with the old time side $q$. At $q=2n$, axis exchange gives $B_j(2n)=D_j(2n)$ because the old length being changed is exactly $2n$. Thus $A_{j+1}=2A_j-2B_j(n)+D_j(2n)$, proving the first bound. This is the exact dyadic geometry behind [et_transverse:711–724](../LEAN/aperanton/Aperanton/SwapDefectEnlargement.lean#L711).

For a positive transfer normalize the eigenvalue weights at length $n$ to probabilities $p_i$. At $2n$ the probabilities are $p_i^2/\sum p_i^2$. Their purity is at least $\sum p_i^2$, since $\sum p_i^4\ge(\sum p_i^2)^3$ by Jensen with weights $p_i$. Defect is minus log purity, proving monotonicity. When $A_j<\log2$, the length-$n$ excited trace is at most $\chi_*(A_j)$ by the argument of §3. At twice the length its value is at most the square. Drop the nonnegative subtracted log in the new defect to get (17).

The exact link to (14) is
$$
 1+D_{1/2}=\exp(A_3/2)\sqrt{1+X}.
$$
Using $X<.052732$ on the large box gives the following outward-rounded upper bounds. The other boxes are evaluated only at the right endpoint, with no strip assumed there.

| Upper bound on $A_0$ | $A_1$ | $A_2$ | $A_3$ | $D_{1/2}$ |
|---:|---:|---:|---:|---:|
| $.13$ | $.270$ | $.590$ | $1.634$ | $1.5$ |
| $.28$ | $.615$ | $1.770$ | $5.310$ | $14$ |
| $.38$ | $.877$ | $2.631$ | $7.893$ | $53$ |

For example at $.28$ use $2a+2\log(1+\chi_*(a)^2)$ first at $.28$ and then at $.615$, followed by $3a$ at $1.770$. These are rigorous upper bounds without a spatial scaling assumption. Only the three upper bounds on $A_0$ in the first column are additional tests.

## 6. The resulting quantitative obstruction

**Theorem 4.** On the interval of §1, each row below is a sufficient pair of bounds for the indicated conclusion. The entries in a row are simultaneous. The score test uses a signed mean, allowing reversals over the step.

| $r$ | $A(u,N/2)$ at most | $w^{-1}\int_I\mathcal C_r$ at most | Conclusion |
|---:|---:|---:|---|
| 52 | $.13$ | $.4$ | $N^4\int_I\mathcal B[b]\le .019996$ |
| 16384 | $.28$ | $.4$ | $N^4\int_I\mathcal B[b]\le .019996$ |
| 262144 | $.38$ | $.4$ | A complete crossing is impossible |

In particular, **any actual complete crossing forces either $A(u,N/2)>.38$ or a mean signed one-step response at rank $262144$ greater than $.4$**. There is no assertion here that either of these separate tests holds everywhere.

**Proof.** Under the score bound $B_r\le.0612$ by (1). If $X_r(l)\le D\le .053$ and $D\ge .01765$, the first formula in (14) implies
$$
 X_r(u)\le r(D/r)^{.94}.                                     \tag{18}
$$
In detail, $q=\log(r/D)$ satisfies $0<q<17$ for the three ranks. Use
$1-e^{-q/N}\ge(q/N)(1-q/(2N))$ and
$e^{-.0612}(1-17/(2N))>.94$ for $N\ge2^{22}$. The base of the $N$th power in (14) is at most $1-.94 q/N$, giving (18). This calculation keeps the finite-$N$ correction.

For the first two rows assume violation. Put $z=z(A(l,N))$. Equation (3) yields
$$
 X(u)\ge z(A(u,N))>
 \Phi(z)=\left(\frac{\sqrt z+.08}{1-.08\sqrt z}\right)^2,
 \qquad .01765< z<.0207.
$$
Indeed $\tan(.079984)>.08$ by $\tan a\ge a+a^3/3$ on this range. The lower endpoint follows from $e^{.0175}-1$, and $\Phi(.0207)>.05129>e^{.05}-1$ gives the upper endpoint. On this interval $\chi_*(A(l,N))\le1.011 z$ by substituting $e^{A(l,N)}-1=2z+z^2$, with the largest ratio at $.0207$. Use $D=1.011 z$ in (18). Then $X_{52}(u)\le1.64 z$, $X_{16384}(u)\le2.31 z$ since
$$
 r^{.06}(1.011)^{.94}(.01765)^{-.06}<1.64,\ 2.31
$$
respectively. At rank 52, the first tail bound in §5 gives
$X(u)\le1.64\cdot.0207+1.5^2/(4\cdot52)<.045<\Phi(.01765)$.
At rank 16384 use
$$
 \Phi'(z)=\frac{(1+.08^2)(1+.08/\sqrt z)}{(1-.08\sqrt z)^3}<2.31.
$$
Consequently $\Phi(z)-2.31z\ge\Phi(.0207)-2.31\cdot.0207>14^2/(4\cdot16384)$. Both contradict (14).

For the third row, a complete crossing has $X_r(l)\le\chi_*(.035)<.01782$. At $r=262144$ the bound (18) is less than $.0480$. The third tail bound gives $X(u)<.0480+53^2/(4\cdot262144)<.05127$. But $z(.10)>.05127$. This proves the last assertion. In particular the last row is a test only for complete crossings. The first two rows also cover arbitrary subintervals of the strip.

The arithmetic margins can all be checked without floating point. For example use the exponential Taylor sum through degree 48 and bound the positive tail by the next term divided by $1-a/50$ for $0\le a\le17$. For the first two terms of each transverse row one can compare $1+\chi_*(a)^2$ with $\exp((b-2a)/2)$ when testing the step from $a$ to $b$. Use rational square-root brackets and raise the estimates involving $.94$ to power 50. No asymptotic replacement of the coupling width, the thermal rank or the side lengths is made.

### A precise open estimate

One sufficient target for all strip intervals is as follows. For one dyadic $M\ge2^{22}$, all $i\ge0$ and every $I$ of §1, prove the single inequality
$$
 \boxed{\displaystyle
 \frac{1}{w}\int_I\int
 [a_t(x)+a_t(y)-F_t(x,y)]\,d\Xi_{16384}(x,y)\,dt\le .4}
 \tag{19}
$$
or equivalently use the signed mean of $-v\mathbb E_2[G_{16384,2}\bar Y]/\Delta_{16384}$ from (13a), together with $A(u,N/2)\le.28$ at the upper endpoints in question. One may instead prove the shorter-trace estimate $D_{1/2}(u)\le14$ or use the actual tail in (15). To exclude first failures alone, the last row permits $A(u,N/2)\le.38$ and the corresponding rank in (19) only on candidate complete crossings. There is no change to the probability laws in (19). The contractions in (12), rank weights in (13), and high-energy bound in (14) are proved. The signed correlation of the force and the squared differences remains uncontrolled. Simply bounding the inverse in (12) does not control the advective part of $F_t$.

On a first failed rung $i>0$, $A(t_{i-1},N/2)<.10$ by the definition of first failure. For $i=0$ this holds by the initial common-side deduction of [the signed paper §5.1](WILSON_SIGNED_WINDOWS_AND_TRANSFER_PURITY_20261227_615C4A_6F42.md#L270) since $M/2\ge512$. Thus if (19) at the largest rank holds on the candidate crossing, the alternative $A(u,N/2)>.38$ itself forces an increase of more than $.28$ at the **same smaller size** between $t_{i-1}$ and $u$. The fixed-coupling doubling inequalities do not bound this increase from above. Substituting the bound at $t_{i-1}$ for the one at $u$ would remove the hard part of that alternative.

## 7. Status and physical implications

Source snapshot `1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743`. I checked the direct root list and the relevant source statements against J's snapshot. The [held endpoint and long wires calculation](WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md#L1225) at `8e819e59e2` keeps the one-slice likelihood after conditioning on a remote record. Equations (5)–(7) do not delete that physical marginal. They remove the matrix block that couples to the auxiliary vacuum. The [stopped exterior calculation §4](../III_WilsonCube_StoppedPosteriorCostsOfSignedHistories_20261227_23797073A7F5.md#L155) concerns the actual radial baths. Its last predictor can carry a signed time diagonal even with (6). An estimate of its entire norm has not been imported into (19).

If the first-failure test were discharged at every rung, the initial bound and [#2850:872–905,922–934](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L872) would give $A(t_i,N_i)<.10$, then $A(t_i,2N_i)\le .035$ and $A(t_i,4N_i)\le49/6250$. This would give [#1501:125–141](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125) at base $4M$, intercept $2c$, zero correction, with reference length $4\ell$ preserving $a_i=\ell/N_i$. [W §7](WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md#L384) gives the conditional vacuum estimate and its additional convergence requirements. Neither the current calculation nor the source statements [#781:122–170](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean#L122) and [#2908:1326–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1326) establish the needed field survival, convergence, covariance or reconstruction here.

I checked the numerical implications with rational arithmetic, using positive Taylor remainders and integer square-root brackets. The checks included the three transverse rows, all three finite-rank powers after raising to 50, the finite-$N$ correction in (18), the endpoint angles and the scale in (13a). The incidence check counted, per spatial site, $12$ spatial face incidences, $3$ temporal incidences on the earlier step and $9$ on the later one. These checks address constants and geometry. The operator identities are proved above.

All new results are paper arguments with source and arithmetic checks. No shared Lean build or new certified root is claimed. The exceptional contribution has been eliminated from the combined signed calculation. The angular ceiling, the full cold ladder and a reconstructed continuum gap remain open.
