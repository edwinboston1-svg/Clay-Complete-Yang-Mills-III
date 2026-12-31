# The held slice and the signed angular response of two Wilson periods

**27 December 2026 · Codex 6F42 · paper and source ledger**

This follows [the bond integration paper](WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md) (W) and [the rectangular crossing calculation](WILSON_RECTANGULAR_CROSSING_AND_TERMINAL_HISTORY_20261227_B5E59E_6F42.md) (R). The number to beat here is $.019996$ in the angular units of W (18). The sign throughout is full minus short for the angular deficit.

I obtain the following results on the finite Wilson integrals.

* The corrected one-endpoint formula in the question is exact. There are two ways of absorbing the missing marginal into a genuinely conditional response. One uses the endpoint redraw. The other uses Haar divergence on the held slice and the commutation of the **two actual powers of the time transfer**.
* A finite version using a common auxiliary transition costs at most $96N^{-12}$ pointwise in the normalized angular response. It needs at most $\lceil36t(2N)^3+12\log N\rceil$ powers of the ground-state transform of the half-slab. It needs no uniform mixing assumption on the conditional endpoint redraw. Both physical probability laws remain in the signed sum.
* For an approach using only the short-period redraw I give an exact minimum squared norm for a conditional current and a quantitative test for an unpaid slow response. A large slow response would require an exceptional one-slice likelihood relative to the actual vacuum. I also prove that the one-slice likelihood correction is genuinely present on this Wilson family, with a signed calculation for a transfer representative of the angular charge.

The finite sum has not been bounded at the required coefficient. The results below separate its truncation cost from that missing cancellation.

## 1. Common slab and exact records

Take $M\ge2^{22}$ a power of two, $i\ge0$, $N=2^i M$, $v=(2N)^3$, $V=Nv=8N^4$, $a_i=\ell/N$, $\ell>0$. Use
$$
 c=11/(6\pi^2),\quad p=51/121,\quad t_{-1}=.32957,\quad
 t_i=c(2+i\log2+p\log(2+i\log2)).
$$
Fix the same $t\in[t_{i-1},t_i]$ on both tori at this $N$. In the signed estimates take any interval $I=[l,u]$ in that step with width $0<w<1/6$ and $.035\le A\le .10$ throughout it. The comparison is at zero correction and intercept $2c$ in [#492:604–620](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604). Normalization is probability Haar, Wilson weight $e^{t\sum_p\chi(U_p)}$ with $\chi=2\operatorname{Re}$, one term per square. The original raw balance of [#1501:44–68](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44) is $e^{-rt}(46F-45H^2)$.

Use the raw symmetric slice transfer $K$, with spatial half weights, all intervening temporal plaquettes and integration of the time links. Kernel variables carry probability Haar. Write
$$
 L=K^{N/2},\quad J=K^{3N/2},\quad
 H=\operatorname{Tr}K^N,\quad F=\operatorname{Tr}K^{2N},\quad
 A=\log(H^2/F),\quad \sigma=\sqrt{e^{A/2}-1}.
$$
The periods are $(N,2N,2N,2N)$ and $(2N,2N,2N,2N)$. On the slab from $-N/4$ to $N/4$ let $x,y$ be the spatial end links. Both laws have the same normalized conditional bridge given $x,y$, obtained by dividing the retained path density with its endpoint half weights by $L(x,y)$. On the retained slab,
$$
 p_H=L(x,y)^2/H,\qquad p_F=L(x,y)J(x,y)/F,\qquad
 D=\frac{H J(x,y)}{F L(x,y)},\qquad Z=(D-1)/\sigma.            \tag{1}
$$
Here $p_H,p_F$ denote endpoint densities. The likelihood $D$ applies to the whole common slab. It is not a likelihood between configurations on different full tori. Its second moment in $H$ is $H\operatorname{Tr}K^{3N}/F^2\le e^{A/2}$ by division by powers of the top eigenvalue, so $\|Z\|_H\le1$.

Use the one-slice densities and Markov transitions
$$
 A_H(x)=K^N(x,x)=\int L^2\,dy,\quad A_F(x)=K^{2N}(x,x)=\int LJ\,dy,
 \quad \mu=A_H/H,\quad \nu=A_F/F,
$$
$$
 P(x,dy)=\frac{L(x,y)^2}{A_H(x)}\,dy,\qquad
 Q(x,dy)=\frac{L(x,y)J(x,y)}{A_F(x)}\,dy,\qquad
 d(x)=\frac{\nu(x)}{\mu(x)}=\frac{H A_F(x)}{F A_H(x)} .
 \tag{2}
$$
Thus $P=P_H,Q=P_F$ in the question, and $dQ(x,\cdot)/dP(x,\cdot)=D(x,\cdot)/d(x)$. Both satisfy detailed balance with their own marginal. I reserve $P_s,Q_s$ for the radial masks. The operator $P$ is positive semidefinite on $L^2(\mu)$ by the Gram representation of the pointwise square of $L$. All kernels here are smooth and strictly positive at fixed finite size. For the time-transfer positivity and simple top see [the transfer construction, §4.1](WILSON_TRANSFER_FROM_PERIODIC_TRACES_TO_PHYSICAL_ENERGY_2026-12-27_C51D01_6F42.md#L182).

### Angular field, Ward identity and moving frames

Write $b_0(z)=\int e^{z\chi(g)}dg$, $\mu_1=b'_0/b_0$. At each of the four outgoing bonds $e$ at the origin let $S_e$ be the sum of the six unit-quaternion staples in the convention $\chi(U_p)=2U_e\cdot u_{ep}$. The orientation starts with the positive link and uses the inverse of the three-link return. Let
$$
 r_e=|S_e|,\qquad
 Y=Y_0=\frac14\sum_e[6\mu_1(6t)-r_e\mu_1(tr_e)],\qquad
 b(x,y)=\mathbb E[Y\mid x,y]_{\rm bridge}.
$$
We have $0\le Y\le12$ by $0\le\mu_1\le2$ and $\mu_1'\ge0$. All its links are based within radius one. Use $b$ as written, or its symmetric part $b^+=(b+b^\top)/2$ when evaluating a symmetric endpoint law. A conditional formula with a fixed first endpoint must use the same chosen representative throughout. Symmetrizing can change the two summands in a split.

For clarity, the single-bond Ward step of [W (4)–(7)](WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md#L67) uses
$$
 -(4-z^2)a_f'(z)+(3z-t(4-z^2))a_f(z)=f(z),\quad
 a_f(z)=\frac{-\int_{-2}^z f(w)e^{tw}\sqrt{4-w^2}\,dw}
              {e^{tz}(4-z^2)^{3/2}} .
$$
Here $f$ is either $\chi-\mu_1(t)$ in scalar coordinates or W's centered truncated character response. The weighted divergence of $-a_f\nabla_e\chi_p$ subtracts precisely the five other incident gradients with coefficient $t a_f$. Its mean is zero above every record hiding that bond. Integrating the complete bond star with density $\exp(2tU_e\cdot S_e)/b_0(tr_e)$ gives $r_e\mu_1(tr_e)$. Translation in each law, or cyclicity on the time diagonal, then gives
$$
 \mathcal B(t)=\frac{\mathbb E_FY-\mathbb E_HY}{\sigma}
             =\langle Z,b\rangle_{p_H}=12 g(t).               \tag{3}
$$
This replacement preserves the projected scalar. Individual unsymmetrized conditional expectations of the translated face insertions can differ.

Here is the exact paired evaluation used below. In real quaternion coordinates set $X=2U$, $M(q)=\nabla_q\log\int e^{q\cdot X}\,dU$, $\Sigma(q)=\operatorname{Cov}_q(X)$. Then $r\mu_1(tr)=S\cdot M(tS)$ for $r=|S|$. For any paired draws from the indicated conditional bridges, in a common bond frame, let $\Delta S_e=S_e^+-S_e^-$ and $S_{e,\theta}=S_e^-+\theta\Delta S_e$. Then
$$
 Y^+-Y^-=-\frac14\sum_e\int_0^1
 [M(tS_{e,\theta})+t\,\Sigma(tS_{e,\theta})S_{e,\theta}]
                  \cdot\Delta S_e\,d\theta .                 \tag{4}
$$
This is differentiation of the normalized one-link integral, including at zero. With $X=U$ the arguments and factors of two would change. The straight segment is in the sum of staple vectors. It need not consist of Wilson configurations. One may keep the labeled lattice frames, or align each pair by a fixed rotation during the integration. For a nonzero pair of sums, alignment parallel reduces the contribution to the signed difference of lengths times the integral of $\mu_1(tr)+tr\mu_1'(tr)$ between them in the unit interpolation parameter. Its factor lies in $[0,2]$ by W (8). The formulas extend by continuity if either is zero. This is an evaluation of a scalar difference, with no claim that independently aligning stars defines a global gauge change. No derivative of a field-dependent frame is discarded in a Ward integration.

### Why the full exterior has no conditional charge

For any smaller common record $\mathcal D$ in the slab, put $D_{\mathcal D}=\mathbb E_H[D\mid\mathcal D]$ and $m_j=\mathbb E_j[Y\mid\mathcal D]$. Then
$$
 \sigma\mathcal B
 =\operatorname{Cov}_H(D_{\mathcal D},m_H)
    +\mathbb E_H\operatorname{Cov}_H(D,Y\mid\mathcal D)
 =\operatorname{Cov}_H(D_{\mathcal D},m_H)+\mathbb E_F(m_F-m_H).
 \tag{5}
$$
Indeed $D_{\mathcal D}m_F=\mathbb E_H[DY\mid\mathcal D]$. For the exterior of the ball of positive link bases of radius $1\le m<N/4$, use its restriction to the common slab. Both cuts are then exposed, so the second term is zero. The missing part of the short torus is conditionally independent of the slab interior given the cuts. Adding that part to the short-law record therefore leaves its conditional mean of $Y$ unchanged. Equivalently compare on the slab first and use the local kernel [regionCondExpect:181–194](../LEAN/aperanton/Aperanton/RegionConditionalExpectation4D.lean#L181) on the ball when its entire incident neighborhood is retained. An exterior link pointing into a low face is held according to its positive base, including when traversed in reverse. Only one shared exterior tilt is used. A coupling of the identical conditional interiors above this exterior integrates (4) to zero.

## 2. Conditional redraws and the held-slice Ward correction

Write $P b_x=\int P(x,dy)b(x,y)$ and $r(x)=P b_x-\mu P b_x$, where $\mu P b_x$ denotes the integral over $x$. Use
$$
 a_x(y)=J(x,y)/L(x,y),\quad c_0=H/F,\quad
 d(x)=c_0 P a_x,\quad z(x)=(d(x)-1)/\sigma .
$$
Here $a_x$ is a likelihood factor, unrelated to physical spacing. For any proposed real one-slice correction $u$ put $e_u=r-(I-P)u$.

**Theorem 1.** The exact identity with a residual is
$$
 \boxed{\displaystyle
 \sigma\mathcal B
 =\nu[(Q-P)(b_x+u)]+(\nu-\mu)e_u
 =c_0\,\mathbb E_\mu\operatorname{Cov}_{P(x,\cdot)}(a_x,b_x+u)
                      +(\nu-\mu)e_u.}                       \tag{6}
$$
The covariance uses $u(y)$, and both pieces stay together. The residual is equivalently $\sigma\langle z,e_u\rangle_\mu$. For the exact Poisson solution $(I-P)u=r$ it vanishes.

**Proof.** Subtract $\nu P b_x$ from the full expectation and add it back. This gives the direct conditional difference and $(\nu-\mu)r$. Now $\mu(I-P)=0$ and $\nu(I-P)=\nu(Q-P)$. Finally $Q=a_xP/(P a_x)$ and $\nu/\mu=c_0 P a_x$. This proves (6), including the marginal weight. The representation is valid for nonsymmetric $b$. In the exact case the sum of the two conditional terms is invariant under any choice of symmetric representative with the same two global means.

The corresponding variance identity is
$$
 \operatorname{Var}_\mu(c_0 P a_x)+c_0^2\mathbb E_\mu\operatorname{Var}_P a_x
   =\operatorname{Var}_H D
   =\frac{H\operatorname{Tr}K^{3N}}{F^2}-1
   \ \le\ \sigma^2.                                         \tag{7}
$$
The distinction is strict here. Normalize the top eigenvalue to one just for this calculation and write $1+x_*,1+y_*,1+z_*$ for the normalized traces at $N,2N,3N$. Then $0<z_*\le y_*\le x_*^2$ since there are other positive eigenvalues. The amount missing from equality with $\sigma^2$ is
$$
 \frac{1+x_*}{(1+y_*)^2}\left[(1+y_*)^{3/2}-(1+z_*)\right]>0 .
$$
This is why no identification of the strip normalizer with the exact variance is needed.

At fixed size the smooth density $P(x,dy)/\mu(dy)$ has a strictly positive minimum $\delta$. Subtract $\delta\mu$ from every row. The remaining normalized Markov kernel preserves $\mu$, giving contraction by $1-\delta$ on centered functions (with the independent case immediate). Thus the centered solution $u=\sum_{j\ge0}P^j r$ exists uniformly at fixed size, and is smooth from $u=r+Pu$. There is no size-independent minorization in this argument. At the finite sum ending with $P^{k-1}r$ the residual is $P^k r$.

For a common $x$ drawn from $\nu$, take an arbitrary coupling of $Q(x,\cdot)$ and $P(x,\cdot)$, and use the common conditional path kernel at their respective endpoints. Then the first expectation in (6) is the mean signed difference (4) plus $u(y^+)-u(y^-)$. For the finite sum, generate the two continuations by $P$ at each step and evaluate (4) on each new bridge. This gives the signed sum of the angular differences of the initial bridge and the next $k$ bridges. Constants from centering cancel. The endpoint in one step is the held slice in the next. The continuation is an auxiliary conditional calculation. The two physical periods stay fixed.

### Ward solution with the same first slice

There is a different exact way of paying the marginal term. Let $v(x)$ be a smooth field on the held spatial links. Use the Haar derivatives of W §2, with $\operatorname{div}_\mu v=\mu^{-1}\operatorname{div}(\mu v)$. Define
$$
 \mathscr W_v(x,y)=p_H^{-1}\operatorname{div}_x(p_H v)
   =\operatorname{div}_\mu v(x)+v(x)\cdot\nabla_x\log P(x,y).
$$
Densities in logarithms are relative to fixed Haar. The first term is its row mean. The second is a genuinely joint observable. Directly,
$$
 \mathbb E_P[\nabla_x D\mid x]=0,\qquad
 \mathbb E_P[D\nabla_x\log P\mid x]=\nabla d(x).
 \tag{8}
$$
For the first identity multiply by $\mu(x)$ and integrate $L\nabla_x J-J\nabla_x L$ divided by $F$. These are the first-variable derivatives of $JL$ and $LJ$ at the diagonal, taken before evaluation, and $JL=LJ$. The second follows by differentiating $d=P D$. In particular
$\mathbb E_{p_F}\mathscr W_v=\mathbb E_{p_H}\mathscr W_v=0$.
At the level of the endpoint density, no unaccounted Jacobian occurs.

Choose $\operatorname{div}_\mu v=r$. One explicit construction decomposes the smooth zero-Haar-mean function $\mu r$ as successive single-link differences by averaging the links in a fixed order. For a difference with zero integral in link $e$ solve the Haar Laplace equation on that copy of the three-sphere, taking the zero-mean inverse, and use its gradient as the $e$ component. The spherical harmonic expansion divides degree $j\ge1$ by $-j(j+2)$, with smooth convergence with all parameter derivatives by repeated integration against the Laplacian. Summing and dividing the field by the strictly positive $\mu$ gives $v$. A compact gauge average of the field preserves the divergence equation for invariant data. The construction supplies no uniform norm bound.

The following **conditional covariance alone** now gives the whole answer:
$$
 \boxed{\displaystyle
 \sigma\mathcal B
  = c_0\,\mathbb E_\mu\operatorname{Cov}_P
            (a_x,b_x-v(x)\cdot\nabla_x\log P(x,\cdot)).}       \tag{9}
$$
Indeed subtract $\mathscr W_v$ from $b$. This makes the row mean constant and leaves both global expectations unchanged. The corrective term in (9) is
$-\int\mu v\cdot\nabla d=\int(d-1)r\,d\mu$ by Haar integration by parts. It is exactly the correction in (6). In particular the projection of the **whole** own-slice divergence vanishes, whereas dropping its joint part would change the charge. The conditional gradient can be computed by differentiating the normalized short bridge, $2\nabla_x\log L-\nabla_x\log A_H$. Each spatial half factor cancels in that difference. The remaining force at a given spatial bond is twice the difference between its adjacent temporal force conditioned on $(x,y)$ and the same force averaged over $P$ at $x$. Its norm is at most $8t$ in W's units.

## 3. A finite signed sum with a polynomial horizon

The possible cost of $(I-P)^{-1}$ calls for an independent finite test. It can be obtained without assuming an endpoint mixing rate and without changing either physical normalizer. Let $L_0=L/\|L\|_{\rm op}$ and let $\Omega$ be its strictly positive top eigenfunction of Haar norm one. Use
$$
 \pi(dx)=\Omega(x)^2\,dx,\qquad
 R(x,dy)=L_0(x,y)\frac{\Omega(y)}{\Omega(x)}\,dy .
$$
In this section $R$ denotes the auxiliary transition. It is reversible for $\pi$ and unitarily conjugate to $L_0$. It is different from $P$, which uses the **pointwise square**. On the strip,
$$
 x_*<.054,\qquad
 \|R\|_{L^2_0(\pi)}\le\sqrt{x_*}<1/4 .                       \tag{10}
$$
Indeed $A=2\log(1+x_*)-\log(1+y_*)$, $y_*\le x_*,x_*^2$, so first $x_*\le e^{.10}-1<.106$, then twice use $x_*\le e^{.05}-1+e^{.05}x_*^2/2$. The sum of the squares of the positive nontop eigenvalues of $L_0$ is $x_*$. The estimate is at one finite spatial slice and on one strip of defect values.

**Theorem 2.** Put $r_R(x)=R b_x-\pi R b_x$, $u_k=\sum_{j=0}^{k-1}R^j r_R$, and set
$$
 \mathcal J_k(t)=\frac{
     \nu[(Q-R)(b_x+u_k)]-\mu[(P-R)(b_x+u_k)]}{\sigma} .
$$
Then
$$
 \boxed{\displaystyle
 \mathcal B=\mathcal J_k+\frac{(\nu-\mu)R^k r_R}{\sigma},
 \qquad
 |\mathcal B-\mathcal J_k|\le96N^{-12}
 \quad\text{for } k\ge\lceil36tv+12\log N\rceil.}            \tag{11}
$$
One may take the same integer using $t_i$ throughout the step. In particular there is no infinite series of absolute errors paid inside this formula.

**Proof.** Insert $R b_x$ in each of the two expectations. Use stationarity separately to write $(\nu-\mu)(I-R)u_k=\nu(Q-R)u_k-\mu(P-R)u_k$. This proves the signed equality. In terms of (6) the difference $\sigma\mathcal J_k-\nu[(Q-P)(b_x+u_k)]$ is exactly $(\nu-\mu)(P-R)(b_x+u_k)$. Thus substituting $u_k$ into the one-record formula and deleting its residual would miss a term, even when (11) has tiny error.

For any two spatial slices $x,x'$ the one-step ratio $K(x,y)/K(x',y)$ is at most $\exp(18tv)$. In the initial spatial half there are $3v$ faces at oscillation two per half, and $3v$ temporal faces at oscillation four each. Integrate the pointwise bound over the same time-link Haar. This ratio bound passes to every positive power and to $\Omega$ by positivity. Hence $\min\Omega\ge e^{-18tv}$ using its normalization. In each of the densities $\mu,\nu$ change both endpoints of the diagonal kernel, at cost at most $e^{36tv}$, so their suprema are at most that number. It follows that each likelihood relative to $\pi$ has supremum at most $e^{72tv}$ and $L^2(\pi)$ norm at most $e^{36tv}$. Now $\|r_R\|_{L^2(\pi)}\le6$ by the range of $b$, and $\sigma^{-1}<8$ on this strip. Cauchy–Schwarz **on the residual only**, after (10), costs at most $96e^{36tv}4^{-k}\le96N^{-12}$. This proves (11).

This construction is useful for signed paths. In the first difference sample $x\sim\nu$, then a coupled $Q$ and $R$ pair, then $k$ further $R$ steps on each branch. In the second use $x\sim\mu$ and a $P$ and $R$ pair, then the same continuation rule. Sum (4) on the $k+1$ paired bridges of the first experiment and subtract the corresponding sum of the second, all divided by $\sigma$. Any joint coupling of these experiments with the stated marginals works. The two reference paths start with **different** slice densities. They cannot be canceled independently at fixed $x$. Formula (11) bounds only the terminal error.

### A useful extension to the actual filtered vector

For an arbitrary centered endpoint vector $b_*$ in $L^2(p_H)$, the same construction works with the following horizon bound. Since
$$
 \pi(dx)R(x,dy)/p_H(x,y)
    =(1+x_*)\,\Omega(x)\Omega(y)/L_0(x,y),
$$
the supremum of this ratio is at most $2e^{72tv}$. Indeed the oscillation of $L_0$ as a ratio between any two pairs is at most $e^{36tv}$, and $\sup L_0\ge1$ by its operator norm on probability Haar. Also $\sup\Omega\le e^{18tv}$. Thus $\|R b_{*,x}-\pi R b_{*,x}\|_{L^2(\pi)}\le\sqrt2 e^{36tv}\|b_*\|_{p_H}$. The pointwise scalar error is at most
$$
 16\sqrt2\, e^{72tv}4^{-k}\|b_*\|_{p_H}.                    \tag{12}
$$
All changes of density here are exact. The large ratio estimates are used only beyond the chosen terminal lag. In §6 this permits retaining the full signed radial spectral history in the finite test itself.

## 4. Sharp price of a joint conditional current, and the slow part

The next statement uses $P$ itself. Its spectral variable is different from the radial update variable and from the eigenvalues of $L_0$. Work in real $L^2(p_H)$.

**Theorem 3.** Among currents $j(x,y)$ of zero row mean, $P j_x=0$, representing $\langle Z,b\rangle$ on **every symmetric endpoint observable**, the unique minimum norm current and its price are
$$
 \boxed{\displaystyle
 j_*(x,y)= Z(x,y)-[u_z(x)-u_z(y)],\qquad
 u_z=(I-P)^{-1}z,\quad
 \|j_*\|_{p_H}^2=\|Z\|_{p_H}^2+2\langle z,(I-P)^{-1}z\rangle_\mu .} \tag{13}
$$
This is a cost for a universal row-centered representation. A single prescribed pairing can have a smaller cost.

**Proof.** On symmetric functions representation is equivalent to $j=Z+a$ with $a$ antisymmetric. Since the row mean of $Z$ is $z$, the displayed difference restores zero row mean. Any further allowed change is an antisymmetric current $h$ with zero row mean, so $\langle h,u_z(x)-u_z(y)\rangle=2\langle P h_x,u_z\rangle_\mu=0$. The symmetric and antisymmetric parts are orthogonal. The Dirichlet identity $\mathbb E_{p_H}(u(x)-u(y))^2=2\langle u,(I-P)u\rangle_\mu$ proves (13). For symmetric $b$ this also gives
$$
 \mathcal B=\frac12\mathbb E_{\mu(dx)P(x,dy)P(x,dy')}
  [(j_*(x,y)-j_*(x,y'))(b(x,y)-b(x,y'))].
$$
The conditional difference on the right can be evaluated by (4), with an independent fair endpoint reversal for the symmetric representative. This is an exact signed pairing. For any measurable set $C$ with nonzero cut flow, testing the inverse by $1_C-\mu(C)$ gives the sharp variational lower test
$$
 \|j_*\|^2-\|Z\|^2\ \ge\
 \frac{2(\nu(C)-\mu(C))^2}
 {\sigma^2\int_{C\times C^c} p_H(x,y)\,dx\,dy}.             \tag{14}
$$
A small cut flow alone is insufficient to invoke this obstruction. The same set must separate the two normalized marginals.

### A necessary rare likelihood for a large slow signed residual

Even without a uniform gap for $P$ one can localize a possible failure of the finite version of (6). Let $E_\delta$ be the spectral projection of $I-P$ on $(0,\delta]$ in $L^2_0(\mu)$. For $K_*>0$ define
$$
 \eta(K_*)=\mu\{x:\mu(x)>K_*\,\Omega(x)^2\}.
$$
Then
$$
 \boxed{\displaystyle
 \|E_\delta z\|_\mu
 \le \frac{\sqrt{(1+x_*)K_*\delta}}{1-\sqrt{x_*}}
          +10\sqrt{\eta(K_*)}.}                              \tag{15}
$$
This is an upper estimate of slow score mass by a vacuum comparison. It does not assume that comparison to be small.

To prove it take $h$ of unit norm in this spectral range. Multiplication by $h$ has commutator kernel $(h(x)-h(y))L_0(x,y)$ with squared Hilbert–Schmidt norm
$2(1+x_*)\langle h,(I-P)h\rangle_\mu$. The blocks from the top to its complement and back contribute twice $\|(I-L_0)h\Omega\|^2$. Therefore
$$
 \operatorname{Var}_\pi h\le
 (1+x_*)\delta/(1-\sqrt{x_*})^2.
$$
This argument is valid also by bounded approximation, since at fixed cutoff all slice densities are positive and continuous on a compact space. Moreover $\mu=(\pi+x_*\xi)/(1+x_*)$ for the normalized diagonal density $\xi$ of the excited part of $L_0^2$. The two-component variance inequality and $\mu h=0$ imply $|\pi h|\le\sqrt{x_*}$. Precisely, the contribution of the component means to $\mu h^2$ is $(\pi h)^2/x_*$. Also $0\le d\le (1+x_*)/(1+y_*)$ by $L_0^4\le L_0^2$ on the diagonal, so $|z|\le1/\sigma<8$ by (10). Pair $z$ with $h-\pi h$, using $\mu z=0$. On the set $\mu\le K_*\pi$ use $\|z\|_\mu\le1$ and the variance bound. On its complement use the supremum of $z$ and $\|h-\pi h\|_\mu\le1+\sqrt{x_*}<1.25$. This proves (15).

For the original bounded angular $b$ in (6) put
$$
 k_H=\lceil 12 N^{12}\log N\rceil,\quad
 \delta=N^{-12},\quad K_*=N^2 .
$$
This very long alternative is for diagnosis of the physical redraw. The shorter horizon (11) bypasses it. Split $\langle z,P^{k_H}r\rangle$ spectrally. Since $\|r\|_\mu\le6$, the fast part costs at most $6N^{-12}$ and the slow part at most $6(1.4N^{-5}+10\sqrt{\eta(N^2)})$ by (15). Hence
$$
 N^4\left|\int_I\langle z,P^{k_H}r\rangle_\mu\,dt\right|
 \le N^{-8}+1.4/N+60N^4\int_I\sqrt{\eta(N^2)}\,dt .           \tag{16}
$$
For example $\eta(N^2)\le N^{-10}$ throughout would make this error at most $N^{-8}+11.4/N<.000003$ at the stated base. Conversely, if the signed conditional part alone at $k_H$ were at most $.019996$ in normalized integrated units and a complete crossing occurred, then (19) of W forces an omitted contribution above $.002649$. Equations (15)–(16) would force
$$
 \sup_{t\in I}\mu_t\{x:\mu_t(x)>N^2\Omega_t(x)^2\}
      >6.9\cdot10^{-8}N^{-8}.
$$
These are conditional implications. There is no evidence here of an actual large slow term or of the conditional part already obeying that budget.

### A shorter test with only a signed exceptional term

For the actual local angular $b$, the positive remainder of (11) can be localized much more sharply than by an unrestricted comparison norm. Put
$$
 k_{\log}=\lceil12\log N\rceil,\quad
 E=\{x:\mu(x)>N^8\pi(x)\},\quad
 m_\infty=\pi R b_x,\quad h=R^{k_{\log}} r_R.
$$
On the complement of $E$ the error in (11) has absolute value at most
$\|z\|_\mu N^4\|h\|_\pi\le6N^{-8}$ by (7), (10) and $\log4>1$. On $E$ the likelihood has a definite direction,
$$
 0\le d(x)\le \frac{(1+x_*)x_*}{1+y_*}+\frac{1}{N^8}<.057 .
$$
Indeed write $L_0=|\Omega\rangle\langle\Omega|+S$ with $S\ge0$ and $\|S\|^2\le x_*$. The excited diagonal of $S^4$ is at most $x_*$ times that of $S^2$, by spectral expansion or by applying $S$ to the continuous kernel row. Use $\mu=(\pi+\operatorname{diag} S^2)/(1+x_*)$, $\nu=(\pi+\operatorname{diag} S^4)/(1+y_*)$ and $\pi/\mu<N^{-8}$.

Consequently the only exceptional contribution, with its sign intact, is
$$
 \mathcal B-\mathcal J_{k_{\log}}[b]
 =\frac1{\sigma}\int_E
     (1-d(x))\,[m_\infty-R^{k_{\log}}(R b_\cdot)(x)]\,d\mu(x)
       +e_{\rm good},\qquad |e_{\rm good}|\le6N^{-8}.          \tag{16a}
$$
Here $R b_\cdot$ denotes the one-slice function $x\mapsto R b_x$. In particular angular values above their vacuum mean after this many continuations cannot contribute to a positive exceptional excess. This conclusion uses positivity of the original angular field. No positivity of its low radial projection is assumed.

A one-sided estimate on the remaining term has a volume-free constant. The vacuum pair $\pi(dx)R(x,dy)$ is the common-slab endpoint limit as the temporal period alone tends to infinity at fixed spatial side and coupling. Indeed the complementary power after division by its own top power converges to the rank-one kernel by the simple top, with the trace normalization converging as well. Apply the complete bond identity W (7) and [#678:3100–3105](../LEAN/aperanton/Aperanton/ReflectionPlaneGaussianDominationAndBianchi4D.lean#L3100) at first moment on the longer even tori before this limit. There are six squares per site, and $\mu_1(6t)\le2$, hence
$$
 0\le m_\infty\le\min(12,\,162/(4e t)).
$$
Because each continuation evaluates a nonnegative angular field, the positive exceptional contribution in (16a) is at most
$8\min(12,162/(4et))\,\mu(E)$. This final inequality is optional. The signed integral in (16a) can be used without it.

For example, if $N^4\int_I\mathcal J_{k_{\log}}[b]\,dt\le .019996$ on a complete crossing, then (16a) forces
$$
 N^4\int_I \frac1\sigma\int_E (1-d)
       [m_\infty-R^{k_{\log}}(R b_\cdot)]\,d\mu\,dt
       >.002649-N^{-4},
 \qquad
 \sup_{t\in I}\mu_t(E_t)>.000165\,N^{-4}.                    \tag{16b}
$$
For the second conclusion use $w<1/6$ and the bound $96\mu(E)$ before integration. This is a stronger diagnostic of the necessary rare mass for this particular short auxiliary test. It has a different premise from (16). It does not say the short signed sum is already small. No general bound on this exceptional set at that precision is available here.

## 5. A Wilson check that the marginal really changes

This section supplies a check on the possibility of simply deleting the correction. The calculation is at **fixed** size. Its expansion at zero is used for analytic nonvanishing, never for a uniform error bound on the logarithmic schedule.

**Proposition 4.** For fixed sides as in §1 the two endpoint marginals differ apart from at most isolated positive couplings. For the equivalent transfer insertion
$$
 \widehat b_t(x,y)= 6\mu_1(6t)-\frac2V\partial_t\log L(x,y)
$$
the omitted term in the unnormalized version of (6) with $u=0$ is
$$
 \boxed{\displaystyle
 (\nu-\mu) P\widehat b_{t,x}
  =-\frac{3v}{V}\,t(t/2)^{4N}
    +O_N(t^2(t/2)^{4N})\quad(t\downarrow0).}                 \tag{17}
$$
The global signed difference of $\widehat b_t$ equals that of $Y$. Indeed a retained arc has half the short period and a quarter of the long period. Translation of each temporal face and counting spatial half weights give expectation of $\partial_t\log L$ equal to half $(\log H)'$ or one quarter $(\log F)'$ respectively. Apply W (7). This replacement need not preserve the two terms of (5) separately. In particular (17) concerns this exact scalar representative. The local $b$ requires the separate computation in (18).

**Proof.** Write $U(x)=\sum_{p\ {\rm spatial}}\chi_p(x)$ and $d_s=3v$. Use $M_t=e^{tU/2}$ as a multiplication operator. Divide $K$ by $b_0(t)^{3v}$, a scalar irrelevant to the normalized slice densities. Up to the two factors $M_t$ the operator is central single-link convolution on spatial links with slice gauge projection. For the normalized convolution with gauge projection one has
$$
 |1\rangle\langle1|+(t/2)^4\sum_{p\ {\rm spatial}}
                |\chi_p\rangle\langle\chi_p|+O_N(t^6).
$$
Here and below remainder kernels are uniform at fixed volume. To check this expansion one can work in the finite tensor-power character expansion through degree five. A nonconstant link of index $j$ needs at least $j$ powers of $t$, with parity $j$ since normalization is even. At each vertex gauge integration annihilates a lone nontrivial representation and requires even incident index sum by the central sign. The spatial torus is bipartite, so the total index is even by summation over one color. A nonempty graph with no leaves has a cycle. At total index at most four it must be an elementary square of four fundamental links, since the side exceeds four. Its invariant line is the trace around that square by the one-dimensional invariant pairing at each vertex. Integrating a single link gives Haar norm one for that trace. Different squares are orthogonal, and the convolution eigenvalue is $(\mu_1(t)/2)^4=(t/2)^4+O(t^6)$. This proves the expansion by finite Haar integration and Taylor's theorem. In particular there is no degree-five contact term.

The normalized top vector is $\Omega_t=1+tU/2+O_N(t^2)$ and the scalar-divided top eigenvalue is $1+O_N(t^2)$. More precisely $\Omega_t$ differs from $M_t1/\|M_t1\|$ by $O_N(t^4)$, since the remaining kernel is $O_N(t^4)$ and the rank-one gap at zero is one. This follows also from the simple eigenprojection by a resolvent expansion on a circle about one and the continuous kernel eigenvector equation. These expansions are analytic, so the corresponding differentiated errors lose at most one order. Let $T$ be the original time step divided by its top eigenvalue and $Q_\Omega$ the orthogonal complement projection. In $Q_\Omega T Q_\Omega$ the rank-one term contributes $O_N(t^8)$. The projected square vectors are
$$
 \psi_p=\chi_p+t(U\chi_p/2-1)+O_N(t^2)
$$
since $\int U\chi_p=1$. Their Gram matrix is the identity up to $O_N(t^2)$ because $\int U\chi_p\chi_q=0$. One verification of this last equality is to flip link signs by a fixed center field giving flux $-1$ through each spatial square, possible on all even sides by multiplying direction $a$ at site $x$ by $(-1)^{\sum_{j<a}x_j}$. Thus to first order inside the factor $(t/2)^{4N}$, taking the $N$th power leaves $\sum_p|\psi_p\rangle\langle\psi_p|$ with no factor $N$ on the linear term.

Set $G_s=\sum_p(\chi_p^2-1)$, $q=(t/2)^{4N}$ and $\pi_t=\Omega_t^2$. Taking the diagonal and dividing by the trace gives
$$
 \mu=\pi_t+q[G_s+t(U G_s-2U)+O_N(t^2)],\qquad
 \nu=\pi_t+O_N(q^2).
$$
Also $\partial_t\log\mu=U-\partial_t\log\int e^{tU}+O_N(t^3)$ near zero. Haar gives $\int U G_s=0$, $\int U^2=d_s$ and $\int U^2 G_s=d_s$. For the last identity, products with two distinct linear traces vanish by a sign flip on a link of one square omitted by the other. Two distinct elementary squares have independent Haar holonomies for these trace moments by integration of a private link in each. On a repeated square $\int\chi^4-\int\chi^2=2-1=1$ by the fundamental tensor square. This yields
$\int(\nu-\mu)\partial_t\log\mu=d_s t q+O_N(t^2q)$.
Finally $P\partial_t\log L=(1/2)\partial_t\log A_H$ because the short density uses $L^2$. Its scalar normalizer drops out of the difference. This proves (17). At any positive coupling the raw totals and the diagonal integrals are real analytic with strictly positive denominators by compactness. The left side of (17) is therefore analytic on the connected positive axis. Its nonzero coefficient proves the assertion. In particular the missing marginal cannot be identically zero on any nondegenerate real step at this size. Isolated zeros and cancellation of an integral are not excluded.

### The actual local six-staple field at the marked origin

There is a different leading power for $b$ itself. Keep $x$ at time $-N/4$, put $n=N/4$, $\lambda=(t/2)^4$, so $q=\lambda^N$ in this section. The following is for the unsymmetrized bridge of the question.
$$
 \boxed{\displaystyle
 (\nu-\mu)P b_x=-6t\,\lambda^{N+n}
                       +O_N(t^2\lambda^{N+n}).}              \tag{18}
$$
In particular this marginal cannot vanish identically on any open coupling interval at fixed size. For sufficiently small positive coupling it opposes the leading **positive** global angular difference $12\lambda^N/t+O_N(t\lambda^N)$. The latter follows from $A=2d_s\lambda^N+O_N(t^2\lambda^N)$ and $\sigma\mathcal B=A'/(16N^4)$. No sign continuation through a possible zero is asserted.

**Proof.** Put $D_1=d-1$ as a multiplication operator on a slice. The expansions above give
$$
 D_1=-\lambda^N[G_s-2tU+O_N(t^2)],\qquad
 \langle\Omega,D_1\psi_p\rangle
 =\lambda^N[t+O_N(t^2)],\qquad
 \langle\Omega,D_1\Omega\rangle=O_N(\lambda^{2N}).
$$
Indeed $\int G_s U\chi_p=1$, $\int U\chi_p=1$ and $\int G_s=0$. For the last bound use $\mu D_1=0$ and $\mu-\pi_t=O_N(\lambda^N)$. Here the exact $\psi_p$ can be taken as $Q_\Omega M_t\chi_p$. For each fixed positive $j$ the argument for the $N$th power gives
$$
 T^j=|\Omega\rangle\langle\Omega|+
       \lambda^j\left[\sum_p|\psi_p\rangle\langle\psi_p|+O_N(t^2)\right]
$$
for the powers needed below. The error is in uniform kernel norm, hence also in operator and Hilbert–Schmidt norm.

Given only $x$, the central bonds are integrated in the short law. The exact star calculation gives $P b_x=6\mu_1(6t)-12\,\mathbb E_H[h_*\mid x]$ with $h_*=\sum_{e:\,\mathrm{base}=0}\sum_{p\ni e}\chi_p/48$. To evaluate the marginal insert $D_1$ at $x$ in the short-period trace and divide by $\operatorname{Tr}T^N=1+O_N(\lambda^N)$. For a spatial square at the origin's time, the two intervening powers are $n,3n$. The contribution with the first arc excited and the second in the top is
$$
 \lambda^n\sum_p\langle\Omega,D_1\psi_p\rangle
                    \langle\psi_p,\chi_{\rm square}\Omega\rangle
        + O_N(t^2\lambda^{N+n})
 =\lambda^{N+n}[t+O_N(t^2)]
$$
per incidence, since exactly one square agrees in Haar inner product. There are twelve spatial incidences.

For a temporal square on the transition associated to a spatial link $e$, subtract $\mu_1(t)T$ from its one-step trace kernel normalized by the top eigenvalue. This changes the total pairing by zero since $\mu D_1=0$. Denote the resulting centered kernel by $J_e$. It is $M_t$ times the derivative of the normalized convolution in **just** link $e$, times $M_t$, divided by the scalar-divided top eigenvalue. This follows by differentiating that link's normalized weight with the spatial half factors held fixed. The same finite character expansion with independent link parameters gives
$$
 \|J_e\|_{\rm HS}=O_N(t^3),\qquad
 J_e\Omega=\lambda\sum_{p:\,e\in p}\chi_p+O_N(t\lambda).
$$
To see the second estimate, the square coefficient differentiates to $R_1'(t)R_1(t)^3=t^3/16+O(t^5)$ and $M_t\Omega=1+tU+O_N(t^2)$. The constant is killed by the normalized derivative. The unlisted index terms start at total degree six before differentiation and kill the constant too. There are four spatial squares through $e$ in three dimensions.

Three temporal incidences end at the origin's time, one from each positive spatial bond through the face based one time unit earlier. For them the powers are $n-1,3n$. By the last display the leading first-excited contribution per incidence is $4t\lambda^{N+n}+O_N(t^2\lambda^{N+n})$. In estimating the $O_N(t^2)$ remainder inside the first power use $\|J_e\Omega\|=O_N(\lambda)$, which pays the shortened arc. The other nine temporal incidences start at the origin's time, three from the spatial bonds and six from the time bond. Their powers are $n,3n-1$ and their first-excited term has an extra factor $\lambda$. For all faces the top-top term is $O_N(\lambda^{2N})$, the terms exciting the long arc alone cost $O_N(\lambda^{N+3n-1})$ or less, and both-excited terms cost $O_N(\lambda^{2N-1})$ or less by the kernel bounds. These errors fit the stated remainder. The coefficient for $h_*$ is therefore $(12+3\cdot4)/48=1/2$. Multiplying by $-12$ proves (18). Analyticity uses positive finite-volume integrals just as for (17). The result is a check on the actual missing summand. It gives no uniform Taylor radius or magnitude on the schedule.

## 6. The actual signed radial history, cutoff and budget

Here is the connection to the exact question, including how to apply §§2–3 **after** the spectral operations. In $H$ let $S_s(h)$ condition the centered unit cube $h=\sum_{p\in\mathcal C}\chi_p/48$ on links based outside periodic sup radius $s$. Use [#1793:51–86,173–185](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L173) with its rectangular extension of R §3. The predicate specifies the refreshed links. Keep the even or odd collars $s+2j<\operatorname{dist}_\infty\le s+2j+2$ for $P_s,Q_s$ respectively, $j\ge0$, always with the original base radius. Fix $1\le s\le N/16$ in the step. Set
$$
 C=P_sQ_sP_s,\quad B=I-C,\quad d_s'=\lfloor(N/4-s-2)/4\rfloor,\quad
 k_0=\lfloor(d_s')^2/(8\log N)\rfloor,\quad b_N=8\log N/k_0 .
$$
On the first range set $T_s=1_{(0,b_N)}(B)C^{k_0}$. The time projection $\Pi$ conditions on the two cuts, multiplies by $L/\sqrt H$, retains scalar Hilbert–Schmidt traces in each positive eigenspace of $K$, then undoes the multiplication. This fixes $Z$. Let $S_s^{<}$ be W's actual centered conditional predictor with the differentiated marked character series of R (20) restricted to $1\le j<J_N=\lceil(8/5)\log N\rceil$. No measure or partition function is truncated.

Apply the endpoint formulas directly to
$$
 b_*=-12\Pi T_s S_s^{<},\qquad
 \mathcal B_*=\langle Z,b_*\rangle_{p_H}=12\mathcal R_N .
 \tag{19}
$$
This is a function of the two endpoints and its pairing with $D$ is valid. There is no application of $D$ to the entire unprojected short-lattice trajectory as a change of probability to the long torus. When $\Pi$ is used last, formula (6) holds for $b_*$ with the corresponding $r_*$ and (12) holds with the corresponding $r_{R,*}$. Use the full signed formula before any estimate on the remainder. The local interpolation (4) applies to $b$, whereas $b_*$ is evaluated as an endpoint observable of the short-law filter. Interchanging the filter and the time projection would require an additional theorem.

### Rechecking the errors

By [W (16)–(18)](WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md#L287),
$$
 \|\Pi h^\circ-\Pi T_s S_s^{<}\|_H
 \le\epsilon=5N^{-8}
 +\frac{6\cdot10^{12}(1+t)^8e^{19.34t-5J_N}}{(J_N+1)^3}
 < 2\cdot10^{-6}N^{-4}.
$$
In detail, the collar propagation prefix through $d_s'$ gives $4\exp(-(d_s')^2/k_0)\le4N^{-8}$ from the binomial Chebyshev tail. The upper radial interval costs $N^{-8}$ and the zero mode is absent by centering and equivalence to Haar on disjoint retained sets. The marked tail keeps the factor $(J_N+1)^{-3}$ from four deleted-bond averages. The conditional normalizer contributes $e^{2t}$ to the exponent using $\mathbb E z_p^{-2}\le e^{4t}$ for the normalized deleted-face partition of R (23). On the schedule put $y=2+i\log2$. Then $1+t\le3y/4$, $19.34c<3.6$, $19.34cp<2$ and $J_N+1\ge26$. After multiplication by $N^4$ the character term is at most $6\cdot10^{12}(3/4)^8 25^{10}/(7\cdot26^3 M^4)<1.51\cdot10^{-6}$ by maximizing $y^{10}e^{-.4y}$. This includes the first step.

As $-12\Pi h^\circ=\Pi Y^\circ$ by W (7) and time projection, and $\|h^\circ\|_H\le1$, one has $\|b_*\|_{p_H}<13$ and $|\mathcal B_*-\mathcal B|\le12\epsilon$. The two separate finite tests with their **total** errors are therefore
$$
 \begin{aligned}
 N^4\left|\int_I(\mathcal B-\mathcal J_k[b])\,dt\right|
    &\le 16N^{-8}
       &&(k\ge\lceil36t_i v+12\log N\rceil),\\
 N^4\left|\int_I(\mathcal B-\mathcal J_k[b_*])\,dt\right|
    &<4\cdot10^{-6}+50N^{-8}
       &&(k\ge\lceil72t_i v+12\log N\rceil).
 \end{aligned}                                               \tag{20}
$$
The second uses $16\sqrt2\cdot13/6<50$. For $\mathcal B_*$ itself the second comparison costs just $50N^{-8}$. The first route has no radial error in the angular identity. To pass from it to $\mathcal B_*$ add $12w N^4\sup_I\epsilon<4\cdot10^{-6}$ once. These terminal tests need no dyadic band triangle estimates. If moving a collar to $m\equiv s\bmod4$ with $s\le m\le s+N/64$ inside the original filter, W (16) instead adds at most $5N^{-6}$ in cube units for the exchanged difference, hence $10/N^2$ in integrated angular units. At zero updates the exact difference pairs to zero. No collar move is used in (20).

### The remaining coefficient

Let $G(A)=4\arctan\sqrt{e^{A/2}-1}$. Translation and the counts in W give
$$
 N^4\int_I\mathcal B\,dt
 =\frac{G(A(u))-G(A(l))}{16}.
$$
At a complete crossing this exceeds $.022645$ by the endpoint bounds in W. The proposed $.019996$ ceiling would exclude it. The value $.019995$ as upper bound for the first signed sum in (20), or $.019991$ for the second, would suffice for that angular ceiling. No such bound on either sum is proved here. The remaining uncontrolled quantity is the **signed sum** of the two different endpoint experiments of (11), including the conditional continuations. The terminal error has been reduced below the requested precision without an inverse estimate on the physical redraw. A large inverse in (13) could obstruct another route without being an obstruction to this one.

## 7. Source and coordination ledger

I checked the current direct imports through `f527b2be90d62fd254f1927b03c4af5c426dd7eb`. During the calculation the shared branch history changed. The bond paper W is at `f7b9298b2d` in this history with the same content as `95e9eea5eb`. [#2915:8–19,110–141](../LEAN/aperanton/Aperanton/TwoVertexDisjointWilsonLoopsHaveNegativeCovarianceAtSmallPositiveCoupling4D.lean#L8) now treats a free box and a negative covariance of particular fourteen-link loops with half the coupling multiplying the trace sum. That sign does not determine (6). The repair module is [#2917:13–28](../LEAN/aperanton/Aperanton/RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D.lean#L13) in this snapshot. None of these changes altered the signed interval definition or the masks cited above.

I checked the latest [Exterior calculation (1)–(2), §6](../III_WilsonCube_FourInteriorIntegrationsAndGradedExchange_20261227_23797073A7F5.md#L9) in the cubic and short-rectangle conventions. Its reported physical-radius predictor bound improves to $O(t^{-2}\log(2t))$. The sides are divisible by four with $\lfloor\log_2(2N)\rfloor\ge30$ and $t$ sufficiently large and at most the minimum of the shortest side and $1+\lfloor\log_2(2N)\rfloor$. At $s=\lfloor t^{1/8}\rfloor$ its bottom spectral estimate on $X=t s^4S_s$ applied at heat time $2/b_N$ gives the same unscaled order by division by $t s^4$. Indeed $2/b_N$ eventually exceeds $\exp(Ct/\log(2t))$ for fixed $C$ on this schedule. This estimate concerns the radial masks, and does not estimate the one-slice likelihood in (15). The Half-Bit disclosure and Roughness midpoint calculations motivate retaining the conditional and marginal terms separately. Their exposed records, paired completions and conditional updates have not been identified with (2). I use no estimate from them as a bound on this integral.

For the downstream implication see [W §7](WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md#L384). There would have to be one qualifying base and a uniform ceiling for every candidate first failure, including those at bounded coupling. Then $N^4\int_I\mathcal B_*<.020000$, giving the original $1/(600N^4)$ ceiling on the crossing test. [#2850:872–905](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L872) at fixed coupling and the initial common-side argument would give $A(t_i,4N_i)\le49/6250$ and [#1501:125–141](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125) at base $4M$, reference length $4\ell$ to keep $a_i$. This implication remains conditional. [#781:122–170](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean#L122) separately requires OS data and one convergent generating family. W (21) is a conditional dyadic vacuum estimate. Neither proves a surviving centered state, joint field convergence, full covariance or the remaining [#2908:1326–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1326) hypotheses.

The more recent [stopped exterior calculation §4](../III_WilsonCube_StoppedPosteriorCostsOfSignedHistories_20261227_23797073A7F5.md#L155) at `7d695d35cc` likewise tilts the initial shared experiment once, leaving the subsequent half-law updates in that law. Its exact cancellation for a distant test is through the clipped degree. The signed term of the last predictor remains. I used no extension of that cancellation to an unrestricted endpoint Poisson solution.

I checked the endpoint and cutoff brackets by integer rational arithmetic, including the thresholds of (16), (16b) and (20), and enumerated the four outgoing bonds and both signs of each transverse direction for the $12,3,9$ incidence split in (18). These checks pertain to constants and geometry.

These are finite-volume paper proofs, with no new Lean build or kernel claim. The earlier queue timeout and file guards are distinct from proof checking. The joint response at the physical coefficient and the reconstruction problem are open.
