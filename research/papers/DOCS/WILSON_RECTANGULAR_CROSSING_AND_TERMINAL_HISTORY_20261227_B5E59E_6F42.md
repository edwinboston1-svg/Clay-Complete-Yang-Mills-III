# A rectangular Wilson crossing, its time spectrum and its terminal radial history

**27 December 2026 · 6F42 · follow-up paper and proof ledger**

I get a quantitative bound for the charge in (29) of the [signed interval paper](WILSON_SIGNED_WINDOWS_AND_TRANSFER_PURITY_20261227_615C4A_6F42.md#L503). It falls short of the uniform constant needed to cross the whole coupling step. Three parts can be separated rigorously.

* The endpoint density tests a specific diagonal of the exact time transfer. The coupling integral of the squared norm of this diagonal is at most $9/(256e\,lN^4)$ on $[l,u]$. A crossing needs a contribution on the scale $N^{-8}$ in that squared norm. The integrated bound loses four powers.
* One actual alternating radial history at order $N^2/\log N$ reads this diagonal with an arbitrarily small inverse-power error. At a fixed fraction $n=n_*/16$ of the terminal time in (31)–(33), the normalized charge is the signed terminal pairing plus a sum of signed band responses with **total coefficient below $0.000065$** in the $k^2$ units. The coefficients alone do not bound the responses.
* For the real coupling step, indices $j\ge\lceil(8/5)\log N\rceil$ in the marked SU(2) character response cost $o(N^{-4})$ in the rectangular predictor norm, uniformly through all the histories. There is no truncation of the Wilson measure or its transfer.

Sections 5 and 6 give the exact residual and rates. All new results are on paper. No cold schedule or continuum mass gap is asserted.

## 1. Common law and the crossing

The input is [root 1501, lines 40–88 and 122–155](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L40). Fix a multiple of four $N$ and use probability Haar on links, $\chi=\operatorname{ReTr}_{\mathbf2}$ with $\chi(1)=2$, and action sum $\mathcal S=\sum_p\chi(U_p)$, each square counted once. Denote the coupling by $t$ and use $e^{t\mathcal S}$. Put
$$
 V=N(2N)^3=8N^4,\quad H=Z(N;(2N)^3),\qquad
 F=Z(2N;(2N)^3),\qquad A=\log(H^2/F).
$$
Expectations under each normalized periodic measure carry subscripts $H,F$. The original tilted integrand is $e^{-rt}(46F-45H^2)$ at one common $t$. Here we study a real coupling step at fixed $N$ and differentiate its defect. There is no additional tilt in this derivative.

Let $K$ be the raw symmetric transfer on a spatial slice. Include half the spatial action at each endpoint and integrate one layer of time links with its temporal plaquettes. If $d\mu$ is slice Haar and $L=K^{N/2}$, the endpoint law on the slab from $-N/4$ to $N/4$ has density $L^2/H$ under $H$, where this square is pointwise. The full-period law restricted to the **same slab** has density relative to the short one
$$
 D=\frac{H}{F}\frac{K^{3N/2}(x,y)}{L(x,y)},\qquad
 \mathbb E_H D^2=\frac{H\operatorname{Tr}K^{3N}}{F^2}\le e^{A/2}.
$$
The kernel denominator cancels upon squaring and integrating. For the bound divide each trace by the corresponding power of the largest eigenvalue and use monotonicity. Put
$$
 G(A)=4\arctan\sqrt{e^{A/2}-1},\qquad Z=(D-1)/\sqrt{e^{A/2}-1}.
$$
On the crossing $A>0$, $\mathbb E_H Z=0$ and $\|Z\|_H\le1$.

Use the 24-face field $h=\sum_{p\in\mathcal C}\chi(U_p)/48$ at the origin, $|h|\le1$ ([source](../LEAN/aperanton/Aperanton/ContinuumO4Restoration4D.lean#L629)). Write $S_s$ for the conditional mean of $h-\mathbb E_H h$ given the links based outside periodic sup radius $s$ on **the rectangle**. By the conditional kernel formula ([source](../LEAN/aperanton/Aperanton/RegionConditionalExpectation4D.lean#L179)) this reads only the next two layers for $s\ge1$. All exterior-only factors cancel. Equalities of radial predictors across the two restricted laws require the same exposed links and separate centering. Here all conditional operations after forming $D$ are in $H$.

Since $\partial_t\log H=12V\mathbb E_H h$ and $\partial_t\log F=24V\mathbb E_F h$, for $1\le s<N/4$,
$$
 g(t)=-\langle Z,S_s\rangle_H,\qquad
 \partial_t G(A)=192 N^4 g(t).                              \tag{1}
$$
Only the endpoint slices are needed to observe $Z$. Conditioning on them or on the larger slab radial exterior preserves its pairing with $h-\mathbb E_H h$. Those two projections are different.

### Real step and constants

Set $c=11/(6\pi^2)$, $p=51/121$, $t_{-1}=32957/100000$,
$$
 t_i=2c+i c\log 2+pc\log(2+i\log2),\qquad
 N_i=2^i M,\qquad a_i=\ell/N_i .
$$
Use one sufficiently large power of two $M$, no correction, and each $t\in[t_{i-1},t_i]$ at the fixed side $N=N_i$. Every step has positive width below $1/6$. These are the centers from [root 492](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604) for the defining SU(2) carrier. In particular the statements below apply also to a first step at bounded $t$ as $M$ grows. We may require
$$
 t\le (19/100)\log N                                      \tag{2}
$$
on **all** steps, since $\sup_{i\ge0}(t_i-(19/100)i\log2)$ is finite. Taking $\log M$ above that supremum divided by $19/100$ suffices.

At a first failure of $A(t_i,N_i)<1/10$, the left value is at most $35/1000$ by [root 2850, lines 872–905](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L872), or at the first step by [root 2882](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1514) with the common-side deduction in the [earlier paper, §5.1](WILSON_SIGNED_WINDOWS_AND_TRANSFER_PURITY_20261227_615C4A_6F42.md#L270). Use a last visit to $\alpha=35/1000$ before the first visit to $\gamma=1/10$. The resulting interval $I=[l,u]$ has $w=u-l<1/6$, $A\in[\alpha,\gamma]$ and
$$
 192N^4\int_I g(t)\,dt=G(\gamma)-G(\alpha)>1/3,\qquad
 \overline g_I>\frac1{96 N^4}.                              \tag{3}
$$
Here the overline means $w^{-1}\int_I$, never an average of the absolute value. The strict numerical inequality follows by using $\sqrt{e^{1/20}-1}>.223$, $\sqrt{e^{7/400}-1}<.134$ and $x-x^3/3\le\arctan x\le x$ on those endpoints. No monotonicity inside the interval is assumed.

If all the rungs instead stay below $1/10$, then at the same couplings $A(t_i,2N_i)\le.035$ and $A(t_i,4N_i)\le49/6250$ by #2850. This gives the desired schedule with enlarged base $4M$ and preserves the spacing if the reference length is also multiplied by four. The estimates below do not establish that premise.

## 2. The part of the time transfer seen by the charge

**Proposition 1.** There is a specific orthogonal projection $\Pi$ in the rectangular $L^2$ space, depending on $N,t$, for which
$$
 \Pi Z=Z,\quad \Pi S_s=\Pi(h-\mathbb E_H h)=:\Psi,\qquad
 \boxed{\int_l^u\|\Psi\|_H^2\,dt\le \frac9{256e\,lN^4}}.     \tag{4}
$$
The last bound holds on any positive coupling interval with these sizes. In particular the crossing charge satisfies
$$
 \left|192N^4\int_l^u g(t)\,dt\right|
 \le \frac{36}{\sqrt e}\,N^2\sqrt{w/l}.                      \tag{5}
$$

### Identifying the diagonal

Here is a kernel construction that includes the effects of degeneracy. The layer $K$ is positive trace class. Indeed the unaveraged temporal weight is an exponential of real matrix-entry inner products. Its tensor-power feature, multiplied by the half spatial weight and averaged over the local gauge group, is bounded on the compact slice. Integrating this feature gives a Hilbert–Schmidt map whose Gram operator is $K$. The strict positivity of the kernel gives a simple top eigenvalue by the absolute-value Rayleigh argument. See the [transfer proof, §4.1](WILSON_TRANSFER_FROM_PERIODIC_TRACES_TO_PHYSICAL_ENERGY_2026-12-27_C51D01_6F42.md#L182). Use only strictly positive eigenvalues $\lambda$, with orthogonal projections $E_\lambda$ of ranks $m_\lambda$. We do not differentiate a moving eigenbasis.

First condition on the two slab endpoints. Multiplication by $L/\sqrt H$ then identifies that space isometrically with the real Hilbert–Schmidt kernel space. Take the orthogonal projection onto the closed span of $E_\lambda/\sqrt{m_\lambda}$ there and transport back. This composite is $\Pi$. It keeps just the scalar trace in each positive eigenspace. The constant test maps to $L/\sqrt H$, and $D$ maps to $\sqrt H K^{3N/2}/F$, so both belong to this subspace. Since it consists of endpoint functions, $\Pi S_s=\Psi$. If measurability in $t$ is needed, the same closed span is generated by $K^j$, $j\ge1$. Indeed the isolated positive spectral indicator divided by the spectral variable extends continuously on the spectrum with value zero near zero. Approximate it by polynomials and multiply by $K$ in Hilbert–Schmidt norm. Use finite Gram–Schmidt projections, skipping zero residuals, and take the strong limit.

For a one-step insertion of the cube let the kernel be $J_h$. Its conditional expectation on the slab maps to $K^{N/4} J_h K^{N/4-1}/\sqrt H$. The location of the marked time step drops out of the diagonal by cyclicity. Spatial translations commute with $K$, hence also with each spectral projection. Thus one can replace the insertion by the exact spatial average $\bar h$ without changing $\Pi h$. With $v=(2N)^3$, each of the three temporal orientations in the spatial sum is counted four times, and each spatial orientation twice at each end. It follows that
$$
 J_{\bar h}=\frac{K'}{12v},\qquad
 \theta_\lambda=\frac{\operatorname{Tr}(E_\lambda K')}{12v\,m_\lambda\lambda},
 \quad p_\lambda=\frac{m_\lambda\lambda^N}{H},
 \quad q_\lambda=\frac{m_\lambda\lambda^{2N}}{F}.
$$
The derivative is of the raw kernel. It exists in Hilbert–Schmidt norm by the finite continuous action. The coordinate of $\Pi \bar h$ is $\sqrt{p_\lambda}\theta_\lambda$. Hence
$$
 \|\Psi\|_H^2=\operatorname{Var}_{p}\theta_\lambda,\qquad
 g(t)=\frac{\sum_\lambda(p_\lambda-q_\lambda)\theta_\lambda}
                 {\sqrt{e^{A/2}-1}} .                       \tag{6}
$$
In particular **all off-diagonal matrix elements, and all traceless parts within a degenerate eigenspace, cancel exactly**. A scalar change of transfer normalization adds the same score to all the levels and cancels in (6). The raw scalar is still required for an integral over coupling.

### Proof of the integrated estimate

The one-step kernel of the centered spatial average is $J=K'/(12v)-(\mathbb E_H h)K$, which is real symmetric. For separations $1\le j<N$ the centered correlation of the two spatial averages on the time circle is
$$
 \frac1H\operatorname{Tr}(J K^{j-1} J K^{N-j-1}).
$$
Resolving both intervening powers makes this a sum of nonnegative squared matrix elements. A zero power is the identity, including on the kernel. Restrict to the same positive eigenvalue at both ends and use
$\|E_\lambda J E_\lambda\|_{\rm HS}^2\ge |\operatorname{Tr}(E_\lambda J)|^2/m_\lambda$.
The result is at least $\|\Psi\|_H^2$ for every separation. At zero the same lower bound follows by projection. Now the time average of $\bar h$ is exactly $\mathcal S/(12V)$, so
$$
 (12V)^2\|\Psi\|_H^2\le\operatorname{Var}_H\mathcal S
                       =(\log H)'' .
$$
Integrate from $l$ to $u$. The deficit from the maximal action at $l$ is at most $6V\cdot 27/(4e l)$ by [root 678, lines 3100–3105](../LEAN/aperanton/Aperanton/ReflectionPlaneGaussianDominationAndBianchi4D.lean#L3100) at moment one, taking an even axis of each square. Both periods meet the axis and half-side hypotheses. This proves (4). Apply Cauchy–Schwarz with $\|Z\|_H\le1$ for (5). A crossing must therefore have
$$
 \int_I\|\Psi\|_H^2\,dt>
       \frac{1}{576^2 w N^8},\qquad
 w>\frac{e\,l}{108^2N^4}.                                  \tag{7}
$$
The exact signed score and the positive bound now live in the same space. The bulk susceptibility bound in (4) is too large at physical scale.

### A small signed price for the full-period correction

One can eliminate the longer period in the **integrated** scalar response to a controlled accuracy without estimating an eigenvalue derivative in absolute value. Normalize by the top eigenvalue $\lambda_0$ and put
$$
 x=\sum_{\lambda<\lambda_0}m_\lambda(\lambda/\lambda_0)^N,
 \qquad y=\sum_{\lambda<\lambda_0}m_\lambda(\lambda/\lambda_0)^{2N}.
$$
Then $0\le y\le x^2$, $y\le x$ and $A=2\log(1+x)-\log(1+y)$. Throughout the crossing $x\le e^{1/10}-1<.106$. Using $e^{A/2}=(1+x)/\sqrt{1+y}$ gives
$$
 x\le e^{1/20}-1+\frac{e^{1/20}}{2}x^2 .
$$
Using $e^{1/20}<1.05128$ and the previous upper bound in this inequality twice gives $x<.054$. Thus
$$
 1\ge\frac{e^{A/2}-1}{x}
 =\frac{1-y/(x(1+\sqrt{1+y}))}{\sqrt{1+y}}
 \ge\frac{1-.054/2}{1+.054^2/2}>.971.
$$
Consequently, on **every** subinterval $[a,b]$ of the crossing,
$$
 \left|
 \int_a^b \frac{192N^4\,(\mathbb E_Hh-\mathbb E_Fh)}
                         {2(1-e^{-A/2})}\,dt
          -\log\frac{x(b)}{x(a)}\right|<.030 .              \tag{8}
$$
Indeed the first integral is the change in $\log(e^{A/2}-1)$. The discrepancy at each endpoint belongs to the same interval $[\log(.971),0]$. This estimate keeps cancellation between the two endpoints even through internal reversals. It is not a total-variation bound. In particular a complete crossing requires
$$
 \log\frac{x(u)}{x(l)}
 \ge \log\frac{e^{1/20}-1}{e^{7/400}-1}+\log(.971)>1.03 .   \tag{9}
$$
The last inequality follows for example by the exponential series with a geometric remainder. The residual integrand for $\log x$ has the explicit form
$$
 \sum_{\lambda<\lambda_0}
 \frac{m_\lambda(\lambda/\lambda_0)^N}{x}
 N\left(
 \frac{\operatorname{Tr}(E_\lambda K')}{m_\lambda\lambda}
 -\frac{\langle\Omega,K'\Omega\rangle}{\lambda_0}
 \right).
$$
Differentiate the trace and the simple top eigenvalue to get this expression. Thus a crossing demands a change in the excited trace relative to the top, with the sign of the average preserved. This score is not bounded above here at the required constant.

## 3. Which part of the actual radial history carries the time score

Use the two radial conditional expectations of [root 1793, lines 51–86 and 173–185](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L173), on the rectangular lattice with its own periodic distance in each direction. For a fixed $1\le s\le N/16$ retain collars
$$
 s+2j<\operatorname{dist}_\infty(0,\text{link base})\le s+2j+2
$$
of even $j$ for $P$ and odd $j$ for $Q$. Refresh **all** remaining links, including the inner ball, using the normalized conditional law. Let $C=PQP$ on $\operatorname{ran}P$, $B=1-C$, $S=S_s$, and
$$
 d=\left\lfloor\frac{N/4-s-2}{4}\right\rfloor,\qquad
 m=1+\lfloor d/3\rfloor,\qquad
 n_*=\text{largest power of two at most }m^2 .
$$
Thus $PS=S$ and $0\le C\le1$. Neither $C$ nor $(P+Q)/2$ is the transfer $K$. The radius and conditional law are fixed in all powers at the same $t$. The source's `mask` specifies the refreshed links. Our $P,Q$ names denote the two projections, not two laws. This rectangular extension is on paper.

Let $E_T$ condition on the endpoint slices of the common time slab. For $0\le j\le d$,
$$
 E_T C^j S=E_T(h-\mathbb E_Hh),\qquad
 \Pi C^j S=\Psi.                                             \tag{10}
$$
In fact every action term touches only neighbouring collars since the plaquette link bases are at most one apart in sup distance. Given one parity the other collars are independent, with the inner ball integrated into the first weight. Starting on collar zero, each effective update extends the prefix of dependence by at most one collar. Variables being refreshed outside the incoming prefix can be omitted when computing the conditional mean. The reduced update is again an orthogonal projection and fixes **every** test of the two endpoint slices as long as the incoming prefix misses them. There are at most $2j$ effective updates and the last incoming prefix ends strictly inside $N/4$ by the definition of $d$. The terminal test need not lie in $\operatorname{ran}P$. The initial equality uses conditional nesting. This proves (10) by testing and then applying the smaller projection. It explains why a zero signed band correlation at short times is consistent with a nonzero charge.

For any positive integer $k$, write $J_k=\operatorname{Bin}(2k,1/2)-k$. Expansion of $\cos^{2k}(\theta/2)$ gives
$$
 C^k=\mathbb E T_{|J_k|}(2C-1),\qquad
 \Pr(|J_k|>z)\le 2e^{-z^2/k} .
$$
Here $T_j$ are Chebyshev polynomials of the first kind. For the tail use $\mathbb E e^{vJ_k}=\cosh(v/2)^{2k}\le e^{kv^2/4}$ and optimize both signs. Every polynomial of degree at most $d$ that equals one at $C=1$ reads the same endpoint projection as in (10). Every Chebyshev factor is a contraction. Thus
$$
 \boxed{\|\Pi C^k S-\Psi\|\le4e^{-d^2/k}\|S\|}               \tag{11}
$$
and likewise with $E_T$ in place of $\Pi$ and its corresponding initial vector. In particular
$\|\Pi(C^k-C^{2k})S\|\le8e^{-d^2/(2k)}\|S\|$, exactly zero for $2k\le d$. This is a signed-history cancellation after the indicated projection, not a bound on the entire diagonal band norm.

For $k_0=\lfloor d^2/(8\log N)\rfloor$ and $N$ sufficiently large, (11) gives for every $1\le k\le k_0$
$$
 \left|192N^4\int_I g(t)\,dt
       +192N^4\int_I\langle Z,C^k S\rangle_H\,dt\right|
 \le 768 w/N^4 .                                            \tag{12}
$$
At this single lag one also has the unconditional estimate
$$
 \left(\int_I\|\Pi C^{k_0}S\|_H^2\,dt\right)^{1/2}
 \le \frac3{16\sqrt{e\,l}\,N^2}+\frac{4\sqrt w}{N^8} .        \tag{13}
$$
All earlier bands can therefore be removed from the scalar target up to a vanishing error. This leaves **one** projected terminal response at that lag. A crossing requires the signed average of $-\langle Z,C^{k_0}S\rangle$ to exceed $1/(96N^4)-4/N^8$. Equation (13) cannot exclude this. The factor $\log N$ in the lag matters. At $k$ a fixed fraction of $N^2$, the trivial right side of (11) alone would be a fixed constant in place of $N^{-8}$.

## 4. A weighted terminal estimate at a physical diffusive time

**Theorem 2.** Take $d\ge160$ and $n=n_*/16$. This is a power of two with $n\asymp N^2$, uniformly for the stated $s$. There are explicit real contractions $R_j(C)$ and positive numerical weights $w_j$ such that, for $J=\log_2 n$, $k_j=n/2^{j+1}$, $0\le j<J$,
$$
 \boxed{
 n^2 g(t)=-n^2\langle Z,C^n S\rangle_H
       +\sum_{j=0}^{J-1}w_j
          \big[-k_j^2\langle Z,R_j(C)(C^{k_j}-C^{2k_j})S\rangle_H\big],
 \quad \sum_j w_j<0.000065 .}                               \tag{14}
$$
Terms with $k_j<4$ are zero. The identity is exact, includes the signs, and uses ordinary powers of the same conditional projections. The $R_j$ are spectral multipliers of the radial operator. One cannot remove them from a signed test by treating them as scalars. They can be dropped in a norm upper bound.

### Truncating successive intervals

For a positive integer $k$ and $a>0$ set $b=\lfloor\sqrt{ka}\rfloor$ and form
$$
 p_{k,a}(x)=
 \mathbb E\left[T_{|J_k|}(2x-1)\mid |J_k|\le b\right].
$$
The conditioning event has positive probability. This polynomial has value one at one, degree at most $b$, and absolute value at most one on $[0,1]$. The factor $1-x^k$ in the following bound will preserve the difference of two histories.
$$
 |p_{k,a}(x)-x^k|
 \le \epsilon(a)(1-x^k),\qquad
 \epsilon(a)=\frac{(4a+6)e^{-a}}{1-e^{-1}}.                   \tag{15}
$$
Indeed let $T$ denote the discarded event and $q=\Pr(T)\le2e^{-a}$. The difference is the expectation over $T$ of $p_{k,a}(x)-T_{|J_k|}(2x-1)$, bounded by $2q$. A second bound uses
$0\le1-T_l(2x-1)\le2l^2(1-x)$ from the sine formula. The retained conditional second moment is at most $\mathbb E J_k^2=k/2$ since conditioning removes only its upper tail. Also
$\mathbb E[J_k^2\mathbf 1_T]\le2k(a+1)e^{-a}$ by integrating the tail above $ka$. Thus the second bound is
$2(1-x)(q k/2+2k(a+1)e^{-a})\le (4a+6)e^{-a}k(1-x)$.
Use $1-x^k\ge(1-e^{-1})\min(1,k(1-x))$ to conclude. This proof keeps the zero at $x=1$.

Choose $a_j=16+3j$, $p_j=p_{k_j,a_j}$, and
$$
 p_{\rm all}(x)=x\prod_{j=0}^{J-1}p_j(x).
$$
The final exact step is needed since $\sum_j k_j=n-1$. The degree is bounded by
$$
 1+\sum_{j\ge0}\sqrt{n\,2^{-(j+1)}(16+3j)}
 \le 1+\sqrt n(1+\sqrt2)\sqrt{16+3(1+\sqrt2)}
 <1+11.64\sqrt n\le d.
$$
For the middle inequality use Jensen with normalized geometric weights $2^{-(j+1)/2}$, whose mean index is $1+\sqrt2$. For the last use $\sqrt n\le m/4\le d/12+1/4$ and $d\ge160$. Consequently (10) gives $\Pi p_{\rm all}(C)S=\Psi$.

Expand the difference $p_{\rm all}(x)-x^n$ with the truncated factors on the left and exact powers on the right. For the term with index $j$ the unchanged power is precisely $x^{k_j}$, since $1+\sum_{i>j}k_i=k_j$. Therefore the multipliers in (14) may be taken as
$$
 R_j(x)=\left(\prod_{i<j} p_i(x)\right)
     \frac{p_j(x)-x^{k_j}}{\epsilon(a_j)(1-x^{k_j})},
 \qquad w_j=4^{j+1}\epsilon(a_j).
$$
Use the continuous limiting value at one. Bound (15) gives the contraction property. For $k_j\le a_j$ the polynomial is exactly $x^{k_j}$, so that term vanishes. With $r=4e^{-3}$ the entire weight is at most
$$
 \frac{4e^{-16}}{1-e^{-1}}
  \left(\frac{70}{1-r}+\frac{12r}{(1-r)^2}\right)
 < 65/10^6.                                                 \tag{16}
$$
For a rational check one may substitute $e>271828/100000$ throughout the decreasing expression. This proves (14).

### What (14) says at the crossing

Define the actual terminal and band quantities
$$
 \mathcal T(t)=-n^2\langle Z,C^nS\rangle_H,\qquad
 \mathcal B_j(t)=-k_j^2\langle R_j(C)Z,(C^{k_j}-C^{2k_j})S\rangle_H.
$$
When working only on $\operatorname{ran}P$, read $R_j(C)Z$ as $R_j(C)PZ$. Equivalently use the bounded multiplier on the whole space. The spectral theorem and real self-adjointness justify either reading. A necessary signed price for (29) is
$$
 \overline{\mathcal T}_I+\sum_j w_j\overline{\mathcal B_j}_I
    >\Theta_N,\qquad \Theta_N=\frac{n^2}{96 N^4}.             \tag{17}
$$
For instance either $\overline{\mathcal T}_I>0.935\,\Theta_N$ or some $\overline{\mathcal B_j}_I>1000\,\Theta_N$. This is a statement about signed averages, even if there are reversals during the step. Dropping signs only afterwards gives
$$
 \overline{\mathcal T}_I>
 \Theta_N-0.000065\,
 \overline{\max_{4\le k\le n/2,\ k=2^l} k^2\|(C^k-C^{2k})S\|}_I .       \tag{18}
$$
It is not necessary to introduce a maximum of absolute values to use (17). The first few coefficients in (14) pay for actual bands of macroscopic diffusive time. An enormous band can overwhelm a small coefficient.

For comparison with the previous $n_*$ one can expand the first term by
$C^n=C^{n_*}+\sum_{r=0}^{3}(C^{2^r n}-C^{2^{r+1}n})$.
This step adds exactly four signed responses at the top of the original range. Alternatively $n$ itself can be tested as the terminal time. The small constant in (16) applies to the lower correction only. It is not a bound of $0.000065$ on the charge in (29).

For the exterior session's normalization $X=t s^4 S$, each use of $S$ inside (14) must divide by $t s^4$ **inside** the coupling integral. A bound
$\|(C^k-C^{2k})X\|\le K s^4/k^2$
gives $|\mathcal B_j|\le K/t$. The same conclusion for $\mathcal T$ requires the separate bottom bound on $\|C^n X\|$. Neither follows from the other. The ratio $n^2/N^4$ is bounded below by an absolute positive constant in the stated range. Indeed for large $N$, $d\ge N/24$, $m\ge N/72$, and $n>m^2/32$. Thus uniformly bounded $K$ in both estimates would exclude unbounded-coupling failures. Bounded-coupling starts would still require their own proof.

## 5. Removing high SU(2) indices without changing either measure

**Theorem 3.** Under (2), in the *marked cube only*, keep character indices
$1\le j<J_N=\lceil(8/5)\log N\rceil$ in the normalized response defined below. Denote the centered rectangular predictor of this finite insertion by $S^{<}_s$. Then for every $s\ge1$
$$
 \boxed{\|S_s-S_s^{<}\|_{L^2(H)}
 \le C (1+\log N)^8 N^{-4.32}.}                            \tag{19}
$$
One may take $C=6\cdot10^{12}$. The analogous statement under $F$ uses its own conditional measure and centering. No eigenvalue truncation, change of plaquette weights in the sampled configurations, or restriction to an event is made. In particular the bound holds after any of the contractions used in §§2–4 and costs $o(1)$ even after multiplication by $192N^4$. For the scalar in (1) alone the cutoff can be reduced to $\lceil(3/2)\log N\rceil$ with bound $6\cdot10^{13}(1+\log N)^8 N^{-4.20}$ on the crossing. That smaller cutoff uses a signed two-law comparison and is not used as a vector bound.

### Character response of a marked plaquette

Let $d_j=j+1$, $\chi_j$ be the real character of spin $j/2$, and write
$$
 b_0(t)=\int e^{t\chi(g)}\,dg,\quad
 w_t(g)=e^{t\chi(g)}/b_0(t),\qquad
 R_j(t)=\frac{\int e^{t\chi(g)}\chi_j(g)\,dg}{d_j b_0(t)}.
$$
This $R_j$ denotes the source `spinLevel` ([#1989:71–77,148–160](../LEAN/aperanton/Aperanton/CharactersOfEverySpinOfSU2OnTheLatticeAndTheirOrthonormality4D.lean#L148), [#1999:283–288](../LEAN/aperanton/Aperanton/MomentsOfTheCharacterOfSU2AreBallotNumbersAndTheLevelsOfATilt4D.lean#L283)). The symbol here is local to §5. The polynomial multipliers in (14) are unrelated. The spin levels are nonnegative at $t\ge0$, since each integral of $\chi^r\chi_j$ is a representation multiplicity. The character series and its derivative converge absolutely and uniformly on compact coupling ranges by the estimate below. Thus
$$
 \chi(g)-b_0'(t)/b_0(t)
       =\frac{1}{w_t(g)}\sum_{j\ge1}d_j R'_j(t)\chi_j(g).    \tag{20}
$$
To see the expansion without an assumption on completeness, expand the exponential, use the tensor-power character decomposition at each degree and bound the sum of dimensions with multiplicities at degree $r$ by $2^r$. The scalar term in (20) cancels in centered predictors and in the difference of the two means. Apply (20) at each of the 24 faces with coefficient $1/48$. Denote the tail of the right hand side at a single face $p$ by $Y_{\ge J,p}$.

For a fixed $a>0$ and $s'\ge0$,
$$
 0\le R_j(s')\le C_a(1+s')^{3/2}
        \exp\{2s'(\cosh a-1)-a j\}/d_j .                    \tag{21}
$$
Indeed SU(2) is the unit sphere of quaternions and Haar is normalized surface area by invariance under multiplication. Writing the scalar part as $\cos\theta$ gives density $2\sin^2\theta/\pi$ on $[0,\pi]$. The formula $\chi_j=\sin((j+1)\theta)/\sin\theta$ gives numerator $I_j(2s')-I_{j+2}(2s')$, where $I_k(2s')$ is the coefficient of $z^k$ in $e^{s'(z+z^{-1})}$. All those coefficients are nonnegative. Evaluate the series at $z=e^a$ to bound $I_j$. For the denominator integrate over $0\le\theta\le(1+s')^{-1/2}$ using $\sin\theta\ge2\theta/\pi$, $\cos\theta\ge1-\theta^2/2$. This gives
$b_0(s')\ge8e^{2s'}/[3e\pi^3(1+s')^{3/2}]$.
The product identity $\chi\chi_j=\chi_{j-1}+\chi_{j+1}$ and $|b'_0/b_0|\le2$ give, for $j\ge1$,
$$
 d_j|R'_j(t)|\le d_{j-1}R_{j-1}(t)+d_{j+1}R_{j+1}(t)+2d_j R_j(t).
$$
In particular (21) with a changed constant holds also for $|R'_j|$.

### Four free links and the denominator

For a calculation conditional on all links outside the four bonds of $p$, remove just the factor $w_t(U_p)$. Using $w_t$ in place of the raw weight everywhere in this paragraph only multiplies each partition function by a scalar at fixed coupling. No such scalar is dropped in a tilted integral. All sides are at least four. No other square contains two of the four bonds, and each bond has five remaining incident squares. In this deleted conditional law the four draws are independent. Each has a density which, up to a left or right translation and inversion, is $w_{\kappa_i}$ with $0\le\kappa_i\le5t$. Indeed each staple gives a linear form on a unit quaternion, and the sum of the five unit directions has norm at most five. Write $\mathbb E_0$ for this conditional average and $z_p=\mathbb E_0 w_t(U_p)$.

The average of the spin-$j/2$ representation in a central tilt is $R_j(\kappa_i)$ times the identity by irreducibility and its trace. Translations and inversions only insert unitary factors. Multiplying the four independent averages proves
$$
 |\mathbb E_0\chi_j(U_p)|\le d_j\prod_{i=1}^4 R_j(\kappa_i).
$$
In the **actual** conditional law the tail in (20) cancels the marked weight only in the numerator. Therefore
$$
 \left|\mathbb E[Y_{\ge J,p}\mid\text{outside the four bonds}]\right|
 \le M_J(t)/z_p,\qquad
 M_J(t)= C(1+t)^8 \exp\{17.34\,t-5J\}.                      \tag{22}
$$
Use (21) with $a=2$ on the differentiated level and $a=3/4$ on all four staple levels. The exponent in $t$ is at most
$2(\cosh2-1)+40(\cosh(3/4)-1)<17.34$,
and $2+4(3/4)=5$. The dimension factors leave $d_j^{-3}$ after multiplying, and the powers of $1+t$ total $15/2$. In (21) one may take $C_a=32$ since $3e\pi^3/8<32$. The derivative at $a=2$ costs at most $32(e^2+2+e^{-2})<320$. After dropping $d_j^{-3}$ and summing the geometric series, $320\cdot32^4\cdot 5^6/(1-e^{-5})<6\cdot10^{12}$ suffices in (22). The numerical cosh bound follows, for example, by summing through degree 12 and bounding the positive tail geometrically.

We need an average inverse normalizer, rather than a uniform worst exterior. Let $Z_{\rm del}$ and $Z_{\rm all}$ be the partition functions with normalized weights $w_t$, with and without the specified deletion respectively. Then
$$
 z_p\ge e^{-4t},\qquad
 \mathbb E_{\rm all} z_p^{-1}=Z_{\rm del}/Z_{\rm all}\le 1,\qquad
 \mathbb E_{\rm all} z_p^{-2}\le e^{4t}.                    \tag{23}
$$
For the middle inequality slice the torus in an axis of $p$. The other axes keep their own lengths. Replacing that temporal plaquette by $\chi_j$ is a positive semidefinite insertion. To verify this, before gauge averaging its temporal kernel is the product of one kernel $\chi_j(uv^{-1})$, a representation Gram kernel, and the other positive $w_t$ kernels. Sandwich by the two spatial half factors. The kernel is invariant under simultaneous endpoint gauge transformations. Independent averaging of the endpoint features reduces by Haar invariance to integrating the temporal links, preserving positivity. The resulting insertion traced against the positive power of the ordinary layer is nonnegative. In the expansion of the marked $w_t$, the $j=0$ term is precisely the deletion and all other coefficients are nonnegative. This proves $Z_{\rm all}\ge Z_{\rm del}$. Fubini gives the expectation formula since the outside law acquires one factor $z_p$. The lower bound holds since $|\chi|\le2$. This argument uses the usual marked temporal transfer separately on each periodic box. It does not postulate nonnegativity of arbitrary products of spin assignments.

By (22)–(23), the actual conditional tail has $L^2$ norm at most $e^{2t}M_J(t)$ and absolute first moment at most $M_J(t)$. For each face all four bonds are based inside radius one. Conditioning again on the radius-$s$ exterior, centering and summing the 24 coefficients preserves the bound by contraction and the triangle inequality. With $J=\lceil(8/5)\log N\rceil$,
$$
 (17.34+2)\cdot .19-5\cdot 1.6=-4.3254 .
$$
This proves (19). On the crossing one can instead subtract the marked means in $H,F$ before division by $\sqrt{e^{A/2}-1}\ge\sqrt{e^{.0175}-1}$. Here the first-moment exponent at cutoff $\lceil1.5\log N\rceil$ is $17.34\cdot.19-7.5=-4.2054$. The absolute estimates were used on discarded terms only. The remaining marked low response still uses both original normalizers, and the sign of the covariance has not been replaced by a sum of absolute responses.

## 6. The unpaid term and the rate it must meet

Here is one way to state the result as a single signed Wilson integral. It also distinguishes the three separate spectral operations. For the same fixed $s$ during a step, let
$$
 k_0=\left\lfloor d^2/(8\log N)\right\rfloor,\qquad
 b_N=8\log N/k_0,\qquad
 U_N(t)=\Pi\,\mathbf1_{(0,b_N)}(B)\,C^{k_0} S_s^{<},\qquad
 \mathcal R_N(t)=-\langle Z,U_N(t)\rangle_H .
$$
Here $S_s^{<}$ uses the index cutoff in (19). First compute a marked conditional predictor, then the true radial history and its spectral projection, and **last** the scalar time-transfer diagonal. The projection $\Pi$ need not commute with $C$. The small radial interval is of order $(\log N)^2/N^2$ in update units. Its variable is not physical energy. All spectral measures here carry their vector masses.

The $B=0$ space in the first range is constants. Equality in the two projection contractions forces membership in both retained sigma-fields. These are disjoint coordinate sets and the unrestricted positive density is equivalent to product Haar. Hence there is no atom there for the centered $S_s$ or $S_s^{<}$. For large $N$ one has $b_N<1$ and $(1-b_N)^{k_0}\le N^{-8}$. Apply the high-band estimate first to the exact $S_s$ of norm at most one. Combine (11) and (19) by contraction. This yields the uniform estimate
$$
 \boxed{\|\Psi-U_N(t)\|_H\le
 \varepsilon_N:=5N^{-8}+C_0(1+\log N)^8 N^{-4.32}.}          \tag{24}
$$
The choice $C_0=6\cdot10^{12}$ is independent of the rung, the large base and the radius in the displayed ranges. This deliberately loose prefactor gives an asymptotic bound. Spectral cutoffs are measurable in $t$ by bounded continuous approximation of the open interval, after transporting the positive finite-volume density to Haar. In detail, on compact parameter intervals the conditional averages applied to continuous vectors vary continuously by their integral formulas and strictly positive denominators. Extend by density and the contraction bounds, and then use polynomial approximation and strong limits. The same argument for the transferred kernel projection was given in §2.

In particular on the actual crossing,
$$
 \boxed{\left|G(\gamma)-G(\alpha)
       -192N^4\int_I\mathcal R_N(t)\,dt\right|
          \le 192 w N^4\varepsilon_N=o(1).}                 \tag{25}
$$
The proof uses the same $D$ throughout. No replacement of $H$ by a cubic law on the radial side is justified. More generally (25) holds on a subinterval of the strip of defect values with its own endpoint difference of $G$. By (4) and (24) the quantitative upper estimate available here is
$$
 \|\mathcal R_N\|_{L^2(I,dt)}
 \le \frac3{16\sqrt{e\,l}\,N^2}+\sqrt w\,\varepsilon_N .
$$
The threshold is instead the **signed** integral
$$
 \int_I\mathcal R_N(t)\,dt
 \ \ge\ \frac{G(\gamma)-G(\alpha)}{192N^4}-w\varepsilon_N    \tag{26}
$$
at a failed step. For example, a uniform upper bound $1/(600N^4)$ on this signed integral for candidate crossings at all sufficiently large dyadic bases and all their steps would contradict (26). An $L^2$ upper bound below $1/(600\sqrt w\,N^4)$ is stronger than needed. On steps of order-one width the present integral upper bound misses the scale by $O(N^2/\sqrt l)$ in the normalized charge. This is a gap between estimates, not a lower bound on the actual error. An estimate that holds only as $i\to\infty$ still has to address possible failures at bounded couplings as $M$ varies.

In particular, on a crossing the positive diagonal norm estimate has isolated a small part of the original field. It does **not** bound the whole vector $\mathbf1_{(0,b_N)}(B)C^{k_0}S_s^{<}$ by $N^{-2}$. Even that stronger rate would not be $N^{-4}$. The estimate at the longer time $n_*/16$ is (14)–(18), with its explicit remaining terminal and band charges. The two time scales must not be identified.

### Comparison with the exterior work

I coordinated with the exterior-fluctuation session and checked its [harmonic-alignment paper](../III_WilsonCube_HarmonicAlignmentAndSignedPathEnergy_20261227_23797073A7F5.md), commit `2692ee12c1`, §§1 and 7, as well as its [signed-history calculation](../III_WilsonCube_SignedPoissonHistoriesAndInteriorExchange_20261227_23797073A7F5.md), §§1–2. These are paper reports. The harmonic-alignment estimate applies to the two periodic side tuples **separately**, at sufficiently large coupling with all sides divisible by four and shortest side at least the coupling. It reports $V_R\lesssim t^{-10/3}$ for $R$ at least order $t^{1/6}$, and $O(t^{-1/3})$ for the squared low-frequency mass and related heat quantities on $X=t s^4 S_s$ at $s=\lfloor t^{1/8}\rfloor$ and the indicated large heat times. In the unscaled predictor that gives a norm bound of order $t^{-5/3}$ in that range. This power of $t$ alone cannot pay the physical factor $N^4$ at $t\asymp\log N$.

For the same $H$ law, a move to a larger collar $s'$ inside the time cuts gives exactly
$\langle Z,S_s-S_{s'}\rangle_H=0$ by nesting. In fact $\Pi(S_s-S_{s'})=0$. The entire projected signal survives on the new collar. This equality at zero updates does not say $C^k$ commutes with that move. The common slab density is measurable on the endpoint field and the larger common radial exterior, whereas the retained parity of the interior radial masks can redraw endpoint links. In a two-completion calculation with a shared exposed exterior its marginal changes once. No factor $D^2$ belongs in that change of law. The one-sided variance transfer of the [previous paper, §§8.5–8.6](WILSON_SIGNED_WINDOWS_AND_TRANSFER_PURITY_20261227_615C4A_6F42.md#L632) has not been used to control any omitted mode.

## 7. Verification ledger

The prior two papers remain as committed at `fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2`. The two-path repository guard success there was a file check. The earlier coordinated Lean request expired after 540 seconds **before Lean started**. No inference about the draft's elaboration follows from either event.

I reread (29)–(33), the actual conditional operators and the Wilson source, and checked direct import positions in [Aperanton.lean](../LEAN/aperanton/Aperanton.lean) through `5a71b6337304359cf8847c13491aab4b11eaa033`. The changes to the direct root sources since those papers at that snapshot were [#2912](../LEAN/aperanton/Aperanton/AnEventWithRoughPlacesIsRareAsSoonAsTheSameEventWithoutOneIs4D.lean#L12) and [#2913](../LEAN/aperanton/Aperanton/AFieldOfSU2IsCutOffRoundABoxAtTheSizeOfItsPlaquettesThere4D.lean#L12). They concern an event comparison with local roughness bounds and a geometric field cutoff. Neither is an estimate of (26). The other key source anchors are given at their uses. In particular [#1698:114–122,182–188](../LEAN/aperanton/Aperanton/FirstRetainedContributionToTheWilsonShellGains4D.lean#L114) and [#1790:47–52,108–131](../LEAN/aperanton/Aperanton/AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D.lean#L108) fix the cube prediction, centering and shell pairing. [#1793:424–430](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L424) uses powers of the random parity mean for `heatEnergy`. It is not a source proof of (14).

No new Lean process, shared edit to a source root, aggregate build or axiom probe was used for this follow-up. The conditional implications concern only the stated SU(2) bare Wilson trajectory. The first-failure estimate has not been closed, so this paper does not supply the cold hypothesis of [#2908:1326–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1326). Its remaining field, normalization and reconstruction requirements are independent.
