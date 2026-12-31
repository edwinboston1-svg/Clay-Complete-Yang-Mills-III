# Local angular loss in the invariant Wilson transfer

27 December 2026. This continues [Slow angular modes, especially (8), (19)–(26)](SimultaneousLayerFluctuationsInThePinnedWilsonReturns4D.md), abbreviated below as S. I give a bound for a further part of the invariant transfer, using rotations of a selected set of tangential links. It includes unrestricted spin at a specified link and growing polynomial spaces on growing sets of links. This is an endpoint calculation. No integration in heat time or extrapolation to zero heat time is used.

## Quantifiers and kernels

Use [CG418 §§1, 2 and 9](https://chatgpt.com/library/file/libfile_fde3_f-5814aea28ffc8191bf55796f76e9a944_78ed59bab5b08191b94c49438ccfef53), [RC327](https://chatgpt.com/library/file/libfile_fde3_f-652a7704e3ac819193e03b90bfff8c17_78ed59bab5b08191b94c49438ccfef53) and [LF274 §§1–2](https://chatgpt.com/library/file/libfile_fde3_f-ceeb4fe57d308191a926bce2f5e440e4_78ed59bab5b08191b94c49438ccfef53). Fix the positive head normalizations, separation range, rate $\gamma>0$ and desired leading price before $n$, the ordered possibly repeated list of F112 and F123 heads and $\delta$. On the same $K(m)\ge m$ schedule, eventually for this tuple, $R=\lfloor\delta/(16a_m)\rfloor$, $4\mid N$, $N>8R+8$, $1\le\beta\le N$, $\beta=\Theta_\delta(\log R)$, with $a_m d_\infty(z_i,z_j)\ge\delta/3$. Constants in the finite estimates below are numerical. The onset can depend on the tuple. All deterministic inequalities hold for every placement, every sign and every residual history under consideration.

At each stage $j=1,\ldots,R$ the bases have radius $r=2R+1-j$ in all boxes. Use the designated paths first, then the remaining raw first layer or the prescribed tree and square solves of LF274. At each actual prefix $h$, including an incompletely disclosed record or predictable stop, keep all preceding data. The step uses one fresh raw link in the given isometric frame. Do not condition on a future completion or survival.

Write $w_h(z,U)$ for the full ordinary Wilson weight in the remaining raw variables $U$ at the same trial $z$, including every held factor, with reference probability Haar $dz\,dU$. Constants independent of the remaining variables can be kept. Use precisely
$$
 X=(\lfloor R/2\rfloor+1)^4\sum_i u_i\psi_{h_i}(z_i),\quad
 S_0=\sum_i u_i\sum_{x\in z_i+[0,\lfloor R/2\rfloor]^4}\psi_{h_i}(x),
 \qquad u_i=32R\epsilon_i/c_{h_i},
$$
where each stencil has its fixed ordinary periodic center as in S §1. With
$$
 a(z)=\int w_h\,dU,\quad b(z)=\int e^{S_0}w_h\,dU,\quad x(z)=\int Xw_h\,dU,
 \qquad A=\int a\,dz,\ B=\int b\,dz,\ X_0=\int x\,dz,
$$
the incoming kernels have densities $w_h/A,e^{S_0}w_h/B$, the trial densities are $a/A,b/B$ and the two child densities are $p=w_h/a,q=e^{S_0}w_h/b$. In particular
$$
 \ell=\log(b/a)-\log(B/A),\qquad Y=x/a-X_0/A-\ell .
$$
Use $\mu=(p+q)dU/2$ **at the child**. This is an algebraic device for those two normalized child expectations. It does not reweight the incoming record. The invariant-frame score $F=\nabla_z\log w_h$ and centered $F_0=F-E_\mu F$ give
$$
 L=\nabla_z\ell=E_\mu[F_0 b_L],\qquad C=\nabla_z Y=E_\mu[F_0 b_C],
 \qquad b_L=2\frac{q-p}{p+q},\qquad b_C=\frac{2p}{p+q}(X-x/a)-b_L .
$$
The bounds are $12\beta$ for the force in $L^2$, $B_L=2$, $B_C=2+A_X/\sqrt2$ for the two insertions, with $A_X=32(\lfloor R/2\rfloor+1)^4\sum_i|u_i|$. No change in $h,z$ or the law is made when taking the difference.

## A loss on genuine tangential spaces

Use the tangents $Y_s$ in S §6 for an intermediate $s$. Let $T f$ be the prediction of a centered scalar $f(Y_s)$ at another intermediate shell, towards either side, under $\mu$. In the joint space put
$$
 \mathscr D(f)=\|f-Tf\|^2=\|f\|^2-\|Tf\|^2 .
$$
All the statements below hold for the invariant subspace. In fact the next two estimates hold without that restriction.

**One spherical harmonic.** Choose any one tangential link. Consider a function $h$ that is a degree-$k$ spherical harmonic in that link for each fixed value of the others, for any $k\ge1$. Its coefficients in the other links are unrestricted. Set $f=h-E_\mu h$. Then
$$
 \mathscr D(f)\ \ge\
 \frac{\lambda^2}{\lambda^2+[(12\beta)^2+36\beta]^2}\|f\|^2,\qquad
 \lambda=k(k+2).                                               \tag{1}
$$
Indeed, fix all other links. The remaining density $p_t$ is proportional to $e^{tU_1}$ in rotated quaternion coordinates, $t\le12\beta$, with its own conditional Haar denominator. The variable $Tf$ is independent of this link as a function of coordinates. The squared prediction error thus dominates the integrated full conditional variance of $h$ in the link. On the round sphere
$$
 -\Delta p_t/p_t=3tU_1-t^2(1-U_1^2),\qquad
 \lambda E_{p_t} h= E_{p_t}\big[(h-E_{p_t}h)(-\Delta p_t/p_t)\big].
$$
The second identity follows by integration by parts and $\int\Delta p_t=0$. Squaring proves the variance lower bound against $E_{p_t}|h|^2$. Integrate and use $\|h\|\ge\|f\|$. Closure in the true norm preserves the estimate. No bound on how many other links a coefficient can read occurs in (1).

**Several degrees on selected links.** Fix $M\ge1$ distinct links of $Y_s$. Suppose $f$ is centered, of total quaternion polynomial degree at most $d\ge1$ in just those links, and its Haar average in the selected links is a scalar independent of the remaining coordinates. Other link dependence is unrestricted subject to that average. In particular this includes every centered polynomial of degree at most $d$ supported on the selected links. Then
$$
 \mathscr D(f)\ge
 \frac{\|f\|^2}{(1+\sqrt e)^2(24e\pi\beta M)^{4d}}.             \tag{2}
$$

For each selected link independently draw a Haar quaternion $H$. Write $H=AB$ for unit imaginary quaternions $A,B$ by taking $A$ perpendicular to $\mathrm{Im}\,H$ and $B=-AH$. A fixed first nonzero projected coordinate axis gives a measurable perpendicular with an arbitrary choice at a real $H$. Multiply the link on the right by
$$
                (\cos t+A\sin t)(\cos t+B\sin t).
$$
Write the simultaneous move as $R_t$. For fixed auxiliary draws it preserves reference Haar. Its speed on each link is at most two. The six faces bound the change of the log density under this move or its inverse by $24\beta M |t|$. The core factor is untouched, as are the trial, all pins and both child normalizers. Thus for $0\le t\le t_0=1/(24\beta M)$,
$$
 \| f\circ R_t-f\|_{L^2(\mu\times{\rm draws})}
 \le(1+\sqrt e)\sqrt{\mathscr D(f)}.                           \tag{3}
$$
Subtract the same $Tf$ in both terms, since its coordinates were not moved. At $t=\pi/2$ independent Haar multiplication instead gives
$\|f\circ R_{\pi/2}-f\|\ge\|f\|$ by conditional Jensen and the constant-average assumption.

Each moved coordinate is linear in $1,\cos(2t),\sin(2t)$. Hence $w^d(f\circ R_t-f)$ is a polynomial of degree at most $2d$ in $w=e^{2it}$ with values in the joint $L^2$ space. Evaluate at $w=-1$ by interpolation at $w_j=\exp(2ij t_0/(2d))$, $0\le j\le 2d$, with $i$ the imaginary unit. Spacings are at least $4|j-l|t_0/(2d\pi)$ by the sine bound. The sum of the absolute Lagrange coefficients is at most
$$
 (\pi d/t_0)^{2d}\sum_{j=0}^{2d}\frac{1}{j!(2d-j)!}
 \le(e\pi/t_0)^{2d}.
$$
This proves (2) by (3). The constant-average restriction is substantive. A function of the unselected links alone would evade this argument. No approximate projection of general functions to a fixed degree is asserted.


## A bound that includes every complementary mode

There is no reason for gauge invariance to imply the hypothesis of (2) on a selected subset. For example the centered trace of a tangent square disjoint from that subset is invariant and is unchanged by that average. The tangential prediction of the actual signed input is a ratio of integrals over the rest of the lattice. The argument never substitutes a polynomial for that ratio.

Here is an explicit estimate with neither a degree nor a support assumption. Put
$$
 a_0=\lfloor R/2\rfloor+3,\qquad b_0=R-2,\quad L_0=b_0-a_0,\quad
 M_\partial=6n[(2R+1)^4-(2R-3)^4],\qquad \alpha=e^{-4\beta M_\partial}.
$$
Between $Y_s$ and $Y_{s+1}$, $a_0\le s<b_0$, let $K_s(x,y)$ be the integral over the intervening normals of the crossing exponentials. All vertices of such a face are at $s$ or $s+1$, so the base count of S §5 bounds their number by $M_\partial$. The conditional outward transition has the form
$$
 P_s(x,dy)=\frac{K_s(x,y)\,d\nu_s(y)}{\int K_s(x,y')\,d\nu_s(y')},
 \qquad P_s(x,dy)\ge\alpha\,d\nu_s(y).                        \tag{4}
$$
Here $\nu_s$ is the probability obtained by normalizing the tangential weight times **all** outgoing partition factors at $y$ after omitting just that crossing. The incoming factor at $x$ cancels in this conditional. The numerator kernel is at least $e^{-2\beta M_\partial}$, and the denominator at most $e^{2\beta M_\partial}$. This is also valid when the incoming joint tilt is very large. The mixture in the core is internal to the incoming factor.

Write $T_s f=E_\mu[f(Y_s)\mid Y_{s+1}]$. For a centered $f$ and a unit test $g$ on $Y_{s+1}$ subtract the measure $\alpha\mu_{Y_s}\otimes\nu_s$ in the joint pairing. Its pairing is zero. The remainder is positive, has input marginal $(1-\alpha)\mu_{Y_s}$ and output marginal dominated by $\mu_{Y_{s+1}}$. Thus
$$
                  \|T_s f\|\le\sqrt{1-\alpha}\|f\|.           \tag{5}
$$
The same bound holds for the adjoint on centered spaces. In particular the entire true current satisfies $|D|\le12\beta B_D(1-\alpha)^{L_0/2}$, $D=L,C$. While strict at finite size, this estimate is much too weak for (51).

Use the good tangent events, conditional failure bounds $\delta_s$ and centered orthogonal projections $W_s$ of S (18)–(20). Insert $W_s$ at **every** level from $a_0$ through $b_0$. Denote the new endpoint contraction by $D_W$. Since the two neighboring transfers are true single steps, even after insertions at other levels, both inputs to any junction satisfy S (20). The projection identity pairs their two errors. This gives, with $c_0=\log(2/\sqrt3)/4096$,
$$
 |D-D_W|\le12\beta B_D\,b_{\rm sh},\quad
 b_{\rm sh}=\frac{\Xi}{1-\Xi},\qquad
 \Xi=\sum_{s=a_0}^{b_0}\delta_s\le nR e^{-c_0R^3}.
                                                               \tag{6}
$$
Unlike a restriction of the interior of a band by one joint indicator, this choice inserts the centering at every level. Each step retains (5).

Partition the $L_0$ steps consecutively into $q_*=\lceil\sqrt R\rceil$ bands whose lengths differ by at most one. Write $A_j$ for the product of the $W_{s+1}T_sW_s$ in band $j$, $T^{(j)}$ for its unmodified product, $L_j$ for its length. Duplicate projections coincide. For any centered unit inputs, the interior insertion argument just used applies in operator norm. At either end use (20) on the prediction arriving from the other end. Hence
$$
 \begin{aligned}
 \|A_j\|&\le(1-\alpha)^{L_j/2},\\
 \|A_j-W_{\rm end}T^{(j)}W_{\rm start}\|&\le b_{\rm sh},\\
 \|A_j-T^{(j)}\|&\le b_{\rm sh}+2\sqrt{b_{\rm sh}}.          \tag{7}
 \end{aligned}
$$
In particular (5) controls all the complementary angular modes simultaneously. No endpoint product in (6) or (7) uses the incoming law for a different trial.

## What the local loss actually pays

Work on centered gauge-invariant tangential inputs. In each band choose either one of the spaces in (1) or (2), taking the closed linear space for a **fixed** link and spin, or a **fixed** selected set and degree, respectively. In (2) the condition that the selected-link Haar average is scalar cuts out a linear space. The orthogonal projection $P_j$ onto the chosen space uses the true marginal. Taking the closure, intersecting with the invariant space and subtracting scalar means preserve the stated lower bounds. The choices can be fixed by coordinates alone. There is no assertion of the same loss on the span of different choices.

Use $g=R^{-1/8}$. In (1) the lower bound exceeds $g$ eventually for **all** $k\ge1$ since $\beta=\Theta_\delta(\log R)$. In (2) require
$$
      (1+\sqrt e)^2(24 e\pi\beta M)^{4d}\le R^{1/8}.              \tag{8}
$$
Examples are $M\le R^{1/(64d)}$ with fixed $d$ eventually, or $M\le\log R$ and $1\le d\le\log R/(128\log\log R)$ eventually. Both conditions allow polynomial dependence on all the other coordinates with no degree limit only when the scalar-average condition on the selected links holds. A purely local degree-$d$ polynomial of the selected links always satisfies it. Taking every tangent in one large shell would make the average scalar for any $L^2$ test (at fixed finite volume), but the size of that set violates (8) even at degree one.

Thus $\|T^{(j)}P_j\|\le\sqrt{1-g}$ and (7) gives $\|A_jP_j\|\le\sqrt{1-g}+b_{\rm sh}+2\sqrt{b_{\rm sh}}$. Put
$$
 \theta=\frac{160\log R}{q_*},\quad r=\sqrt g/2,\quad
 U_j=1_{(e^{-2\theta},1]}(A_j^* A_j),\qquad
 B_j(\zeta)=A_j(U_j+\zeta(1-U_j)).
$$
For $|\zeta|\le e^\theta$ we have $\|B_j(\zeta)\|\le1$, and orthogonality of the images gives
$$
 \|B_j(\zeta)P_j\|\le e^\theta\|A_jP_j\|\le\sqrt{1-g/2}         \tag{9}
$$
eventually. Indeed $\theta=o(g)$ and $b_{\rm sh}+2\sqrt{b_{\rm sh}}=o(g)$. The singular subspaces in $U_j$ are finite dimensional by compactness of the single-step kernels in finite volume. For $|w|\le r$, Cauchy on the orthogonal input pieces gives
$$
 \|B_j(\zeta)(P_j+w(1-P_j))\|
       \le\sqrt{1-g/2+r^2}\le e^{-g/8}.                       \tag{10}
$$
This does not commute $P_j$ with $U_j$ or the physical prediction.

With the original initial and final predictions on $Y_{a_0},Y_{b_0}$, form the vector polynomial $H_D(\zeta,w)$ by composing the operators of (10) in order and pairing as in S §4. Thus $H_D(1,1)=D_W$. Write $p_{ab}$ for its coefficients. Define
$$
 a_*=\lceil q_*/4\rceil,\quad
 b_*=\left\lfloor\frac{q_* g}{16\log(1/r)}\right\rfloor,\qquad
 D_{\rm rest}=\sum_{a<a_*,\ b>b_*} p_{ab}.
$$
All angular projections, weights and subsets are the same for the two terms in $b_C$. First bound the part $a\ge a_*$ at $w=1$ on the circle $|\zeta|=e^\theta$ by (9)'s contraction of $B_j$. Next use (10) on the two circles for $a<a_*, b\le b_*$. The two sums of coefficient bounds are respectively at most $12\beta B_D$ times
$$
 \frac{R^{-40}}{1-e^{-\theta}},\qquad
 \frac{e^{-q_* g/8}\,r^{-b_*}}{(1-e^{-\theta})(1-r)}
 \le\frac{2 e^{-q_*g/16}}{1-e^{-\theta}}.
$$
Call the sum of the first and the last displayed quantities $b_{\rm ang}$. In particular
$$
 |D-D_{\rm rest}|\le12\beta B_D(b_{\rm sh}+b_{\rm ang}),\qquad
 |D_{\rm rest}|\le12\beta B_D\big((1-\alpha)^{L_0/2}+b_{\rm ang}\big).
                                                               \tag{11}
$$
The latter is an explicit bound for the sum still involving the complementary modes, by (7) and the two coefficient errors. Projecting independently and adding absolute values over subsets would lose this comparison. Both bounds concern the actual signed input, which was never placed in the local polynomial space.


## Enforcing the selected-link average on the actual predictions

There is an invariant scalar to check. For example let $V$ be the unselected tangents at a shell, $p_V,q_V$ their two normalized marginal densities against product Haar. Put $m_V=E_p[X\mid V]-x/a$. The actual conditional expectations of the two signed insertions are
$$
 E_\mu[b_L\mid V]=2\frac{q_V-p_V}{p_V+q_V},\qquad
 E_\mu[b_C\mid V]=2\frac{p_V m_V-q_V+p_V}{p_V+q_V}.          \tag{12}
$$
Both are scalar functions of $V$. Gauge invariance preserves them. The conditional expectation in (12) is also different from uniform Haar averaging in the selected coordinates. No vanishing of (12), or of its pairing with the conditional force, follows from S (17).

I now restrict **every** retained junction vector to a polynomial space with scalar selected-link Haar average, paying the approximation error only on actual bounded predictions. The degree in this statement is larger than that in (8).

### A polynomial with unit Haar average and small Wilson second moment

On the negative 1-face of the first box at level $s$, choose $m_0=\lceil\log R\rceil$ disjoint stars centered on direction-0 tangent links. Take their base coordinates in the other three directions from the multiples of four in $[-\lfloor s/2\rfloor,\lfloor s/2\rfloor]$. There are $P_s\ge R^3/4096$ choices eventually, as in S (18). A star consists of the four incident squares in transverse directions $\pm2,\pm3$. They share only the central link. The selected set $\Lambda_s$ has $M=13m_0$ links. It is disjoint from the positive 1-face patch tests defining $W_s$ in all boxes.

For $d_0=\lceil8\beta\rceil$ use the polynomial at one star
$$
 D_0=\prod_{p\ \rm in\ star}\left(\frac{1-\tfrac12\operatorname{Re}\operatorname{tr}U_p}{2}\right)^{d_0},
 \qquad D_1=D_0/\int D_0\,d\lambda_{\rm star}
$$
with product Haar $\lambda_{\rm star}$. Conditional on the common link in this reference integral the four squares are independent Haar, by a private link in each. For one Haar square of polar angle within $(1+d_0)^{-1/2}$ of $\pi$, the corresponding power is at least $1-d_0/[4(1+d_0)]\ge3/4$. The polar probability is at least $8/[3\pi^3(1+d_0)^{3/2}]$ by the sine bound. Consequently the denominator is at least $[2/(\pi^3(1+d_0)^{3/2})]^4$.

In the **physical** conditional law given everything except the central link, its weight is the six-face exponential divided by its own Haar integral. That denominator is at least one by Jensen, since each trace is linear in the link and has Haar mean zero. On the event that all four half-traces are at most $-3/4$, the other two are at most one each, so the sum of all six full traces is at most $-2$. The conditional probability is at most $e^{-2\beta}$. On the complement $D_0^2\le(7/8)^{2d_0}$. Therefore, uniformly in the complement of the star,
$$
 E_\mu[D_1^2\mid\text{outside star}]
 \le(\pi^3/2)^8(1+d_0)^{12}
       [e^{-2\beta}+(7/8)^{2d_0}]\le e^{-\beta}                \tag{13}
$$
eventually. Only the six-face normalization was used. Internal factors depending on the other free links are retained in the outer integral. The same calculation applies to both child laws. Multiply the $D_1$ over the selected stars to get $D_s$. By disjointness and successive conditioning,
$$
 \int D_s\,d\lambda_{\Lambda_s}=1,\quad
 E_\mu[D_s^2\mid\text{outside }\Lambda_s]\le e^{-\beta m_0},
 \qquad \deg D_s\le16d_0m_0 .                                \tag{14}
$$
The construction is invariant. For any bounded invariant function $f$ on the tangents let $\mathcal A_s$ average in $\Lambda_s$ against product probability Haar. Then $f-D_s\mathcal A_s f$ has identically zero such average and is within $\|f\|_\infty e^{-\beta m_0/2}$ of $f$ in the true marginal norm. Centering the result changes its average by just a scalar and cannot increase its distance to centered $f$. In particular even an invariant scalar $f(V)$ can be represented to this accuracy by $f(V)(1-D_s)$ before centering. This explains why it would be incorrect to infer smallness of that scalar from the average condition alone.

### A degree bound for the true predictions

At a junction the input from the unmodified past of the $W$-product is a normalized prediction of a bounded function of other links, followed if necessary by $W_s$. The first such input predicts $b_D$. Subsequent ones predict the previous tangent function. A centered input of sup norm $B$ has $\|W_s f\|_\infty\le B/(1-\delta_s)$ since $|E[1_{G_s} f]|\le B\delta_s$. The product of all these factors is at most $1/(1-\Xi)\le2$. Thus throughout the true masked product the incoming bounds are $2B_D^\infty$, where $B_L^\infty=2$, $B_C^\infty=2+2A_X\le3B_C$. All claims here concern the predictions **before** the additional polynomial projections.

Here are details of uniform approximation in the selected coordinates. Write $f$ for a prediction before $W_s$ of a function bounded by $B$ and independent of these coordinates as raw variables. On varying one selected link by $\exp(tu)$ with unit imaginary $u$, the numerator and denominator both integrate the full joint weight. The only variable factors are six faces. The normalizing coefficients $1/a,1/b$ at the original pivot are constant. The log of the variable factor has imaginary part of magnitude at most $12\beta\sinh h<1/4$ for $|\mathrm{Im}\,t|\le h=1/(100\beta)$ by the quaternion linearity of each trace. The real part of the integrated denominator is at least $\cos(1/4)$ times the integral of the modulus of the weight. Hence the ratio extends analytically with bound $2B$ in the strip. This argument works for each coordinate separately with all other selected coordinates real.

For one coordinate use the convolution whose central kernel at angle $t$ is
$$
          \sum_{j=1}^{N_0+1} j\frac{\sin(jt)}{\sin t},
   \qquad N_0=\lceil(1+\beta)(\log R)^3\rceil .
$$
It is polynomial of degree at most $N_0$ in the link and has operator sup norm at most $(N_0+2)^3$. To see its error, average $f(x\exp(tu))$ over the uniform axis $u$, obtaining an even periodic function $a(t)$ with $a(0)=f(x)$. The convolution is the derivative at zero of the sine series of $a(t)\sin t$ through frequency $N_0+1$, by the Haar polar density. The full derivative is $f(x)$. Shifting the Fourier integrals to the strip edges bounds each sine coefficient by $8B e^{-hj}$. Thus the remaining derivative tail is bounded by $8B e^{-hN_0/2}/(1-e^{-h/2})^2$. The real sphere convolution is equivariant under left and right multiplication and preserves constants.

Tensor these operators on the $M$ selected links. By telescoping with the one-coordinate error on the original function, the error is at most
$$
 B\,\varepsilon_0,\qquad
 \varepsilon_0=8M(N_0+2)^{3M}e^{-hN_0/2}/(1-e^{-h/2})^2
               \le R^{-40}                                  \tag{15}
$$
eventually. Indeed the negative log term is at least $(\log R)^3/200$ in magnitude while the other log terms are $O_\delta(\log R\log\log R)$. The indicator in $W_s$ is independent of the selected links. Thus for an input after $W_s$ one can multiply the approximant by that indicator and subtract the same constant inside it as used for the true input. This keeps the sup error and the degree.

Let $\Pi_s$ be true orthogonal projection on the centered invariant space with total selected degree at most
$$
                  d_{\rm hi}=\max(M N_0,16d_0m_0)
$$
and scalar selected Haar average. The coefficients on the unselected links can be arbitrary square-integrable functions. This is a closed space since at fixed volume the positive marginal density is bounded above and below relative to product Haar. All projections are on physical probability spaces. They are measurable in the trial, for example by centering a fixed countable dense family in the corresponding uncentered space and taking limits of finite orthogonal projections. The family can be chosen by Haar averaging continuous polynomials over the gauge group and removing variable selected-link averages. For this last operation subtract the average itself and allow constants. Gauge averaging commutes with selected Haar integration.

Apply (14) to the approximant of (15), then center it. This gives, for each actual masked input $f_s$ just described,
$$
 \|(1-\Pi_s) f_s\|_2
 \le 2B_D^\infty\{\varepsilon_0+(1+\varepsilon_0+2)e^{-\beta m_0/2}\}
 \le 32 B_D R^{-40} .                                        \tag{16}
$$
The extra 2 allows for the constant in $W_s$. Here $e^{-\beta m_0/2}\le R^{-40}$ eventually. This estimate uses no control on the sup norm of a projected vector or of a normalized singular mode.


## Correction error over the whole expansion

Insert $\Pi_s$ at the $q_*+1$ band boundaries, including the first and last, between the two copies of $W_s$ at an interior boundary. Equivalently replace $A_j$ by
$$
                  \bar A_j=\Pi_{\rm end} A_j\Pi_{\rm start}
$$
and keep the same two outside predictions. Denote the contracted result by $\bar D$. Insert these projections from the force end back towards the source. In each difference the source side is exactly the unprojected $W$-product up to the indicated junction. This is why (16) applies at **each** insertion. The remaining factors have norm at most one. Consequently
$$
 |\bar D-D_W|\le12\beta B_D b_{\rm corr},\qquad
 b_{\rm corr}=32(q_*+1)R^{-40}.                               \tag{17}
$$
For any orthonormal family $(e_i)$ of modes at any such comparison, and any remaining contraction $V$, the simultaneous cost satisfies
$$
       \sum_i|\langle e_i,V(1-\Pi_s)f_s\rangle|^2
                      \le 32^2 B_D^2 R^{-80}.                \tag{18}
$$
This is Bessel applied to (16). It is uniform in the family including its size. There is no summation of a per-mode tolerance times the number of modes.

Every nonzero input or output singular vector of $\bar A_j$ is already in the corresponding range of $\Pi$. On every such vector the projection error is **zero**, the selected average is scalar and the degree bound is $d_{\rm hi}$. Each projected factor has norm at most one on the whole ambient space. For a unit vector of this range the scalar average itself is at most $e^{12\beta M}$ in absolute value, by the general bound in the next paragraph. Only the orthogonal projection is applied to these modes. Applying $f\mapsto f-D_s\mathcal A_s f$ afresh to each singular vector would be a different operation.

For comparison the literal polynomial correction on arbitrary functions has
$$
 \|D_s\mathcal A_s f\|_{L^2(\mu)}
 \le e^{-\beta m_0/2}\|\mathcal A_s f\|_{L^2(\mu_V)}
 \le e^{12\beta M-\beta m_0/2}\|f\|_{L^2(\mu)}.                \tag{19}
$$
Indeed at most $6M$ faces change when replacing the selected coordinates. The conditional density relative to their Haar, even with the full complement fixed, is at least $e^{-24\beta M}$ by comparing any two values and the conditional normalizer. This survives integration at fixed $V$. Use Cauchy and (14). The last bound need not be small. The much smaller (17)–(18) rely on the actual bounded source and the order of the telescoping. They are not assertions of a small norm for this literal correction on arbitrary unit vectors.


### Inner products, conditional adjoints and mode sums

Here are the measures used in (16)–(18). Restore the indices $h,z$ and set $a_s(y)=\int w_h(z,U)\,dU_{\ne Y_s}$ at $Y_s=y$, with $b_s(y)$ defined by inserting $e^{S_0}$. Write $a_{st},b_{st}$ for the corresponding two-shell integrals. These are unnormalized. With probability Haar $dy$ on free tangents,
$$
 m_s(y)=\tfrac12(a_s(y)/a(z)+b_s(y)/b(z)),\qquad
 m_{st}(y,x)=\tfrac12(a_{st}(y,x)/a(z)+b_{st}(y,x)/b(z)).
$$
Their integrals are one, and integrating $m_{st}$ over $x$ or $y$ gives $m_s$ or $m_t$. They are positive. The Hilbert inner product, linear in its second slot, and the two directions of prediction are
$$
 \langle f,g\rangle_{s,h,z}=\int\overline f g\,m_s\,dy,\quad
 (T_{st} f)(x)=\frac{\int f(y)m_{st}(y,x)\,dy}{m_t(x)},\quad
 (T_{st}^*g)(y)=\frac{\int g(x)m_{st}(y,x)\,dx}{m_s(y)} .
$$
The adjoint formula follows by canceling the **output** marginal in the pairing, applying Fubini and restoring the input marginal. Jensen proves contraction. This works for either order, with the full actual prefix. The product of the consecutive predictions gives the indicated distant prediction by the Markov property. The $W$ and polynomial projections stay in those very spaces. In particular $W$ is self-adjoint since its pairing is the integral over $G_s$ minus the pairing of the two restricted means times $\mu(G_s)$. It is idempotent. Its range consists of mean-zero functions supported there, with the original $m_s\,dy$ inner product. There is no change to an independently normalized good-shell measure.

For the actual angular projections start with generators $v_j$ of the stated space in this fiber. Remove their $m_s$ means for centered inputs. Given already accepted orthonormal $e_l$, use
$$
 u_j=v_j-\sum_l e_l\langle e_l,v_j\rangle_{s,h,z},\qquad
 e_{\rm new}=u_j/\sqrt{\langle u_j,u_j\rangle_{s,h,z}}
$$
when the squared norm is positive, skipping zero. The same rule applies to a countable dense list. For the singular subspaces use the self-adjoint operator $\bar A_j^*\bar A_j$ with the above adjoints and the self-adjoint inserted projections. Distinct eigenvalues are orthogonal in this metric. Orthonormalize within equal positive eigenvalues by the same rule. If the right vectors have eigenvalues $\sigma_l^2>0$, then
$$
 \left\langle\bar A_j e_l/\sigma_l,\bar A_j e_k/\sigma_k\right\rangle_{\rm end}
 =\frac{\sigma_k^2}{\sigma_l\sigma_k}\langle e_l,e_k\rangle_{\rm start}
 =1_{l=k}.
$$
Thus the left modes use the actual **end** density. The original $A_j$ is handled the same way. No orthogonality between the local degree spaces and the singular spaces is required. For trial dependence one can use the measurable spectral interval projection first and orthonormalize its images of a fixed dense family if an orthonormal basis of the interval is needed. The contraction bounds use interval projections, so require no choices of individual eigenvectors through crossings.

For any such output family and $v=V(1-\Pi_s)f_s$ the exact finite-sum identity is
$$
 \sum_{l\le k}|\langle e_l,v\rangle_{\rm end}|^2
   =\|v\|_{\rm end}^2-
       \left\|v-\sum_{l\le k}e_l\langle e_l,v\rangle_{\rm end}\right\|_{\rm end}^2 .
$$
This proves (18) first fiberwise. For three components use the orthogonal sum with trace norm. A scalar coefficient family can also be paired with the force coefficients by Cauchy and the force norm $12\beta$. Multiplying by $\phi(z)^2\widetilde H(z)^2/Z_\phi$ and integrating in $z$ preserves the bound, since at every $z$ the conditional marginal is still $m_s\,dy$. For countably many terms use monotone convergence on the nonnegative squares. This uses the common measurable projections just described. It does not require any frame to be orthogonal under Haar before reweighting. Haar is used for the explicit correction and convolution, with costs (13)–(19).

Differences from multiple junctions are added by triangle, even if their images in the final fiber are not orthogonal. Different pivots have different histories, denominators, dimensions and potentially different optimizing squares. At each actual history (23) holds for **every** square in that fiber. Taking its supremum precedes multiplication by the two nonnegative pivot weights and addition along the realized list. The finite bound on its length also holds at a stop. Hence there is no independence, change of record density, or Bessel inequality across pivots. No interchange of that supremum with conditional expectation over histories is made.

### Degree and loss for the retained vectors

Use (9)–(11) on $\bar A_j$, taking its own input singular projection and restricting to the ranges of $\Pi$ at the two ends. Choose the space of (2) on $\Lambda_s$ with a fixed degree bound $d\le d_{\rm hi}$ satisfying (8). Alternatively use (1) at a link of $\Lambda_s$ intersected with the input range. Both choices use the physical marginal norm. Indeed $\|\bar A_j P_j\|\le\|A_j P_j\|$ on either such space. All the intermediate factors of the two-variable expansion now preserve the relevant projected spaces, using identity on those spaces in the complements. The components off the projected input at the first band can simply be omitted, because the first $\bar A_j$ kills them. Denote the retained sum by $\bar D_{\rm rest}$. We have proved
$$
 \begin{aligned}
 |D-\bar D_{\rm rest}|&\le12\beta B_D b_{\rm err},\qquad
 b_{\rm err}=b_{\rm sh}+b_{\rm corr}+b_{\rm ang},\\
 |\bar D_{\rm rest}|&\le12\beta B_D
               \big((1-\alpha)^{L_0/2}+b_{\rm ang}\big).       \tag{20}
 \end{aligned}
$$
In particular the last line includes **all** scalar terms outside the useful interpolation range, with their signs. For the separate scalar of (12) its exact squared norm is
$$
 2\int\frac{(p_V m_V+p_V-q_V)^2}{p_V+q_V}\,dV
      \le B_C^2
$$
by conditional contraction. At an intermediate $s$ this is also bounded by $B_C^2(1-\alpha)^{s-a_0}$ by (5). The force prediction on $V$ has norm at most $12\beta(1-\alpha)^{(b_0-s)/2}$. Thus that scalar paired through $V$ alone costs at most $12\beta B_C(1-\alpha)^{L_0/2}$. No branch assumes it vanishes. The calculation for $b_L$ uses $q_V-p_V$ in the numerator. Conditional prediction on $V$ alone is not substituted for the full tangent prediction.

There are more restrictions on the signed terms of the first line of (20). At more than three quarters of the bands they use the large singular subspaces of $\bar A_j$. Any unit vector $f$ in such an input subspace satisfies
$$
 \mathscr D(f)\le 1-(e^{-\theta}-b_{\rm sh}-2\sqrt{b_{\rm sh}})^2=:\Delta_R
$$
by (7). The analogous reverse statement holds for an output vector. At either end
$$
 \|(1-P_j)f\|\ \ge\
       \frac{\sqrt g-\sqrt{\Delta_R}}{1+\sqrt g}               \tag{21}
$$
for **every** allowed local space there. Indeed the $L^2$ distance to functions on the opposite shell is a seminorm bounded by the norm. Apply the lower loss to $P_j f$ and use $\|P_j f\|\ge1-\|(1-P_j)f\|$. Also, with $m=L_j-1$, (8) of S gives
$$
 \|1_{(3/c_m,\infty)}(H_I)J f\|^2\le4\Delta_R/3,\qquad
 c_m=m(m+1)/(216\beta) ,
$$
in the true band marginal. Thus the remaining nearly transmitted modes are quantitatively constrained from both sides. At the same time $\bar D_{\rm rest}$ retains more than $b_*$ visits to the local complements in the expansion. These observations do not assert independent choices of angular tests for the two parts of $C$.

The bound $d_{\rm hi}$ is $O_\delta((\log R)^5)$ and (8) here only pays degrees of order at most $\log R/\log\log R$. In particular $D_s$ itself, with degree bound $16d_0m_0$, is not assigned the contraction from (8). The example $f(V)(1-D_s)$ shows explicitly how a scalar outside the selected variables can persist in the larger degree range. Equation (20) is an upper estimate on the remaining sum, with an insufficient rate.


## Original localized square and signed correction

Use $G=\mathrm{Cov}_p(F,X)$ so $C=G-L$. At a single history and trial every true and projected transfer, cutoff and coefficient sum is applied linearly with the same choices to $b_G=b_C+b_L$ and $b_L$. Write $G',L'$ for the two retained results and $C'=G'-L'=\bar C_{\rm rest}$. In particular at the stage of (17) put $G',L'$ temporarily equal to the corrected product and write $u_G,u_L$ for the uncorrected product minus that one. Then the change to the signed square on restoring the original terms is
$$
 2G'\cdot u_G+2L'\cdot u_L-2G'\cdot u_L-2L'\cdot u_G
       +|u_G|^2+|u_L|^2-2u_G\cdot u_L .                      \tag{22}
$$
The same formula applies to the full difference below. In (17) the norm of $u_G-u_L$ is bounded directly by $12\beta B_C b_{\rm corr}$ since the comparison uses the signed input. Neither the linear cross terms nor the quadratic mixed term require separate trials.

In CG418 (12)–(14) take the original degree $l$ of the trial tests, $\varepsilon=R^{-16}/[10^6(1+\beta)(1+A_X)]$ and Taylor cutoff $\lceil48e\beta+\log_2(4/\varepsilon)+2\rceil$. The degree used on tangential links never changes this $l$ or this cutoff. Keep the original polynomial denominator $\widetilde H=\tilde a^2\tilde b$ in the cavity convention. For any permitted test let
$$
 Z_\phi=\int\phi^2\widetilde H^2\,dz,\qquad
 \langle v,w\rangle_\phi=Z_\phi^{-1}
             \int\phi^2\widetilde H^2\,v\cdot w\,dz .
$$
A zero denominator gives a null form. There is no replacement of this weight by the predictive density, by the mixture, or by a corrected denominator. For $D=L,C$ and $D'=\bar D_{\rm rest}$ set $u_D=\widetilde J_D/\widetilde H-D'$ with $\widetilde J_C=\widetilde J_G-\widetilde J_L$. Equations (20) and CG418 (13) give
$$
 \|u_D\|_\phi\le E_D=12\beta B_D b_{\rm err}+R^{-16},\qquad
 \frac{\int\phi^2|\widetilde J_D|^2\,dz}{Z_\phi}
  =\|D'\|_\phi^2+2\langle D',u_D\rangle_\phi+\|u_D\|_\phi^2
  \le(\|D'\|_\phi+E_D)^2.                                    \tag{23}
$$
In the $C$ identity take $u_C=u_G-u_L$ with $u_G=\widetilde J_G/\widetilde H-G'$. Thus the last two terms are exactly the integral of (22) under the normalized square, and $\|C'\|_\phi^2$ includes $-2\langle G',L'\rangle_\phi$. In the original numerator this is CG418 (11), with $-2\int\phi^2\widetilde J_G\cdot\widetilde J_L\,dz$ including every outer pivot $r_i\ge6R/5$. All bounds above are uniform in $z$, even though the spaces themselves can depend on $z$.

At each pivot let $p_{D,i}=\sup_\phi\|\bar D_{{\rm rest},i}\|_\phi$. The two nonnegative prices $p_{D,i}+E_D$ work in the matrix comparisons (51). Write
$$
 \mathcal P^2=\sum_i[\omega_i p_{L,i}^2+\omega_i^2 p_{C,i}^2],
 \qquad \omega_i=(r_i-R)/R=(R+1-j(i))/R,
 \qquad B_*=\sqrt{4+(2+A_X/\sqrt2)^2}.
$$
Sum only the actual residual list. The optimal weighted Gram norm obeys
$$
 \begin{aligned}
 \mathcal T&\le \mathcal P+
 576\sqrt n\,\beta R^2 B_* b_{\rm err}+48\sqrt{2n}\,R^{-14},\\
 \mathcal P&\le576\sqrt n\,\beta R^2 B_*
                    [(1-\alpha)^{L_0/2}+b_{\rm ang}].          \tag{24}
 \end{aligned}
$$
This uses $N_p\le2304 n R^4$ and Minkowski with the two original weights. The first line is at most $\mathcal P+(48\sqrt2+1)\sqrt n R^{-14}$ eventually. Indeed $A_X\le1024 R^5\sum_i |c_{h_i}|^{-1}$, $b_{\rm sh}\le2nR e^{-c_0R^3}$, $b_{\rm corr}=32(q_*+1)R^{-40}$ and $b_{\rm ang}\le 2(R^{-40}+2e^{-R^{3/8}/16})/\theta$ eventually. The constants $48\sqrt2+1$, 576 and $c_0$ are independent of the ordered tuple. At the correction stage alone (17) costs at most $576\sqrt n\,\beta R^2 B_* b_{\rm corr}$ in the weighted square-root norm. The corresponding change of the squared price is bounded by twice that error times the corrected norm plus its square, by (22)–(23). There is also an unconditional squared-error bound. Put $E_*=576\sqrt n\,\beta R^2 B_* b_{\rm err}+48\sqrt{2n}\,R^{-14}$. The reverse triangle inequality at each square, followed by both suprema, gives $|\mathcal T-\mathcal P|\le E_*$. Consequently
$$
 |\mathcal T^2-\mathcal P^2|
 \le 1152\sqrt n\,\beta R^2 B_*[(1-\alpha)^{L_0/2}+b_{\rm ang}] E_*+E_*^2
 \le n R^{-6}
$$
eventually, using $\beta=O_\delta(\log R)$ and $B_*=O_{n,h}(R^5)$. This pays the cross terms even at the crude size of the corrected norm.

**Remaining physical input.** For a fixed target $C n$ in (51) one sufficient budget is
$$
         \mathcal P/\sqrt n\le\sqrt C-(48\sqrt2+1)R^{-14}
$$
eventually, with $C$ fixed before the tuple. The second line of (24) does not give it. In fact $L_0\alpha\to0$, so that line still permits a price of order $\sqrt n\,\beta R^2 B_*$. A genuine bound on scalar transmission or on the signed sum in the degrees and supports left by (20) is missing. The small deterministic prices above are not a bound on that term.

All the estimates here hold without charging a history event. The missing estimate is needed off one ordinary event per placement, simultaneously for the whole sign family, of probability at most $C_{n,h,\delta}e^{-\gamma R}$, with $\gamma$ chosen before the list. If only separate estimates are available, the union costs a factor $2^n$ in the prefactor. No trial, sign or kernel has been accepted conditional on passing a future cut. Retain S §9 for (22),(43)–(45),(52) of CG418. In particular after the uncut comparison the moving likelihood adds $\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$, and the ordinary child and incoming site means use their own deleted numerators divided by $aR_0(h,z)$ and $A R_0(h)$. With $k_c=\lfloor R/8\rfloor$, $v_c=6k_c^4$, $M_c\le n(4R+1)^4$, add the single ordinary lower failure $M_c e^{-4v_c}$ and the moving square-root compensator error $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$. The patch, degree and rotation estimates add no exceptional-history probability.

This is a paper argument about finite Wilson laws. It establishes neither the missing uniform price nor a counterexample. No additional Lean root or continuum conclusion is claimed.
