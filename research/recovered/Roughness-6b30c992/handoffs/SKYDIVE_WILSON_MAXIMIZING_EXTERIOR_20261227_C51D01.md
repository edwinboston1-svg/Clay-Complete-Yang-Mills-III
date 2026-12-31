# III/master · The maximizing exterior for the two Wilson electric–magnetic rows

27 December 2026 EST. Additive paper snapshot at `c51d0165f83ad6570919cfe384a5a9f4270cdc13`. I identify the requested A70015 §8 by its contents, [A70D15 lines 339–357](SKYDIVE_WILSON_INTEGRATED_RING_OVERLAP_20261227_A70D15.md). S denotes source inspection, P a finite-volume paper argument, C a sufficient conditional step and O an open input. Results depending on earlier paper estimates identify those estimates. No proof registration, builds, code from bundles, agents, external messages or edits of previous files.

## 1. Decision for integration

* **P, §§2–4.** At the correct maximizing exterior the inner uncapped average at a fixed ordinary core is exactly the *reciprocal* normalized tilted core density ratio. The strong test of A70D15 (18) implies an ordinary predictive density envelope for **all** outer fields. Even the weaker, per-field probability test has a necessary slack. On the genuine ordinary and maximizing tilted draws, the directed capped loss is at least half an ordinary spatial covariance on average. Applying the paper floor of A70D15 §6 rules out exponentially small total slack even after the allowed deletions. A fixed slack remains possible.
* **P, §§5–7.** The actual signed mixed derivative is a connected annular covariance. Taking magnitudes before averaging costs at least a constant times $R^3$ even after both sums have been grouped. For an explicit gauge-equivalent exterior the integrated contrast is exactly zero despite this cost. On the actual ordinary draw at the two fixed maximizing signs the microscopic exchange has exponentially bad relative error. With exact independent intermediate samples a linear interpolation needs and suffices with order $\beta R^3$ steps for bounded relative second moment on ordinary typical endpoints. These statements concern the specified estimators. They give no sampling algorithm with a mixing guarantee.
* **P/C, §8.** A second obstruction survives exact ring integration if the full tilt is priced by its $L^2$ norm. Projecting first onto the contact at radius $a$ avoids the bulk exponential. A contact affinity bound suffices with fixed loss. Repeating only the tilted draw in a common ordinary pair gives a rate test for the pair-dependent criterion. The polynomial cutoff has a uniform error bound for these signed comparisons and for the site.
* **C/O, §§3,5,8–9.** A lower quantile of a **signed** annular integral on the actual pair, with no supremum over possible exteriors, would suffice for the partition test. A second option uses only the signed difference of two normalized log-partition curvatures. Neither constant estimate is proved. Neither gives the signed site projection. There is no refutation here of A70D15 (18) with arbitrary cutoff-independent constants, of the weaker partition requirement, or of a continuum statement.

## 2. S/P · Experiment and every normalization used below

Use probability Haar on each positive link of a periodic $N^4$ torus. The ordinary law $P$ has density $\exp(\beta\sum_p 2\operatorname{Re}U_p)/\mathcal Z_0$, one increasing pair per base. Write $D_p=2-2\operatorname{Re}U_p=|1-U_p|^2$. Real part without a trace means the real coordinate of a unit quaternion. For F112 and F123 let $h=(1,k,l)$, respectively $(k,l)=(1,2),(2,3)$, and take
$$
 E_h(v)=8\,\operatorname{Im}U_{01}(v)\cdot
 [\operatorname{Im}(U_0(v)U_{kl}(v+\hat0)U_0(v)^{-1})-\operatorname{Im}U_{kl}(v)],
 \qquad \psi_h(v)=E_h(v)-P E_h(0).
$$
The two inverse-orientation differences give twice the imaginary part apiece and the negative real trace gives the factor 8. The transported term is positive. These are the late wired combinations with powers $a_m^5a_m^{-5}=1$. Keep the original deterministic subtraction in all kernels. $|E_h|\le16$, $\operatorname{osc}\psi_h\le32$.

Fix a schedule with the stated positive slope $c_1$ and vanishing higher-loop remainder. Use
$$
 a_m=\ell_{\rm conf}/(2^mM_1),\qquad N=2^{1+K(m)+m}M_1,\quad K(m)\ge m,\qquad
 R=\lfloor\delta/(16a_m)\rfloor,\qquad L_c=\lfloor R/2\rfloor+1,\quad d=L_c^4.
$$
Thus $\beta=c_1\log R+O_\delta(1+\log\log R)$. At fixed $\delta$ eventually $4\mid N$, $N>8R+8$, $R\ge10^5$ and $1\le\beta\le R$. Any stronger thresholds are stated where used. The cold schedule remains a premise.

Fix $c_{112},c_{123},r_*>0$ and all proposed prices and positive rates **before** taking a head and $0<\delta\le r_*$. Allow an exceptional coefficient $C_{h,\delta}$ and a level onset. Use every later level, every translation $z$ and both signs, intersecting events at that placement. For a tuple, after fixing prices take any fixed finite $n\ge1$, ordered list with repetitions, and $\delta$ as above. Then allow the coefficient and onset to depend on that data. At all later levels use every placement with $a_m d_\infty(z_i,z_j)\ge\delta/3$, all signs and all required radii on one event. No assertion of an onset uniform over unbounded $n$. No onset chosen using the exterior. The single-slot sources are
$$
 u=\epsilon\,32R/c_h,\qquad C=\sum_{v\in z+\{0,\ldots,L_c-1\}^4}\psi_h(v),\qquad
 S=uC,\qquad X=d u\psi_h(z),\qquad \epsilon=\pm1 .
$$
Both oscillations are bounded by $32d|u|$. Define $Z_s=P e^{sS}=\mathcal Z_s/\mathcal Z_0$ and $dP_s=e^{sS}dP/Z_s$ for $0\le s\le1$. In the anchor test $s=1$ with this level's $u$. There is no prior infinite-source limit.

Write $K_r$ for the normalized ball conditional expectation with all link **bases** of distance $>r$ held. The [604324 fixed-height test, lines 30–57](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md) asks at one slot, off ordinary mass $C_{h,\delta}e^{-\gamma R}$,
$$
 |K_R\psi_h(z)|\le J_s R^{-5},\qquad
 K_R e^{S}\ge e^{-J_t} M_u \quad\text{for both signs},\qquad
 M_u=\sup_W K_{2R+1,W}e^S .                                                  \tag{1}
$$
The discussion of the anchor is **uncut**. Put $a=\lfloor3R/5\rfloor$, $b=\lfloor4R/5\rfloor$. Retain $x$ on bases of radius $\le a$ and $y$ on bases of radius $>b$. Write $w$ for the remaining ring. All sources, including shifted links, are in $x$. No face touches both $x$ and $y$. Split the Wilson log weight into $U(x)+V(y)+T(x,w,y)$, with $T$ containing every face meeting $w$. Define
$$
 \Xi(x,y)=\int e^{T(x,w,y)}dw,\quad
 D_s(y)=\int e^{U(x)+sS(x)}\Xi(x,y)\,dx,\quad
 \mathcal Z_s=\int e^{V(y)}D_s(y)\,dy,\qquad z_s(y)=D_s(y)/D_0(y).
$$
Thus $z_s=K_b e^{sS}$, $P_s^B(dy)=e^{V(y)}D_s(y)dy/\mathcal Z_s$ and $dP_s^B/dP^B=z_s/Z_s$. The superscript $B$ denotes the exterior marginal. Set
$$
 \sigma_y(dx)=e^{U(x)}\Xi(x,y)dx/D_0(y),\qquad
 \tau_y(dx)=e^{S(x)}\sigma_y(dx)/z_1(y),\qquad
 \rho=\int\sigma_y\,P^B(dy).
$$
The unconditional tilted core law is $e^S\rho/Z_1$. The annular filling given both ends is $e^Tdw/\Xi$ for either tilt. With a common exterior history, multiply $e^Vdy$ by its likelihood and normalize each branch anew, disintegrating exact readings as needed. Neither this reweighting nor an exterior-only cut changes the displayed conditional kernels at a fixed supported $y$. The core **marginals** change. These are everywhere positive continuous kernels without the cut. All maximizers exist by compactness. For each head, sign, placement and level fix a deterministic $y_*$ maximizing $z_1(y)$ before any samples. Use subscripts $*$ for evaluation there and write $z_*=z_1(y_*)$. No identification of $z_*$ with $Z_1$ or $M_u$. In fact $Z_1\le M_u\le z_*$ by nesting, full support and continuity.

## 3. P/C · Exact directed test and a weaker one with the full price

For a given $y$ draw **independently** $x\sim\sigma_y$ and $x'\sim\tau_*$. Define
$$
 L=\log\frac{\Xi(x,y)\Xi(x',y_*)}{\Xi(x',y)\Xi(x,y_*)},\quad
 r_y=z_1(y)/z_*\le1,\quad
 f_y=\frac{d\sigma_y}{d\sigma_*},\qquad g_y=\frac{d\tau_y}{d\tau_*}.
$$
Then
$$
 f_y(x)=\frac{\Xi(x,y)D_0(y_*)}{\Xi(x,y_*)D_0(y)},\quad
 \tau_* f_y=r_y,\quad g_y=f_y/r_y,\quad
 e^{-L}=\frac{f_y(x')}{f_y(x)}=\frac{g_y(x')}{g_y(x)} .
$$
In particular
$$
 E_{\tau_*}e^{-L}=\frac1{g_y(x)},\qquad
 E_{\sigma_y\otimes\tau_*}e^{-L}=r_y,\qquad
 \frac{d(\sigma_*\otimes\tau_y)}{d(\sigma_y\otimes\tau_*)}
 =e^{-L}/r_y .                                                               \tag{2}
$$
The first expectation holds $x$ fixed. One moves the **exterior assignments**, keeping the tilt at the second core. Moving the cores while the labels remain unchanged inserts a factor involving $S(x)-S(x')$. A70D15 lines 285–302 separate those core laws at late levels by $\epsilon\sum E_h>8d$, with ordinary and tilted errors at most $e^{-\beta d/288}$ and $e^{-4|u|d}$. That is a different comparison. The correct normalizer also gives
$$
 E L=D(\sigma_y\Vert\sigma_*)+D(\tau_*\Vert\tau_y)-\log r_y .                \tag{3}
$$
For example bounding both divergences in (3) is insufficient to upper-bound $-\log r_y$ from this equality alone.

**Strong test.** With $\ell\ge0$, $0<p_0\le1$ and $\gamma>0$ fixed as in §2, require a measurable $G$ with $\rho(G^c)\le p=C_{h,\delta}e^{-\gamma R}$ such that for every $x\in G$,
$$
 \tau_*\{x':\sup_y L(x,x',y,y_*)\le\ell\}\ge p_0.                           \tag{4}
$$
The continuous supremum is measurable. Allowing a different successful set for each $y$ is weaker. Precisely, for the latter version set $q_y=\sup\{v:\tau_*(g_y\ge v)\ge p_0\}$. Then the test is $\sup_G g_y\le e^\ell q_y$ for each $y$, since the closed upper-tail threshold is attained. A weaker uncapped test is $\sup_{x\in G,y}g_y(x)\le e^\ell/p_0$ by (2). All three imply
$$
 r_y\ge p_0 e^{-\ell}\sigma_y(G),\qquad
 \sup_{x\in G,y} f_y(x)\le e^\ell/p_0.                                      \tag{5}
$$
The second assertion uses $r_y\le1$. For one possible sufficient condition for the per-$y$ version, bound $\sup_{x\in G,y}\log g_y(x)\le A$ and $\sup_y D(\tau_*\Vert\tau_y)\le B$. Then $E_{\tau_*}(-\log g_y)_+\le B+1/e$ since $(\log v)_+\le v/e$. Take $p_0=1/2$, $\ell=\max(0,A+2B+2/e)$. These are substantial demands on normalized laws, with no implication from the ordinary charge tail.

**Smaller input.** It suffices to have a good set $\mathcal D$ of pairs $(x,y)$ of ordinary mass $\ge1-p$, with $\tau_*(L\le\ell)\ge p_0$ separately for each good pair. Even $E_{\tau_*}e^{-L}\ge p_0e^{-\ell}$ there suffices. The first inequality of (5) then holds with $G$ replaced by the section $\mathcal D_y$. Alternatively it suffices that the average in (2) given $y$ qualifies on a set of good $y$ of mass $\ge1-p$. No all-exterior assertion follows from these relaxations.

Condition (5) on the smaller exterior sigma-field at $R$. Its right side averages the ordinary conditional good mass. By Markov, except with ordinary probability $\le2p$, this mass is at least $1/2$. Consequently
$$
 K_R e^S\ge z_*p_0 e^{-\ell}/2\ge M_u e^{-J_t},\qquad
 \boxed{J_t=\ell+\log(2/p_0)} .                                             \tag{6}
$$
For two separate sign events the cost is at most $4p$ using the larger prefactor. More generally a retained fraction $1-\theta$ costs $p/\theta$ per sign and gives $\ell+\log(1/((1-\theta)p_0))$. There is no logarithm of an unnormalized partition left over. The half-mass choice in (6) is used below.

## 4. P · An obstruction on the integrated ratio itself

Let $\mathbb P$ draw $(x,y)$ jointly from the ordinary marginal and $x'$ independently from $\tau_*$. Define $B_*=\mathbb E(1-e^{-L})_+$. Jensen at each fixed $x,y$, followed by maximization of $z_1$, gives
$$
 \begin{aligned}
 B_* &\ge E_{P^B}\int(1-r_y/f_y)_+\,d\sigma_y
      \ge E_{P^B}\operatorname{TV}(\sigma_y,\sigma_*)\\
     &\ge \tfrac12 E_{P^B}\operatorname{TV}(\sigma_y,\rho)
      \ge \tfrac12|\operatorname{Cov}_P(F(x),H(y))|                         \tag{7}
 \end{aligned}
$$
for any $0\le F,H\le1$. TV is the supremum over events. Use convexity to bound $\operatorname{TV}(\rho,\sigma_*)$ by the preceding average, then the triangle inequality. The last average is the joint-to-product TV. In contrast, the mean uncapped deficit $\mathbb E(1-e^{-L})=1-Z_1/z_*$ can lose all of this signal.

If the pair probability test of §3 holds then
$$
 B_*\le 1-(1-p)p_0e^{-\ell}.
$$
Indeed on success the cap $\min(1,e^{-L})$ is at least $e^{-\ell}$. For the uncapped test use the first integral of (7) instead, with the same upper bound on **that integral** from $1/g_y(x)\ge p_0e^{-\ell}$. Thus in either case
$$
 1-(1-p)p_0e^{-\ell}\ge\tfrac12|\operatorname{Cov}_P(F,H)|.                 \tag{8}
$$
For the strong core version one can also see this directly by integrating $\min(1,1/f_y)$ with (5). This argument is independent of the form or size of the core tilt once it is supported on $x$, positive and normalized.

**Actual Wilson scale using the previous paper lemma.** Apply A70D15 lines 195–273 with
$$
 Z(t)=\beta|\operatorname{Im}(U_3(v)U_{12}(v+\hat3)U_3(v)^{-1}-U_{12}(v))|^2,
 \quad v=z+t\hat0,\qquad F=Z(0)/(4\beta),\quad H=Z(b+1)/(4\beta).
$$
These tests read the stipulated sides of this very annulus. No assertion about a lattice-spaced copy of the source is needed. The imported result is the *ordinary* covariance bound on line 271, with $R\ge10^5$, $4\mid N$, $N>8R+8$, $10^{10000}\le\beta\le R$. It uses the short-window difference-cochain estimate there and log convexity of the ordinary spatial transfer trace. To check the extrapolation, at $t_0=\lfloor\beta^{1/50}\rfloor$ the bounds (11) there give $C_{t_0}\ge10^{-25} t_0^{-12}$ and $C_{2t_0}/C_{t_0}\ge10^{-50}$. The subsequent log slope is at least $-50\log(10)/t_0$, and $t_0\ge\beta^{1/50}/2$. This yields from (8)
$$
 1-(1-p)p_0e^{-\ell}\ \ge\
 d_R:=10^{-27}\beta^{-2-12/50}\exp[-300R/\beta^{1/50}].                    \tag{9}
$$
The factor in (8) and both $4\beta$ divisors have been paid. This use of the earlier short-window calculation is paper-dependent. Equations (7)–(8) stand independently of it. At fixed $\delta$, $d_R=e^{-o(R)}$. Thus $\ell-\log p_0\ge\log((1-p)/(1-d_R))$ once $p<d_R$. Also $\mathbb P\{L>d_R/2\}\ge d_R/2$ since $(1-e^{-L})_+\le \min(1,L_+)$. Deleting ordinary pairs of mass $p$ removes at most $p$ of that probability. An additional tilted-core deletion can only be charged at its **actual** $\tau_*$ mass.

This obstructs exponential accuracy in lattice distance even for the one-sided **integrated** success event, including estimates that would force it through exponentially decaying cross-influences. It allows a constant loss, even a polynomially small one. The spatial witness uses the inner auxiliary split at $b$, and (9) does not lower-bound the deficit of $K_R e^S/M_u$. The original test (1) might hold with much less information than (4).

## 5. P/C · Which annular derivative can buy the price

Separate
$$
 T=T_0(w)+A_x(w)+B_y(w)
$$
where the latter two terms contain the crossing faces at $a,b$ respectively. Let $J_a,J_b$ count them. Each is at most $5000R^3$ by counting the two neighboring levels of bases, at most $216R^3$ sites each and six choices per site. Use the signed increments $U_1=A_x-A_{x'}$, $V_1=B_y-B_{y_*}$. At fixed endpoints denote by $\langle\cdot\rangle_{s,t}$ the **normalized** free ring with log weight
$$
 T_0+A_{x'}+B_{y_*}+sU_1+tV_1,\qquad (s,t)\in[0,1]^2 .
$$
These two interpolation variables act only on boundary plaquette weights. Differentiation under the finite compact integral gives
$$
 L=\int_0^1\int_0^1\operatorname{Cov}_{s,t}(U_1,V_1)\,ds\,dt .               \tag{10}
$$
The corner signs are $+11,-10,-01,+00$. In particular no core exponential multiplies the covariance. Its effect resides in the two normalized draws. The bound of A70D15 (6) on this integral is $10^{13} R^3\beta^{2/3}$ in absolute value. It gives (4) with $p_0=1$ and a growing price. It cannot furnish (6) with fixed $J_t$.

Here are explicit smaller physical tests with signs preserved.

1. For $\mathbb P$ of §4, at fixed $(x,y)$ let $I(x,x',y)$ be the integral in (10). If, off ordinary pair mass $p$, $E_{\tau_*}[I_+]\le H_0$ for a fixed $H_0$, then $p_0=1/2$, $\ell=2H_0$ work in the pair test by Markov, including $H_0=0$ by nonnegativity. For the full (4) take $\sup_y$ **inside** the expectation and require the estimate on ordinary good $x$. To obtain only the uncapped test it suffices that $E_{\tau_*} I\le H_0$ there by Jensen, giving $\ell=H_0,p_0=1$. This last mean contains the nonnegative divergence $D(\tau_*\Vert\tau_y)$ in addition to $\log g_y(x)$.
2. For a pointwise comparison write the increments as $\beta$ times sums of differences of real traces. If the integrated covariances of each pair of those **unscaled differences** in absolute value are $\le C/(\beta^2 R^6)$, the sum costs at most $25\,000\,000 C$. It suffices to meet this on the desired successful draws. Equivalently use an operator norm bound $C/(\beta^2 R^3)$ on the integrated $J_a$ by $J_b$ matrix of unscaled covariances, at price at most $5000 C$ by testing the two all-ones vectors. For a distance bound $C/(\beta^2(1+d_{\rm sep})^6)$ one can multiply the first price by $6^6$, since even the nearest bases are separated by at least $R/6$ here. These are sufficient scales. One may directly test the positive part of the signed scalar in (10). A uniform $Ce^{-\gamma R}$ entry estimate on all but exponentially small triple mass would contradict (7)–(9), since the polynomial number of terms and $\beta^2$ cannot pay $d_R$. This conclusion requires no independence between the entries.
3. **Without the independent-core quantile.** Join $y_*$ to $y$ by a smooth path of actual exterior link values, using a constant-speed great circle of length $\le\pi$ in each coordinate. Pick either semicircle at antipodes. Put $B_t=B_{y(t)}$ and let $\langle\cdot\rangle_{i,t}$ now average $x,w$ at this exterior with source $iS$, $i=0,1$, each with its own normalizer. For $F(t)=\log z_1(y(t))$, $F'(0)=0$ by smooth maximality on a product of spheres, so
$$
 -\log r_y=\int_0^1(1-t)\big[
    \langle\ddot B_t\rangle_{0,t}-\langle\ddot B_t\rangle_{1,t}
    +\operatorname{Var}_{0,t}\dot B_t-\operatorname{Var}_{1,t}\dot B_t
 \big]dt .                                                                   \tag{11}
$$
Exterior-only action and its derivatives cancel. A fixed upper price $J$ on (11) off ordinary exterior mass $p$ directly gives (6) with $J+\log2$ in place of $J_t$. No optimization over intermediate maximizers. More locally, for a negative-face exterior pin $v$ entering only through $2\beta\langle q,v\rangle$ inside, write $v(t)=v\exp(t I)$ at the maximum for a unit imaginary $I$, $r=\langle q,v\rangle$, $d_I=\langle q,vI\rangle$. Then $(E_1-E_0)d_I=0$ and
$$
 (2\beta)^2(\operatorname{Var}_1 d_I-\operatorname{Var}_0 d_I)
 \le 2\beta(E_1-E_0)r.
$$
Mixed tangent directions obey the full negative semidefinite Hessian condition there. These are statements at the maximum only. For example, $|\ddot B_t|\le18\pi^2\beta J_b$, $|\dot B_t|\le6\pi\beta J_b$ since at most three exterior factors enter a crossing face. The magnitude estimate from these ranges grows as $\beta^2 J_b^2$. For an affine interpolation of **actions** the path may leave the manifold of exterior values, so one must keep the initial first derivative.

### Absolute grouped integrands fail on the real ring

Here is an obstruction to paying for (10) by absolute products even if the two boundary increments have each been summed first. For $R\ge10^5$, $\beta\ge1$ and the above volume, put $m_1=\lfloor R/10\rfloor^3$. Under $\mathbb P$ except on mass at most $2e^{-m_1/8}$, simultaneously for all $s,t\in[0,1]$ and arbitrary scalar offsets $c,c'$,
$$
 \langle|U_1-c|\,|V_1-c'|\rangle_{s,t}\ge10^{-11}m_1.                      \tag{12}
$$
In particular take the actual means as offsets. This is an annular estimate with the original growing tilt in the draw of $x'$. It does not move an absolute value through a covariance.

**Geometry.** Use coordinates relative to $z$. On the positive 3-face take 03 squares based at $v_3=a$, with the other coordinates on a grid of spacing three in $[-\lfloor R/4\rfloor,\lfloor R/4\rfloor]$. Keep $m_1$ squares. The direction-0 link based at $v+\hat3$ is the ring pivot. The other three links in $x$ give a unit pin $P_e(x)$ joining its two vertices, by cycling or inverting the square. On the negative 3-face take 03 squares based at $v_3=-b-1$ on the same transverse grid. The direction-0 link at $v+\hat3$ is in the ring and the pin $P_e(y)$ is in $y$. In either case the trace is $2\langle q_e,P_e\rangle$. On the negative face the pin is
$$
 U_3(v)^{-1} U_0(v) U_3(v+\hat0).
$$
On the positive face the three-link word has the same expression with the three links in $x$. The two sets of vertices are disjoint, no plaquette contains two pivots and each pivot enters only one crossing term. In the interior of a flat face its other five plaquettes stay on the free side. Thus the coefficient vectors in $U_1,V_1$ have lengths $2\beta$ times the distances of corresponding pins.

For fixed $x$, under $\tau_*$ the $P_e(x')$ at the positive face are independent Haar. Insert independent vertex gauges at the initial pivot vertices at radius $a+1$, changing also the ring before marginalizing. These do not touch $y_*$ and preserve the tilt. Similarly under $P^B$ the negative-face $P_e(y)$ are independent Haar, by full gauge changes at the radius $b$ pivot vertices. Neither assertion presumes independent physical links at a frozen gauge. For a fixed unit pin the probability of distance at least one is at least $1/2$ by the opposite hemisphere. Hence in each group at least $m_1/4$ coefficients have length $\ge2\beta$, with the asserted combined error by Hoeffding. In fact the inner failure price is uniform in $x$ and the outer event concerns $y$ alone. For a deterministic example, rotate $y_*$ by the central element $-1$ at the chosen outer vertices, transforming the ring in the integral. This flips all chosen pins, preserves $\Xi(x,y_*)$ for every $x$, and gives $L=0$ and $r_y=1$. The inner success probability remains as stated. Thus even a zero integrated cost may have the large absolute integrand.

**Fixed-history check for the example.** The physical outside-in record holds links beyond $2R$ and then reads bases $2R,\ldots,R+1$, using only those values, independent fresh noise and possibly their adapted stops. The common masks in §9 read no link based below $R+1$. A maximizing assignment can be completed at every such supported history by keeping its layer $b+1$ and filling the far coordinates by any compatible exterior. Only layer $b+1$ enters $z_1,\Xi$ and $\tau_*$ on the outer side. Fix that maximizing layer independently of the draws. At the chosen negative-face vertices the *only* incident held link of $y$ is the incoming normal based at $-b-1$ in coordinate 3. Its sign changes, while the other incident links transform in the $w$ integral. All modified bases lie below $R+1$. The same history, far values, masks, core assignments, ordinary subtraction and both signed multipliers are preserved. Outer-only traces stay unchanged under the full vertex rotation. No Jacobian is incurred. If a different experiment holds the incoming normals or measures their coordinates, these two assignments need not share its record. If all of $y$ is held they are distinct assignments, not simultaneous realizations of one exact record. The deterministic assignments are a test of an all-exterior assertion, with no claim of positive mass for a single assignment. The probabilistic estimates above use the independent gauge distribution, without choosing an anchor as a function of the sampled gauge.

**Conditional width.** Freeze all ring links except the chosen pivots. Their law is a product, with individual factors proportional to $e^{h\cdot q}$ against Haar and $z_0=|h|\le12\beta$. Each of the six faces contributes at most $2\beta$ to this norm, also for convex mixtures at the boundaries. For any unit direction the scalar projection has density at most $100(1+z_0)$. Here are constants. A chord cap of radius $r\le1$ has Haar mass at least $b_0r^3$, $b_0=8/(3\pi^3)$, by the polar formula and $\sin u\ge2u/\pi$ through $\pi/2$. Thus the normalizer is at least $b_0e^{z_0-1/2}(1+z_0)^{-3/2}$. For projection coordinate $t_0$ set $u_0=\sqrt{1-t_0^2}$, $v_0$ the transverse length of $h/z_0$. The unnormalized density divided by $e^{z_0}$ is bounded by
$$
 (2/\pi)u_0 e^{-z_0(u_0-v_0)^2/2}
     \min(1,(2z_0u_0v_0)^{-1}).
$$
Indeed the conditional direction on the transverse two-sphere gives $(1-e^{-2z_0u_0v_0})/(2z_0u_0v_0)$. Use the continuous limit at zero. For $z_0\ge1$ the factor after $2/\pi$ is at most $2/\sqrt{z_0}$ by the cases $u_0\le1/\sqrt{z_0}$, $v_0\ge u_0/2$ with larger $u_0$, or $v_0<u_0/2$ using $u_0e^{-z_0u_0^2/8}$. For $z_0\le1$ use 1. This proves the density bound. Each selected scalar contribution of slope $\ge2\beta$ thus has density below $1000$.

For a sum of $k$ independent such contributions, difference with a fresh copy gives independent symmetric differences $D_i'$. Each has probability at least $1/2$ of magnitude $\ge1/4000$ by the density bound. Conditional independent signs and the Rademacher fourth moment bound $3(\sum (D_i')^2)^2$ give mean absolute sum at least $E\sqrt{\sum (D_i')^2}/\sqrt3\ge\sqrt k/(8000\sqrt3)$. The original mean absolute deviation about **any** offset is at least half this by the triangle inequality. Hold the smaller coefficients fixed too. Multiply the two conditional estimates since each increment reads only its own pivots after this conditioning. With $k\ge m_1/4$ on each side this gives (12). In particular the probability exceptions cannot be used as the fixed positive $p_0$ supply in (4). Taking the signed conditional covariance **first** escapes this obstruction.

## 6. P · Sharp exchange, conditional normalization and the direct sampling cost

Fix $(x,y,x',y_*)$ first. Under $P_g$ use the two independent normalized ring laws at $(x,y),(x',y_*)$. Exchange links based outside $d_0=\lfloor7R/10\rfloor$, including the two exterior values. Pull back the two crossed conditional ring laws to obtain $Q_g$. This is a bijection of the free Haar products, even at a single prescribed exterior of marginal probability zero. Write $\ell_{\rm sh}=\beta(Q_{\rm after}-Q_{\rm before})$ using the sum of crossing charges on the two replicas. The source and outer-only terms remain paired. Then
$$
 E_{P_g}e^{-\ell_{\rm sh}}=e^{-L},\qquad
 \frac{dQ_g}{dP_g}=e^{L-\ell_{\rm sh}},\qquad
 \frac{E_{P_g}\min(1,e^{-\ell_{\rm sh}})}{\min(1,e^{-L})}
 =\begin{cases}
 E_{P_g}\min(1,e^{-\ell_{\rm sh}}),&L\le0,\\
 E_{Q_g}\min(1,e^{\ell_{\rm sh}}),&L\ge0 .
 \end{cases}                                                               \tag{13}
$$
This compares two endpoint assignments. Swapping a random exterior with a fixed maximizer need not preserve a random endpoint prior. Formula (13) avoids assuming equivalence of a point mass and a continuous law. In a comparison of two *random* exterior replicas at a shared past, the retained sigma-field is generated by both **labeled** endpoints. The sharp exchange projects to the exterior transposition there. With the equal mixture of direct and exchanged laws the signed density contrast projects by conditional expectation, so any retained antisymmetric test has zero hidden covariance remainder. Conditioning only on the unordered orbit would lose the sign.

**Recheck of constants in A70D15 §§4–5.** Use its paper subring bound (6), $K=10^{13}$, and in this paragraph $\beta^{1/6}\ge10^6K$. The bound applies to both intervening widths $d_0-1-a$ and $b-(d_0+1)$ since each exceeds $R/16$. In that comparison the log costs for changing two endpoints before normalization are at most $40000\beta R^3$. Using twice this and the charge moment gives $(48/\beta)(6\cdot486R^4+80000\beta R^3)\le5\cdot10^6R^4/\beta$. With grid size $h_0=\lceil\beta^{1/3}\rceil$ the two contributions there are bounded by $80000\beta R^3/h_0$ and $(40/R)96(3h_0)^2\,10^7 R^4$. Their sum fits $K R^3\beta^{2/3}$. The comparison uses the tree-gauged change of variables in that paper, not a cheap bare exchange.

Keeping the band at $d_0,d_0+1$ spends $2K R^3\beta^{2/3}$ per replica in log density relative to the ordinary marginal by the two subring oscillations. With $m_0=\lfloor d_0/3\rfloor^3\ge R^3/100$, the old-charge upper tail at $m_0\beta^{-1/6}$ is at most
$$
 \exp(4K R^3\beta^{2/3}+60000R^3-m_0\beta^{5/6}/48)
 \le e^{-m_0\beta^{5/6}/96}.
$$
This uses `joint_moment` on the original periodic law. For the new charge at most $2m_0\beta^{-1/6}$, at least half the selected disjoint negative-face recombined words have chord distance $\le2\beta^{-1/12}$ from 1. Each uses one inner link in a free vertex gauge and three links from the other replica. Independent Haar gauges at those $m_0$ vertices give the bound $2^{m_0}(8\beta^{-1/4})^{m_0/2}\le e^{-m_0\log\beta/16}$. The same argument starting at crossed ends reverses the sign. Consequently (13) is at most $\delta_*=3e^{-m_0\log\beta/16}$, including the acceptance on the region with cost at least $m_0\beta^{5/6}$. This is a **relative** comparison even if $e^{-L}$ is tiny. It says nothing about a fixed lower quantile for $e^{-L}$.

For $D=\{\ell_{\rm sh}\le0\}$ we have $P_g(D)\le\delta_*$ and $Q_g(D)\ge1-\delta_*$. Put $Z=e^{L-\ell_{\rm sh}}$. Projecting $Z$ on the indicator of $D$ shows
$$
 \operatorname{Var}_{P_g} Z\ \ge\
 \frac{(Q_g(D)-P_g(D))^2}{P_g(D)(1-P_g(D))}
 \ \ge\ \frac{(1-2\delta_*)^2}{\delta_*(1-\delta_*)}.                        \tag{14}
$$
This strengthens the earlier affinity bound $(4\delta_*)^{-1}-1$. Divide (14) by the number of independent draws for relative mean-square error of the bare average. As a check independent of second moments, the probability that an average of $M$ copies of $Z$ is at least $1/2$ is at most $M\delta_*+2\delta_*$, by the union bound for visiting $D$ and Markov on the contributions from $D^c$. This holds even when the desired integrated ratio equals one.

## 7. P · A polynomial alternative and a matching obstruction for that interpolation

This computation concerns the **uncut** exterior assignment comparison under (2), including either sign and the true maximizing $y_*$. The same conditional formulas apply to permitted fixed assignments with an exterior-only cut. We price exact independent samples from normalized rings at intermediate boundary actions. No complexity claim is made for obtaining such samples or finding the maximizer.

### Direct upper bound and its relation to the success event

Leave the free coordinates in their own replicas. Replace the first outer action $B_y$ by $(1-t)B_y+tB_{y_*}$, the second $B_{y_*}$ by $(1-t)B_{y_*}+tB_y$. Let $F(t)$ be the log of the unnormalized **pair** ring integral with $A_x,A_{x'}$ unchanged. Set $D(w,w')=B_{y_*}(w)-B_y(w)+B_y(w')-B_{y_*}(w')$. For every real $t$ these finite integrals exist, $F' = E_tD$, $F''=\operatorname{Var}_t D$, $|D|\le 8\beta J_b$ and $F(1)-F(0)=-L$.

For any fixed partition $0=t_0<\cdots<t_M=1$, $h_i=t_{i+1}-t_i$, take an independent pair at each left node. The product $Y=\prod_i e^{h_iD_i}$ has mean $e^{-L}$ and
$$
 \log(1+\operatorname{RelVar}Y)=
 \sum_{i=0}^{M-1}\big[F(t_i+2h_i)-2F(t_i+h_i)+F(t_i)\big].                   \tag{15}
$$
Relative variance means variance divided by squared mean. No intermediate normalizers are used in evaluating each factor. The formula follows by taking its first and second moments in that node's law. With equal spacing $h=1/M$ this telescopes to
$$
 F(1+h)-F(1)-F(h)+F(0)\ \le\ 16\beta J_b/M .                                \tag{16}
$$
Thus $M\ge16\beta J_b/\log(1+v)$ suffices for relative variance $\le v$, for every endpoint, without a bound on $L$. Unlike the bare estimator, this does not require visiting one microscopic swap event.

For the pair test of §3, any lower bound $\Pr_{x',{\rm samples}}\{Y\ge e^{-\ell}\mid x,y\}\ge p_0$ on good ordinary pairs suffices directly for (6) by positivity and (2). Conversely the probability version of that test with constants $(\ell,p_0)$ gives sampled success at threshold $e^{-\ell}/2$ of at least $p_0/[4(1+v)]$ by Cauchy on the upper half of the conditional mean. This comparison applies separately at each $y$. It does not produce a simultaneous success set over a continuum of exteriors. In particular (16) controls relative accuracy **at the unknown mean**, with no lower bound on the mean.

### A lower bound for arbitrary meshes along this path

For $\beta\ge10$ and $m_1$ as in §5, except on ordinary exterior probability at most $e^{-m_1/32}$, **for every** $x,x'$ and every mesh fixed given the endpoints,
$$
 F''(t)\ge10^{-12}\beta m_1\quad (|t-1/2|\le1/512),\qquad
 \log(1+\operatorname{RelVar}Y)\ge
 \frac{10^{-12}\beta m_1}{2\cdot256^2 M}.                                    \tag{17}
$$
The exterior exception is for a deterministic $y_*$. A union over the four head/sign choices costs at most four times this probability. The result holds even under the normalized tilted exterior marginal in place of the ordinary one, because the event used below is priced by boundary gauge rotations in each full law. It is unnecessary to transfer ordinary rarity by an unproved tilt bound.

**Boundary geometry and probability.** Work at the same negative face as in §5. On the plane of vertices at coordinate 3 equal to $-b$, choose $m_1$ pairs $(v,v+\hat0)$, with the transverse coordinates of $v$ on a grid of step four in $[-\lfloor R/4\rfloor,\lfloor R/4\rfloor]$. There is room since the interval length is at least $R/2-2$. At either vertex only the incoming direction-3 link is held outside. A gauge change at these two vertices applied just to the free links can change the coupling to the exterior only in the six tangential bonds incident to each vertex. The union has eleven bonds, counting their common edge once. Each reads one ring tangent $q_e$ and a three-link pin $v_e=P_e(y)$ as in §5, with the corresponding direction replacing 0. All other terms are invariant. In particular the inward normal links transform as well, preserving the inner plaquettes. The eleven bonds form a tree with two central vertices and ten leaves. Distinct trees have disjoint vertex sets. Tangential bases on different trees have sup separation at least two.

Let $v_e^*=P_e(y_*)$. On all the trees jointly, $v_e$ are independent Haar under the physical exterior marginal. Indeed a full gauge transformation at the tree vertices acts by independent left/right vertex translations of the pin paths, which telescope at intermediate vertices. On a forest the resulting edge values are product Haar by leaf removal. The field law is invariant, also with either deep tilt, and with the stated gauge-invariant charge restriction. The argument concerns this marginal before fixing any gauge-sensitive history. A supported posterior after arbitrary readings of these same gauge variables need not have this law. The outside-in layers at radius $\ge R+1$ are farther away and do not read these vertices' incident links.

Call a tree successful when $|v_e^*-v_e|\ge1/4$ on all eleven bonds and $|v_e^*+v_e|\ge1$ on the central one. The latter event has probability at least $1/2$. Each excluded small cap has mass at most $1/64$ by the $S^3$ radial formula. The success probability is at least $1/2-11/64>1/4$, independently across trees. Hence at least $m_1/8$ succeed except on mass $e^{-m_1/32}$. No restriction on the maximizer's plaquette charges was used.

**A signed projection transverse to the change.** It suffices to treat the first ring. Put $b_e(t)=(1-t)v_e+t v_e^*$, $d_e=(v_e^*-v_e)/|v_e^*-v_e|$ on a successful tree. Then $|d_e\cdot b_e(t)|\le2|t-1/2|$, while $|b_{\rm central}(t)|\ge1/2$ on $[0,1]$. For the eleven incident tangents put $H=\sum q_e\cdot b_e(t)$. Along the orbit of the two central vertex rotations the normalized weight is proportional to $\exp(2\beta H)$ under two independent Haar rotations. This follows by averaging the free Haar integral over the rotations and normalizing on the orbit. Equivalently the orbit update with this density preserves the given ring law.

Use as trial distribution those same Haar rotations conditioned on the central tangent lying within chord one of the direction of $b_{\rm central}(t)$. This tangent is Haar before conditioning. The entropy cost is at most $\log(1/b_0)<\log12$. Each rotation separately remains Haar since the other is free, so all ten leaf terms have mean zero under the trial. The central term has mean at least $1/4$. Jensen with the trial and convexity of the log integral from zero to $2\beta$ give
$$
 E_t H\ge1/4-\log(12)/(2\beta)\ge1/8 .
$$
The bound is orbitwise and then holds under the true ring measure. Thus, on the indicated interval,
$$
 \sum_e E_t\sqrt{1-(q_e\cdot d_e)^2}
 \ \ge\ E_tH-22/512\ \ge\ 1/16 .
$$
Pick one edge per successful tree with $E_t\sqrt{1-(q_e\cdot d_e)^2}\ge1/176$. This choice may depend on $t$ and both endpoints. It is made by expectation, before observing the ring draw.

**Width from one-link integration.** Given all other links the selected edges are independent because no face contains two. For density $\propto e^{h\cdot q}$ on $S^3$, $|h|\le12\beta$, let $l=q\cdot d$ and $J=-3l+h\cdot(d-lq)$. This is the weighted divergence of $\nabla l=d-lq$. Integration by parts gives $EJ=0$, $E[lJ]=-E(1-l^2)$ and
$$
 EJ^2=-E\,\nabla l\cdot\nabla J
 = E[(3+h\cdot q)(1-l^2)+l\,h\cdot(d-lq)]
 \le 6+12\beta.
$$
For the last term use $E[l\,h\cdot(d-lq)]=3E l^2-E(1-l^2)$. Hence $\operatorname{Var} l\ge(E(1-l^2))^2/(6+12\beta)$. Apply this conditionally and use Jensen twice after averaging. Each chosen tangent contributes to the first replica's $D$ with slope $2\beta |v_e^*-v_e|\ge\beta/2$ and appears in no other changed term. Its averaged conditional variance contribution is at least
$$
 \frac{\beta}{72\cdot176^4}.
$$
Summing over $m_1/8$ trees gives the first bound in (17). The independent second ring can only add variance. The variance floor refers to a **single interpolation score**, without subtracting any second derivative of a normalizer in another ensemble.

Each summand of (15) integrates $F''$ with a triangular weight equal to $t-t_i$ on the first half $[t_i,t_{i+1}]$, nonnegative on the rest. If this first half intersects the interval in (17) in length $l_i$, it contributes at least $10^{-12}\beta m_1 l_i^2/2$. Now $\sum l_i=1/256$ and Cauchy proves the second bound in (17). This also works for a mesh chosen as a function of the retained endpoints, with independent fresh draws for that mesh.

**Interpretation.** Equations (16)–(17) give matching order $\beta R^3$ for bounded relative variance of this independent product on typical exteriors. Repeated samples, coupled normalizers, gauge changes of variables and different paths require their own analysis. In particular $F''$ here is a sum of nonnegative variances. The quantity in (10) is a signed mixed derivative, and (11) takes a difference between ensembles. Substituting the former cost for either signed cancellation is unjustified.

### What the variance floor obstructs in the actual partition proof

One can try to exchange the two exterior assignments with the ring coordinates held fixed, and apply Jensen or truncate **before** the annular integration. This is a different microscopic rule from §6, with the same exact mean $e^{-L}$. It fails at the scale of the desired price even on typical exterior data. On the event of (17) put $\kappa=10^{-15}$. For $0\le\lambda\le1$,
$$
 \begin{aligned}
 \log E_0 e^{\lambda D}
 &=F(\lambda)-F(0)\le-\lambda L-\kappa\lambda(1-\lambda)\beta m_1,\\
 E_0 D&\le -L-\kappa\beta m_1 .
 \end{aligned}                                                              \tag{18}
$$
Indeed the chord deficit is the integral of $\min(t,\lambda)(1-\max(t,\lambda))F''(t)$. On the interval in (17) its weight is at least $(1/2-1/512)\lambda(1-\lambda)$, and the interval length is $1/256$. Take the right derivative at zero for the second line. In this paragraph $E_0$ is the initial **pair ring** expectation at the prescribed ends. Exactly $-L-E_0D$ is the relative entropy of that pair of ring fillings against the pair at the reversed exterior assignment, on unchanged ring coordinates. This lower bound on the entropy is uniform over both cores.

Consequently $E_0\min(1,e^D)\le e^{-L/2-\kappa\beta m_1/4}$. Even without the subring bound, after averaging the two actual core draws at fixed $y$, Cauchy and (2) give
$$
 E_{\sigma_y\otimes\tau_*} E_0\min(1,e^D)
 \ \le\ \sqrt{r_y}\,e^{-\kappa\beta m_1/4}
 \ \le\ e^{-\kappa\beta m_1/4},\qquad
 E_{\sigma_y\otimes\tau_*} E_0 D \le -\kappa\beta m_1 .                       \tag{19}
$$
For the mean use (3). Similarly the bare sharp cap in (13) averages to at most $\delta_*$. Thus no successful ordinary mass $1-O(e^{-\gamma R})$ and tilted success probability $p_0>0$ can pay a fixed $\ell$ for either of these **prematurely capped** rules. The upper bound on a microscopic success probability is its capped expectation times $e^\ell$. On the other hand at the *integrated* level $E_{\sigma_y\otimes\tau_*} e^{-L}=r_y$. Interchanging those operations would erase exactly the needed distinction.

There is also a pointwise comparison. Since $m_1\ge R^3/1331$, under the subring estimate of §5 and $\beta^{1/3}\ge4\cdot1331 K/\kappa$, $|L|\le\kappa\beta m_1/4$. Thus the right side of the microscopic cap bound is at most $e^{-\kappa\beta m_1/8}$ on every core pair at these exteriors. The onset here is deliberately very large. The averaged obstruction (19) only needs $\beta\ge10$ and the geometry of §2.

Finally (17) is more than a second-moment warning for the product estimator. By independence,
$$
 E\sqrt{Y/e^{-L}}
 =\exp\!\left(-\sum_i[(F(t_i)+F(t_{i+1}))/2-F(t_i+h_i/2)]\right)
 \le\exp[-10^{-12}\beta m_1/(8\cdot256^2 M)] .
$$
Each midpoint deficit uses the triangular weight $\min(t-t_i,t_{i+1}-t)/2$ on that interval. On a subset of length $l_i$ its integral is at least $l_i^2/8$ by filling the two ends first. Use the lengths in the proof of (17). Markov bounds $\Pr\{Y\ge e^{-L}/2\}$ by $\sqrt2$ times this last exponential. Upon averaging $x,x'$ at fixed qualifying $y$, $E\min(1,Y)$ is at most the same exponential without $\sqrt2$ by (2). Thus $M=o(\beta R^3)$ cannot supply a fixed-probability success test on these ordinary pairs for this method. One cannot argue that only a very rare large upper tail has spoiled an otherwise accurate estimator.

## 8. P/C · A positive route at a contact layer after the two signed integrations

The following tests concern **analytic normalized integrals** only. They do not use an estimator, a spectral gap, a continuum hypothesis or an assumption about the tail of the posterior energy of $S$. They remove some large terms exactly. The remaining low-mode tests below are open.

### A post-integration obstruction for the full tilt, and the repair

The pairing in (2) suggests applying Cauchy after the ring has already been integrated. Write $T_{\rm full}=e^S/z_*$ on the maximizing ordinary law. Exactly
$$
 r_y-1=\langle T_{\rm full}-1,f_y-1\rangle_{\sigma_*}.
$$
The product of these two full $L^2$ norms is too large **even at the correct fixed maximizer**. For the event $D_h=\{\epsilon\sum E_h>8d\}$, A70D15 (13)–(14) give uniformly at this boundary
$$
 \sigma_*(D_h)\le e^{-\beta d/288},\qquad \tau_*(D_h)\ge1-e^{-4|u|d}.
$$
In detail the first pre-asymptotic exponent is $108d+10^6\beta L_c^3-\beta d/144$, using the enlarged cube, tested charges and the ordinary comparison. The second is $-(8-144/R)|u|d+12d(24\beta+3\log R+\log(1/b_0))$, using link caps about the abelian maximizing pattern there. They imply these inequalities eventually since $\beta\to\infty$ and $\beta=o(R)$. No cap is imposed in either physical law. Indicator testing and $\|f_y-1\|_2\ge2\operatorname{TV}(\sigma_y,\sigma_*)$ give, for **any** common ordinary exterior event $D$ missing mass at most $p$,
$$
 \int_D\|T_{\rm full}-1\|_2\|f_y-1\|_2\,P^B(dy)
 \ \ge\ 2(1-e^{-4|u|d}-e^{-\beta d/288})e^{\beta d/576}
       (d_R-p).                                                             \tag{20}
$$
Use (7)–(9) for the TV average, with the paper dependence of §4. For a joint ordinary deletion downweight the integrand by its conditional survival given $y$. The same bound holds since TV is at most one. Thus even the averaged product of norms diverges. A bound on the actual signed pairing may still hold. In particular this obstruction occurs **after** ring integration and differs from (12), (14) and (19).

Put $c$ equal to the layer of links based at radius $a$ and $\mu=\sigma_*^c$. No definition of $c$ here contains the source. Define
$$
 T(c)=\sigma_*[T_{\rm full}\mid c]=\frac{K_{a-1,c}e^S}{z_*},\qquad
 v(c)=\sigma_*[\psi_h(z)\mid c]=K_{a-1,c}\psi_h(z).
$$
Only this layer is needed by the inner kernel. The ratio $f_y$ already depends on $c$ alone, since only crossing faces can retain the outer endpoint in the inner density. Consequently
$$
 d\sigma_y^c=f_y\,d\mu,\quad d\tau_*^c=T\,d\mu,\quad
 \boxed{\ r_y=\mu(T f_y),\qquad m(y)=\mu(v f_y)\ },\qquad
 m(y)=\mu\big((v-\mu v)(f_y-\bar f)\big),\quad \bar f=E_{P^B}f_y .           \tag{21}
$$
The last equality uses $E_{P^B}m=0$ with the physical outer factor $e^V D_0$. This is the normalized contraction after summing hidden configurations with their signs. In particular $\mu v$ itself need not vanish. The unprojected factors of (20) need never be multiplied.

**A proved gain at the actual scaling.** Let $b_{\rm in}=\lfloor R/2\rfloor+1$. Apply the subring estimate of A70D15 §4 to $(b_{\rm in},a-1]$, of width $\ge R/16$, integrating the inside conditional exponential against the source-support variables. Between any two layers $c,c'$ the ordinary posterior on those variables has log density ratio of oscillation at most $D_0'=K R^3\beta^{2/3}$. Normalization bounds the density between $e^{-D_0'}$ and $e^{D_0'}$. Integrating **any** nonnegative source multiplier and then averaging the denominator in $\mu$ gives
$$
 e^{-D_0'}\le T(c)\le e^{D_0'},\qquad
 \|T-1\|_{2,\mu}\le\sqrt{e^{D_0'}-1}.
$$
The identical price holds for $f_y$ by the outer ring. This removes the volume exponential in (20) without paying any extra power of the growing source, but the remaining surface exponential is still too large. A positive fixed-price proof needs more than this estimate.

### Half-mass without a near-perfect comparison or a full-density bound

At the contact layer define the ordinary-to-signed affinity
$$
 H_y=\mu\sqrt{T f_y}\in[0,1],\qquad o_y=\mu\min(T,f_y).
$$
These compare the **ordinary contact law at $y$** with the **tilted contact law at $y_*$**. They do not exchange the underlying cores. For every $y$,
$$
 r_y\ge H_y^2,\qquad
 \Pr_{\sigma_y\otimes\tau_*}(L\le0)\ge o_y^2/2\ge H_y^4/8 .                \tag{22}
$$
The first assertion is Cauchy on $\mu$. For the second, restrict each independent contact to the common submeasure of mass $o_y$. Its two iid draws have probability at least half of $f_y(c')\ge f_y(c)$, which is exactly the desired direction. Cauchy on the two square roots gives $\operatorname{TV}\le\sqrt{1-H_y^2}$, hence $o_y\ge H_y^2/2$. No lower bound for the probability of the same event on the complete cores under their common part is being assumed. That full common part is exponentially small.

In particular a fixed $H_y\ge h_0>0$ off ordinary **exterior** mass $p$ would give $J_t=\log(2/h_0^2)$ with exception $2p$ by the first half of (22). The second half gives the literal pair-averaged success price $\ell=0$, $p_0=h_0^4/8$, hence $J_t=\log(16/h_0^4)$ by the half-mass argument, weaker but useful if only the success count is tested. This asserts a mass under the two independent draws given $y$. It does not imply a good conditional success probability at every ordinary $x$ outside exponentially small mass.

Here is a test of **separate half-annuli** that avoids the entire tilt density norm. For constants $A,B\ge0$, $\eta,\zeta\in[0,1]$, $\eta+\zeta<1$, it suffices to prove
$$
 \mu\{T< e^{-A}\}\le\eta,\qquad
 \mu\{f_y<e^{-B}\}\le\zeta                                                    \tag{23}
$$
with the second assertion off ordinary $y$-mass $p$. The two events are measured in the **same contact reference**, without independent resampling. The intersection yields $r_y\ge (1-\eta-\zeta)e^{-A-B}$ and $H_y\ge(1-\eta-\zeta)e^{-(A+B)/2}$. Thus (6) costs at most $A+B+\log(2/(1-\eta-\zeta))$ by direct integration. Positive constants for the lower quantiles are enough even with constant-size losses. An entropy alternative is
$$
 -\log r_y\le D(\mu\Vert\tau_*^c)+D(\mu\Vert\sigma_y^c).
$$
This is Jensen on (21). Using the full tilted relative entropy would reintroduce the hidden bulk. Even at the contact this inequality may be wasteful. For instance, with $y=y_*$ one has $r_y=1$ identically regardless of the first entropy.

For a radius-local way to test (23), work on the full ordinary ball at $y_*$ and take $A_1=S$ for the first test or $A_1=B_y-B_{y_*}$ for the second. Let $\nu_t$ be that law multiplied by $e^{tA_1}/E_*e^{tA_1}$, with $E_*$ the ordinary expectation at $y_*$. Its contact density with respect to $\mu$ at $t=1$ is respectively $T$ or $f_y$. At fixed $c$, the negative log of either density is exactly
$$
 \int_0^1 (E_{\nu_t} A_1-E_{\nu_t}[A_1\mid c])\,dt .
$$
The difference must be taken before pricing the integral. A bound uniform on all contacts is unnecessary. These two tests probe a deep source through the inner annulus at one held outer boundary, and an outer change through the other annulus with no source. They are sufficient new estimates and neither has been proved here at constant height.

### An exact test of the pair-dependent deletion at fixed height

One can retain the full sign of (10) and avoid any replacement of the success condition by a second moment of a density. Draw a single $(x,y)$ from the ordinary joint marginal. Given it use $k$ fresh independent $x'_j\sim\tau_*$ with that sign's deterministic maximizing boundary. Let
$$
 q(x,y)=\tau_*\{L>\ell\},\qquad
 B_k=E_{P^{AB}}q(x,y)^k
    =\Pr\{ L(x,x'_j,y,y_*)>\ell\ \text{for all }1\le j\le k\}.              \tag{24}
$$
At $k=\lceil\alpha R\rceil$ the pair version of §3 implies $B_k\le p+(1-p_0)^k$. Conversely $B_k\le C e^{-\lambda R}$ gives
$$
 P^{AB}\{q>1-p_0\}\le C(1-p_0)^{-1}
        e^{-(\lambda+\alpha\log(1-p_0))R}
$$
for $0<p_0<1$ and $\lambda>\alpha[-\log(1-p_0)]$. Thus an exponential rate at any fixed $\alpha>0$ suffices with an appropriate fixed $p_0$. Only *failure on every fresh signed draw* is required to decay exponentially. Section 4 rules out requiring exponentially small failure for one draw together with an exponentially small threshold $\ell$. It does not rule out a very small failure probability at a fixed positive threshold. At fixed $y$ the distribution of $L$ requires only the two contact marginals in (21). The integrand of (24) has the ordinary weight $e^{V(y)+U(x)}\Xi(x,y)/\mathcal Z_0$ times $k$ copies of $e^{U(x'_j)+S(x'_j)}\Xi(x'_j,y_*)/D_1(y_*)$. Each comparison inside is the sign of the four-product difference
$$
 \Xi(x,y)\Xi(x'_j,y_*)-e^\ell\Xi(x'_j,y)\Xi(x,y_*).
$$
In particular $k$ copies of the entire ordinary pair would compute a different number. For several signs or heads, take the union of the conditional failures on the original ordinary configurations. The ordinary pair retains the zero-source law. Every extra draw has the full signed tilt with its own normalizer.

### Deterministic finite degree control of the remaining signed comparisons

There is a non-asymptotic analytic reduction independent of the sampling experiment in §7. It makes the contribution beyond a specified degree negligible at the **site scale too**. For $0\le t\le T$ put $P_L(t)=\sum_{j=0}^L t^j/j!$. Direct comparison of series gives
$$
 0\le1-e^{-t}P_L(t)\le e^{(e-1)T-(L+1)} .
$$
Multiply the $j$th Poisson weight by $e^{j-L-1}$ on $j>L$. Set $\varepsilon=R^{-8}$. Shift each action argument to $t_p=\beta(2+2\operatorname{Re}U_p)\in[0,4\beta]$ and each signed source argument to $t_v=|u|(16+\epsilon E_h(v))\in[0,32|u|]$. All omitted deterministic exponentials, including $-u d\,P E_h(0)$ in $S$, are retained as constants or canceled only in matching ratios. Take
$$
 L_W=\left\lceil4(e-1)\beta+\log(48 N^4/\varepsilon)\right\rceil,\qquad
 L_S=\left\lceil32(e-1)|u|+\log(8d/\varepsilon)\right\rceil .
$$
Replace every factor by its polynomial times the deterministic shift factor. Every subproduct with at most $6N^4$ faces and $d$ source sites has ratio to the exact integrand in $[1-\varepsilon/4,1]$, by summing the discarded relative tails. This is a uniform relative statement for both signs and all boundary data. If only a single comparison inside radius $2R+1$ is approximated and the remaining torus marginal is left exact, $6N^4$ may be replaced in the count by $6(4R+7)^4$ for faces touching the ball. Then use $(4R+7)^4$ in place of $N^4$ in $L_W$. This proof uses the full count for a full-torus approximation. No assumption that $\log N=O(\log R)$ follows from $K(m)\ge m$.

Integrate these products by Haar, using conjugation for inverse links. In particular each approximate ring integral is an actual polynomial in the contact coordinates, of degree at most $6L_W$ **per link** since each link enters at most six faces. All ring-interior monomials use independent Haar integrals. For one quaternion odd monomials vanish and even moments of multi-index $2\alpha$ equal $\prod_i(1/2)_{\alpha_i}/(2)_{|\alpha|}$ by the spherical Gaussian integral, with rising factorials. These operations preserve the gauge invariance of each approximated weight. Factorial growth or signs of intermediate coefficients cannot be used to estimate the final contrast by a sum of magnitudes. The number of coefficients can be very large.

Write tildes for the resulting integrals, keeping the true anchor initially. Logs of unnormalized subintegrals change by at most $\varepsilon$ and the same two-sided log error holds for a normalized law relative to the exact one, since numerator and denominator each lose between zero and $\varepsilon$ in log. In particular $|\widetilde L-L|\le 2\varepsilon$ and $|\log\tilde z_1-\log z_1|\le\varepsilon$. For $k$ as in (24),
$$
 B_k(\ell+2\varepsilon)
 \le e^{(k+1)\varepsilon}\widetilde B_k(\ell),\qquad
 \widetilde B_k(\ell+2\varepsilon)\le e^{(k+1)\varepsilon} B_k(\ell).         \tag{25}
$$
Use the same anchor for each comparison and the indicated trial threshold as argument. There are exactly $k+1$ independently normalized measures in the density comparison. This multiplicative control preserves exponential failure prices. An additive polynomial error on failure probabilities would not. Even when $k$ grows linearly, $(k+1)\varepsilon=o(1)$. One can work at a fixed positive slack in $\ell$, chosen before the level. For a finite-degree anchor selection use a maximizer of $\tilde z_1$ at that level. Its true $z_1$ is at least $e^{-2\varepsilon}z_*$. Formula (2) holds with that new denominator. The half-mass bound then spends at most $2\varepsilon$ further in log. The $r_y\le1$ statements elsewhere use the *true* maximizer. Uniform validity of (25) at fixed anchors does not identify the success sets of two different anchors.

For the ordinary site form the difference of the approximated conditional and torus means of the **raw** $E_h$. Each mean changes by at most $16(e^\varepsilon-1)$ by the same density comparison. Thus for $\tilde m$ approximating $m(y)$,
$$
 |\tilde m(y)-m(y)|\le32(e^\varepsilon-1)\le64 R^{-8}.
$$
A single remaining positive test, for instance $\widetilde P^B\{|\tilde m|>J R^{-5}\}\le C e^{-\lambda R}$, would transfer to $|m|\le(J+1)R^{-5}$ except on mass $e^\varepsilon C e^{-\lambda R}$ at late levels. One can use signed replicated moments $\widetilde E^B[(R^5\tilde m)^{2k}]\le J^{2k}$ at $k=\lceil\alpha R\rceil$ as a stronger input with threshold $2J$, losing $2^{-2k}$. This latter condition may unnecessarily price a tail allowed by the site test. These are deterministic integration targets, with positive denominators. The remaining indicator integrations and their uniform rates have **not** been evaluated. The degree control does not imply them.

## 9. C/O · The missing physical estimates after these checks

**Partition.** One sufficient new lemma is the fixed-cost upper quantile of the signed integral (10) with the pair distribution and prices of §3. Another is the upper bound on the signed integral in (11). The latter dispenses with independent-core success events altogether. It suffices even to test $\log(M_u/K_R e^S)$ directly. The use of the larger $z_*$ is a sufficient choice that might be more expensive. Neither the charge comparison nor an estimator with bounded relative error bounds the true normalized signed value. In particular the fixed-$\ell$, fixed-$p_0$ form of A70D15 (18) remains open.

**Site.** For $m(y)=\sigma_y\psi_h(z)$ one has $E_{P^B}m=0$. With $y'$ an independent ordinary exterior, interpolate the outer **actions** from $B_{y'}$ to $B_y$ in the entire ordinary inside law on $x,w$, normalized at each parameter. Then exactly
$$
 m(y)=\int P^B(dy')\int_0^1
 \operatorname{Cov}_{0,t;y',y}(\psi_h(z),B_y-B_{y'})\,dt .                   \tag{26}
$$
Differentiate the normalized site expectation, then subtract its unconditional mean. It suffices to bound the magnitude of the right side by $J R^{-5}$ off ordinary exterior mass $p$. The tower to radius $R$ loses at most $32\sqrt p$ off mass $\sqrt p$ by Markov. For positive $J$ take the fixed-data onset making this $\le J R^{-5}$ and use $J_s=2J$ with the adjusted rate. For comparison a uniform bound $C/(\beta R^8)$ per unscaled trace difference after signed covariance and integration would give $5000C R^{-5}$. The contact obstruction in [604324 lines 109–125 and 197–247](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md) concerns a translated stencil **adjacent** to a controlled pin. It defeats multiplying worst adjacent-row oscillation bounds. It does not evaluate (26) through this free annulus. The source partition bound at the two growing signs does not give (26) by differentiation.

**Tuples, actual radius weights and signs.** Use $S=\sum_i u_i C_i$, $X=d\sum_i u_i\psi_{h_i}(z_i)$ and let $\mathcal F_j$ hold links outside the union of balls of radius $R+j$, $0\le j<R$. Write $K_{ij}$ for the individual ball kernels. With $V_0=d\sum_i|u_i|$ define
$$
 h_j=P[X\mid\mathcal F_j],\qquad
 f_{j,s}=\frac{\prod_i K_{ij}e^{s u_i C_i}}{P e^{sS}},\qquad
 B_u=\frac1R\sum_{j<R}(h_j-\log f_{j,1}).
$$
There is just one global denominator. The conditional product is exact because separation is at least $16R/3>4R+4$. At $2R+1$ it gives $P e^S\le\prod_i M_{u_i}$. If both parts of (1) held on the common good event, $h_0-\log f_{0,1}\le n(32J_s/\min_h c_h+J_t)$ there since $d\le R^4$. Always $|h_j-\log f_{j,1}|\le64V_0$. The tower and convexity of $-\log$ give
$$
 B_u\le R^{-1}\sum_{j<R}P[h_0-\log f_{0,1}\mid\mathcal F_j].
$$
If the common bad event costs $C_{n,h,\delta}e^{-\gamma'R}$, delete where the average of its ordinary conditional probabilities exceeds $e^{-\gamma'R/2}$. This costs at most $C_{n,h,\delta}e^{-\gamma'R/2}$ and the extra contribution is at most $64V_0e^{-\gamma'R/2}=o(1)$ for the fixed tuple. On the remaining common event $e^{\lambda B_u}$ thus has a bound $D^n$ for any fixed $\lambda>0$ after enlarging the onset. The sign on the log is negative. This is a sufficient signed paper route.

With noisy outside-in readings starting at the exterior of radius $2R$, retain the initial conditional terms if that exterior is held. A bit $Y_i$ measuring coordinate $q_i$ has conditional success law $1/2+q_i/4$ given the field. A bit at bases $R+j+1$ enters the average with weight $(j+1)/R$. Let $p_i,q_i'$ denote ordinary and tilted posterior success probabilities at the same past. Write $a_i=\operatorname{Cov}_0(X,q_i\mid{\rm past})/[4p_i(1-p_i)]$. The innovation in the signed observable has coefficient $a_i+\operatorname{logit}p_i-\operatorname{logit}q_i'$ multiplying $Y_i-p_i$, plus predictable drift $\operatorname{kl}(p_i\Vert q_i')$ before weighting. This follows by the two-value martingale identity and the ordinary-over-tilted likelihood. One must add $E_0[X\mid{\rm entry}]$ and the entry negative log likelihood or explicitly price a reset. At a completed layer countably many fresh independent readings per coordinate recover that layer. At fixed cutoff the source is bounded and its projected likelihood is bounded above and away from zero, so conditional expectations and logs pass to the layer limit. This justification is not uniform in the cutoff. No small conditional variance at a late history supplies the empty or earlier prefix budget.

**Cut and other annulus obligations.** For comparison with [05D1FF lines 46–78](SKYDIVE_WILSON_DYADIC_SIGNED_MOMENTS_AND_SWAP_COST_20261227_05D1FF.md), choose $k_c=\lceil R^{1/4}\rceil$ or $\lfloor R/8\rfloor$, $v_c=6k_c^4$. In each annulus of bases $R+1,\ldots,2R-1$ use each translated cube of side $k_c+1$ contained there. Sum all six charges per base on the aligned side $k_c$. $G^-$ requires each sum at most $48((8+6\log50)/6+4)v_c/\beta$, $G^+$ doubles this. They are exterior at $b$ and $R$. For $P^+=P(\cdot\mid G^+)$ the signed global denominator is
$$
 P^+e^{sS}=P e^{sS}\,\frac{P_s(G^+)}{P(G^+)} .
$$
The two probabilities have to be bounded under their respective laws. In particular global tilted survival is not ordinary survival. At radius $R+j$ the cut may read the inside. Use its actual patched restriction, and multiply the uncut conditional exponential by the conditional tilted-to-ordinary survival ratio. The prior paper comparison on $G^-$ uses $q=(4R+1)^4e^{-2v_c}$, inner failure $\le q$ per slot under either normalized kernel and global failure $\le nq$. The resulting signed error is at most $32qV_0+n[-\log(1-q)]-\log(1-nq)$ there. These are separate retention estimates, not a bound on (10). The alternative dyadic test asks for
$$
 P^+\!\left[(1_{G^-}\min(R,[B_u^+]_+))^{2k}\right]\le A^n B^k(k!)^2,
 \quad k=1,2,4,\ldots,\ k\le R ,
$$
where the superscript on $B_u^+$ means recomputation under the normalized cut. The first-layer anchor uses no such cap. An exceptional event under $P$ cannot be deleted at will under $\tau_*$, $P_s$, or a further conditioned law.

### One explicit conditional balance, including the common event

For example take the two deterministic tests of §8 with $k=R$, true maximizing layers and fixed $\ell,J>0$. Assume for each head and both signs
$$
 \widetilde B_R(\ell)\le C_{h,\delta}e^{-\lambda R},\qquad
 \widetilde P^B\{|\tilde m|>J R^{-5}\}\le C_{h,\delta}e^{-\lambda R},
 \qquad \lambda>0 .                                                         \tag{27}
$$
The second test is ordinary and sign-independent. These are **missing**, with $\lambda,\ell,J$ fixed before the head and $\delta$. Neither uses a continuum estimate. At the true anchor (25) gives $B_R(\ell+2\varepsilon)\le 2C_{h,\delta}e^{-\lambda R}$ eventually. Choose $p_0=1-e^{-\lambda/2}$ and use threshold $\ell+1$ to absorb all $2\varepsilon$. Conditional failure above $1-p_0$ costs at most $2C_{h,\delta}e^{-\lambda R/2}$, with no ceiling loss since $k=R$. The half-mass tower on the common intersection of both signs' good pairs costs at most $8C_{h,\delta}e^{-\lambda R/2}$. For the site, the ordinary bad exterior mass is at most $2C_{h,\delta}e^{-\lambda R}$. Delete where its conditional mass exceeds $e^{-\lambda R/2}$ at radius $R$, costing at most $2C_{h,\delta}e^{-\lambda R/2}$. Then $32e^{-\lambda R/2}\le R^{-5}$ eventually. Thus (1) follows conditionally with
$$
 J_t=\ell+1+\log(2/p_0),\qquad J_s=J+2,\qquad
 P(T^c)\le10C_{h,\delta}e^{-\lambda R/2}.
$$
For exact untruncated (24) use $\ell$ instead of $\ell+1$. The near-maximizing polynomial anchor also fits the unit slack since $4\varepsilon\le1$. No pair success sets at one anchor are transferred to a different one.

After translation and union over slots, the preceding tower calculation gives, on one ordinary event for **all** signs, $B_u\le nL$ with $L=32J_s/\min c_h+J_t+1$ and failure at most $10(\sum_i C_{h_i,\delta}) e^{-\lambda R/4}$ after the fixed-tuple onset. The event comes from ordinary conditional probabilities. It is not an exclusion under a changed tilt. For the specified charge restriction, using the separate prior comparison above, on this event intersected with $G^-$ the cap variable is at most $n(L+1)$ eventually. Off $G^-$ it is zero. The remaining failure has $P^+$ mass at most $e^{-\lambda R/8}$ after increasing the onset, since $P(G^+)\ge1-nq$. Thus for every integer $k\ge1$, in particular all required dyadic orders, the moment is bounded by
$$
 [n(L+1)]^{2k}+R^{2k}e^{-\lambda R/8}
 \le (e^n+1)\,[4\max\{(L+1)^2,(8/\lambda)^2\}]^k (k!)^2 .
$$
Use $x^{2k}\le(2k)!e^x$ at $x=n,\lambda R/8$ and $(2k)!\le4^k(k!)^2$. Take $A=2e$ and the displayed bracket for $B$. This is a conditional fixed-base calculation. It prices the undeleted capped tail under the stated cut without estimating an uncapped exponential on an arbitrarily deleted set.

**Lean interface.** The all-label hypothesis in §10 requires, on one retained set, a pointwise lower bound for
$$
 \frac{d^2}{ds^2}\log f_{j,s}
 =\sum_i u_i^2\operatorname{Var}_{K_{ij}^{s u_i}}(C_i)
    -\operatorname{Var}_{P_s}(S)
 \ \ge -nC_v
$$
for every indicated $j,s$ and vector of allowed magnitudes, plus an exponential integral of the separate absolute core oscillations and the exceptional probability. Here $K_{ij}^{s u_i}$ denotes the normalized ball tilt by $e^{s u_i C_i}$. Average excess under the tilted law equals minus the variance of the projected conditional score when the locality and separation premises hold. That average does not imply the pointwise bound. Neither (6) nor the signed paper route proves these binders, their extension to other channels or the later tower assumptions.

## 10. S · Reproducible source ledger and proposed handoff

Lean paths relative to `LEAN/aperanton/Aperanton/` at `c51d0165f83ad6570919cfe384a5a9f4270cdc13`. The listed declarations and binders were read as source. No current kernel check or axiom report is claimed.

| Source and lines | What enters this calculation |
|---|---|
| `LatticeGaugeModel4D.lean` 334–342, 566–576, 604–611 | Fundamental representation, ordered links, gauge rotations and positive Wilson log action. |
| `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` 162–178, 456–464, 4696–4708 | `icnrCurvQuadCovDerivRem`, the specified closed-loop mix and `canonicalReflWiredPUV`. |
| `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` 329–335, 369–381 and `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758 | `wiredExponent`, `idcRawField_loopChannel`, ordinary subtraction, switched mix and late powers for the named representatives. |
| `TwoLoopRescaledSchedule4D.lean` 144–153, 246–264, 439–442 and `UVCompositeOperatorLocalization4D.lean` 369–374, 501–508, 925–944, 2426–2427 | Spacing, schedule, torus, `ballLinkPred`, `ballCondExpect`, `annulusCondCentred`, `uvAnnulusRadius`. |
| `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` 75–79, 109, 146–160, 440–444 | `joint_moment` at twice doubled sides, $0\le\beta\le N$, exponent $\beta/48$, cost $(8+6\log50)/6$ per face. No automatic version after conditioning. |
| `TheMixedDifferenceOfAWeightPassesToTheNextLevelWithTheFactorOneAcrossARingOfBlocks4D.lean` 1332–1345, 1399–1404 | `abs_log_kerStepWeight_fourPoint_le_of_ring` uses a held coarse field density, its cutoff, retention for four coarse data and separated coarse-link changes. `abs_log_mul_fourPoint_le` removes a separable factor. Neither supplies this unblocked anchored response. |
| `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` 124–137, 476–482, 704–716, 766–794 and `MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D.lean` 339–349 | `jointExcessVar`, `coreBoxAt`, `boxTilt`, `JointExcessVarianceHyp` and `torusTiltMean_jointExcessVar`. |
| `EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean` 1326–1331, 1375–1393 | `su2_complete_of_cold_schedule_with_furtherMixing` assumes the schedule and further inputs. After the binary choices the joint input uses its own `p_uv` and raw field on `withFurtherMixing`. Reflection, rotation, Ward, charge and expansion premises remain. Do not transfer the specific switched rows to this tower without matching the data. |

Local predecessor checks, SHA-256 of the full Markdown files at inspection

| Paper | Digest |
|---|---|
| A70D15 linked in the opening, §§4–6,8 | `35A445C29E9DF0800DB9E23E9B2886EBB420881AE2171C9ED22C8BD7288F6A16` |
| 604324 linked in §2, (1) and §§4–5 | `63380D6B47CD57CF3594E0CB16EB67568EE4F1C4A7EAFA0F1C201DBD0DB5EAEE` |
| 05D1FF linked in §9, (1)–(3) | `AA433FE4391D4314C2021606F0E67BF901C2C63423DB5DB9640326388A604D8C` |

**Handoff decision.** The most discriminating next calculation is a one-sided bound on the signed, double-integrated covariance in (10) for $x\sim\sigma_y,\ x'\sim\tau_*$ at ordinary $y$, or the signed difference (11) directly. For the pair-dependent version test (24)–(25) on the contacts in (21), with (23) as a separate sufficient route for the partition. Keep the two fixed sign anchors separate. Test the actual projection (26) at the same physical separation. The failure of the absolute grouped product, the endpoint Jensen penalty and the exact step-count estimates are finite paper results. They do not decide the fixed-price signed estimate. This document is an uncommitted snapshot for review. No active proof input or slot was used.
