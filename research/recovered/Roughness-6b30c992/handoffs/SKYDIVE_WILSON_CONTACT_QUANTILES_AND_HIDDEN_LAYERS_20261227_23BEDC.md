# III/master · Contact quantiles and hidden layers for F112 and F123

27 December 2026 EST. New paper following [C51D01 §8 and (27)](SKYDIVE_WILSON_MAXIMIZING_EXTERIOR_20261227_C51D01.md). Source pin `23bedc242fa9d0d4daf08215fe3c60ed16716cd3`. P denotes a paper proof, C a conditional implication, S inspected source and O a remaining estimate. No Lean validation, build, bundled program, registration, other agent, message to another session or edit of a previous file.

## 1. Decision

**P/C.** Either orientation of a contact relative entropy bound works for the partition. It costs the entropy budget plus $\log 2$ at the first layer. A constant affinity also suffices. I separate the additional ordinary upper tail needed for the first bound of (27). With a fixed contact affinity floor this upper tail is necessary and sufficient, allowing changes of fixed constants.

**P.** There is an obstruction to proving either KL bound by comparing the contact kernels at two independently drawn environments, even after quotienting the comparison by local gauges. At the requested radius $a=\lfloor3R/5\rfloor$, a comparison by conditioning on the neighboring environments and averaging conditional KL requires order $R^3$ mutual information in the coupling of the environments' gauge classes. The corresponding averaged conditional affinity of independent environments is exponentially small in $R^3$. This holds at the actual maximizing tilt against ordinary typical exteriors. It is a lower bound on the **cost of this method**. Mixtures can have much smaller KL than that cost.

**P.** I also test the two likelihoods of (23) by retaining very little extra information in the conditional integrals.

* On the inner side a single gauge-invariant decision in a source-free slice, at depths growing as a constant times $\log\beta$ beyond the filled box, separates the ordinary and the true signed tilt at **every held contact**. The proof uses the movable top links of each of the two actual heads, then the Wilson one-link conditional forces. It uses the earlier paper subring estimate for uniformity of the ordinary comparison.
* On the outer side a sparse array of closed plaquette scalars at the last ring layer suffices. For this enlarged observation the second quantile of (23) fails and the all-fail probability of (27) tends to **one** at every fixed threshold. The error estimates use the real outside Wilson action. They allow a logarithmic number of retained plaquettes with a sufficiently large fixed coefficient. This calculation also proves the obstruction at the actual contact in the previous paragraph.

**O.** The original tests integrate out both extra observations. Neither failure can be pushed through that projection as a lower bound on marginal KL. I have no fixed bound or counterexample for the two fully projected contact laws. The finite estimates below describe precisely what has to cancel under that projection. The site estimate in (27) is separate.

## 2. S/P · One physical experiment at each cutoff

Use positive links of a periodic $N^4$ Wilson box, probability Haar on each, and the fundamental trace. The ordinary torus law $\mathsf W$ has density proportional to $\exp(2\beta\sum_p\operatorname{Re}U_p)$ with one increasing pair per base. Unit quaternions have $D_p=|1-U_p|^2=2-2\operatorname{Re}U_p$. Use
$$
 a_m=\ell_{\rm conf}/(2^m M_1),\quad K(m)\ge m,\quad
 N=2^{1+K(m)+m}M_1,\quad R=\lfloor\delta/(16a_m)\rfloor,\quad
 H=\lfloor R/2\rfloor,\quad L=H+1,\quad b=\lfloor4R/5\rfloor .
$$
The fixed schedule has positive slope and vanishing higher-loop remainder, so $\beta=c_1\log R+O_\delta(1+\log\log R)$, eventually $R\ge10^5$, $4\mid N$, $N>8R+8$, $1\le\beta\le R$. Any stronger thresholds below are on this same sequence. No cold schedule is constructed here.

At $h=(1,k,l)$ with $(k,l)=(1,2)$ or $(2,3)$ let
$$
 E_h(v)=8\,\operatorname{Im}U_{01}(v)\cdot
    \operatorname{Im}\big(U_0(v)U_{kl}(v+\hat0)U_0(v)^{-1}-U_{kl}(v)\big),
 \quad \psi_h=E_h-\mathsf W E_h(0),\quad
 S=u\!\sum_{v\in z+\{0,\ldots,H\}^4}\!\psi_h(v),\qquad
 u=\epsilon\,32R/c_h,\quad\epsilon\in\{-1,1\}.
$$
The late wired powers $a_m^5 a_m^{-5}$ cancel. Translations below use $z=0$. Keep the original ordinary centering in $S$, also after conditioning. Only a common deterministic factor disappears in a normalized tilt. The largest link-base radius in the source is $L$. A link belongs to a shell by its base, including outgoing links.

Constants $c_h,r_*>0$, all prices and rates precede the choice of head and $0<\delta\le r_*$. Allow a coefficient and onset depending on that data. Then use every later $m$, every placement and both signs with one ordinary deletion. For tuple use, fix the constants before any fixed $n\ge1$, ordered list including repetitions and $\delta$. Allow a coefficient and onset at that point, then all placements with $a_m d_\infty(z_i,z_j)\ge\delta/3$ and all signs on one event. A fixed-tuple onset does not justify a price growing with $n$. No limit is taken in $u$ at fixed cutoff.

### Exact disintegration

Let $c$ be the entire layer at radius $a$, $x$ the ball through $a$ including $c$, $w$ the links with bases in $(a,b]$, and $y$ the exterior beyond $b$. Split the log action as $U(x)+V(y)+W(x,w,y)$, where $W$ includes every face meeting $w$. No face jumps a layer. With probability Haar in each integral set
$$
 \Xi(x,y)=\int e^{W(x,w,y)}dw,\quad D_s(y)=\int e^{U(x)+sS(x)}\Xi(x,y)\,dx,
 \quad z_s(y)=D_s(y)/D_0(y),\quad \mathcal Z_s=\int e^{V(y)}D_s(y)\,dy .
$$
The ordinary exterior law is $\pi(dy)=e^{V(y)}D_0(y)\,dy/\mathcal Z_0$, the tilted one is $\pi_s(dy)=e^{V(y)}D_s(y)\,dy/\mathcal Z_s$. The conditional core law at $y$ is $\sigma_y(dx)=e^{U(x)}\Xi(x,y)\,dx/D_0(y)$. The conditional ring law given both ends is $e^Wdw/\Xi$ under either source. Fix a deterministic maximizer $y_*$ of $z_1$ for each head and sign at this cutoff. Define
$$
 \mu=\sigma_*^c,\quad
 \tau_*(dx)=e^S\sigma_*(dx)/z_1(y_*),\quad
 P=\tau_*^c=T\mu,\quad Q_y=\sigma_y^c=f_y\mu .
$$
Here $P$ names a contact law, not the torus law. With $K_j$ the normalized ordinary ball kernel,
$$
 T(c)=K_{a-1,c} e^S/z_1(y_*),\qquad
 f_y(c)=\frac{\Xi(x,y)D_0(y_*)}{\Xi(x,y_*)D_0(y)},\qquad
 r_y=\frac{z_1(y)}{z_1(y_*)}=\mu(T f_y)\le1 .                              \tag{1}
$$
Indeed $\Xi$ reads only $c$ on the core side, and interior and exterior of that layer are conditionally independent given it. Thus the conditional law of the inner variables of $x$ given $c$ is the same under all $\sigma_y$. Tilting changes the inside conditional and its scalar normalizer. Integrating that normalizer against $Q_y$ proves (1). These are continuous positive kernels on compact spaces. All the displayed marginal densities are equivalent and bounded above and below at a fixed volume. Their bounds need not be uniform. The ordering does not allow selection of a new sign or maximizer after a core draw.

The statements about $\pi$ and exceptional exteriors use **ordinary** probability. A fixed exterior likelihood, adapted stop or charge mask reading only bases beyond $R$ is common to both laws at a held $y$. The interior kernels at that $y$ are unchanged. For a common mask $G$ the global tilted normalizer against the restricted ordinary law is $(\mathcal Z_s/\mathcal Z_0)\mathsf W_s(G)/\mathsf W(G)$, where $\mathsf W_s=e^{sS}\mathsf W/(\mathsf W e^{sS})$. A maximizing layer at $b+1$ can always be completed compatibly with such a supported far history. The exterior distribution after a rare history can change. No typical-exterior estimate is asserted uniformly after such histories.

## 3. P/C · The entropy diagnostic and the exact extra tail in (27)

Write $\rho_y=\int\sqrt{dP\,dQ_y}$, with TV in the supremum-over-events convention. Then
$$
 r_y\ge\rho_y^2
 \ge\max\{e^{-D(P\Vert Q_y)},e^{-D(Q_y\Vert P)},(1-\operatorname{TV}(P,Q_y))^2\}.       \tag{2}
$$
The first step is Cauchy against the probability $\mu$. Under $P$, $\rho_y=E_P e^{-\frac12\log(dP/dQ_y)}$, and under $Q_y$ reverse the ratio. Jensen proves the two entropy inequalities. Pointwise $\sqrt{T f_y}\ge\min(T,f_y)$. The divergences in (2) compare the two **different normalized contact laws**, not either one with $\mu$. In particular,
$$
 D(P\Vert Q_y)=\mu[T(\log T-\log f_y)],\qquad
 D(Q_y\Vert P)=\mu[f_y(\log f_y-\log T)].
$$
These differences retain the signs. For an abstract normalization check take three atoms of $\mu$-masses $1/8,1/8,3/4$. Give $P$ masses $(1-\varepsilon)(63/64,1/64)$ on the first two atoms and $\varepsilon$ on the third. Interchange the first two for $Q_y$. Both divergences are $\le\log 63$ and $\mu(T f_y)=16(1-\varepsilon)^2(63/64)(1/64)+4\varepsilon^2/3<1$ for small $\varepsilon>0$. Yet for each fixed pair of finite heights the two lower-tail losses are each at least $3/4$ as $\varepsilon\downarrow0$. An anchor row $f_*=1$ gives ratio one. This checks the logical distinction without a Wilson claim.

If either divergence is $\le D_0'$ outside $\pi$-mass $p$, then $K_R e^S\ge e^{-D_0'}z_1(y_*)/2$ outside ordinary mass $2p$ by conditioning on the smaller exterior at $R$ and applying Markov to conditional bad mass. Continuity, nesting and full support give $M_u=\sup K_{2R+1}e^S\le z_1(y_*)$. Thus $J_t=D_0'+\log 2$ suffices in [604324 (1)](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md). A lower affinity $h_0>0$ gives $J_t=\log(2/h_0^2)$. This use of (2) does not require that the two quantiles in C51D01 (23) hold.

### A precise characterization with changes of fixed constants

In the original test the ordinary contact is drawn under $Q_y$ and the second under $P$, independently at fixed $y$. Write
$$
 L_y(c,c')=\log f_y(c)-\log f_y(c'),\quad
 q_\ell(c,y)=P\{c': f_y(c')<e^{-\ell} f_y(c)\},\quad
 B_R(\ell)=\int\pi(dy)Q_y(dc)\,q_\ell(c,y)^R .
$$
The strict inequality represents failure, including the correct convention for ties. It exchanges the exterior assignments while keeping the signed source with its own core. The numerator of (1) uses only one source. There is no swapped factor $e^{S(x)-S(x')}$.

For this paragraph "exponential exception" means $\le C_{h,\delta}e^{-\gamma R}$ for some fixed positive $\gamma$ with the order of §2. The existence of a fixed finite $\ell\ge0$ with exponentially small $B_R(\ell)$ is equivalent to the conjunction of the following two fixed-constant statements.

* **Upper tail U.** $f_y(c)\le F$ off an exponential exception under $\pi(dy)Q_y(dc)$, $F\ge1$.
* **Lower mass V.** $P\{f_y\ge t\}\ge p_1$ off an exponential exception under $\pi$, with $0<t\le1$, $p_1>0$.

Indeed, if $B_R(\ell)\le C e^{-\lambda R}$ take $p_1=1-e^{-\lambda/2}$. Off joint mass $C e^{-\lambda R/2}$ the conditional success is at least $p_1$. Since $E_P f_y=r_y\le1$, Markov gives U with $F=e^\ell/p_1$. Also $Q_y\{f_y<1/2\}\le1/2$. Delete the $y$ where conditional failure of the success **bound** exceeds $1/4$, costing at most $4C e^{-\lambda R/2}$. At every remaining $y$ some qualifying $c$ has $f_y(c)\ge1/2$, proving V with $t=e^{-\ell}/2$. Conversely choose $\ell=\log(F/t)$. On both good sets the conditional failure is at most $1-p_1$. Hence
$$
 B_R(\ell)\le p_U+p_V+(1-p_1)^R.                                            \tag{3}
$$
Here $p_U,p_V$ are the two exceptional masses. The constrained pair route pays $J_t=\ell+\log(2/p_1)$ after the same half-mass argument. V alone pays $\log(2/(tp_1))$ for the partition since $r_y\ge tp_1$.

This addresses the finite-degree test too. At the same true anchor C51D01 lines 422–449 give $B_R(\ell+2R^{-8})\le e^{(R+1)R^{-8}}\widetilde B_R(\ell)$ and its converse with tildes exchanged. Both hold by the positive shifted exponential truncation, with four ring factors in each contrast and $R+1$ normalized independent factors in the trial law. A fixed unit of threshold slack suffices. No additive polynomial perturbation of the exceptional mass is used.

**Implications for (23).** Those two quantiles give V with $t=e^{-B}$, $p_1=e^{-A}(1-\eta-\zeta)$ by integrating $T$ on the common good contact set. They also give $r_y\ge(1-\eta-\zeta)e^{-A-B}$. A direct $\rho_y\ge h_0$ gives V with $t=p_1=h_0^2/4$. In fact $\rho_y\le\sqrt t+\sqrt{P(f_y\ge t)}$ by splitting the affinity and using $Q_y(f_y<t)\le t$. Therefore under any of these fixed floors the remaining issue for the first bound in (27) is exactly U. U alone implies $\mu\{f_y\ge1/4\}\ge1/(2F)$ outside $4p_U$ by deleting the $y$ with $Q_y(f_y>F)>1/4$ and integrating on $1/4\le f_y\le F$. Thus the first lower quantile with $\eta<1/(2F)$ would suffice in conjunction with U. None of these statements estimates a conditional mean of the site.

**Why U cannot simply be dropped.** On a two-atom contact space let $\mu(A)=e^{-R}$, $T=1$, $Q_y(A)=1/2$, $f_y=dQ_y/d\mu$. At an anchor take $f_*=1$. Then $r_y=1$, $D(P\Vert Q_y)\le\log 2$, and both lower quantiles hold with zero loss and $A_{\rm price}=0,B=\log 2$. Yet $B_R$ for this row at any fixed $\ell$ is at least $(1-e^{-R})^R/2$ eventually. Even both KL bounds suffice only for the partition in general. Replace $\mu(A)$ by $e^{-\sqrt R}$ and $Q_y(A)$ by $1/\sqrt R$. The reverse divergence $D(Q_y\Vert P)$ is at most one eventually and $D(P\Vert Q_y)\le\log 2$, but the lower bound becomes $(1-e^{-\sqrt R})^R/\sqrt R$. Give the row a fixed positive exterior probability. These are abstract examples with the required normalization, not Wilson counterexamples.

## 4. P/C · Where a common channel really exists

A shell state consists of **all** positive links based at one radius. A face reads bases at most one apart in sup distance. The radial Gibbs weight is therefore a nearest-neighbor path weight after integration of the deepest ball and the far outside. In particular the following two channels exist without supposing a dynamics or mixing estimate.

* **Outward, from $L$ to $a$.** Use the ordinary Wilson ball at $y_*$, uncut. All of $S$ is inside or on $L$. Given a shell at $r\ge L$, the law farther out up to the fixed end is identical under the ordinary and tilted initial data. The transition to a larger radius includes the outer partition function for continuation to $y_*$. Iteration sends the two input laws to $\mu$ and $P$.
* **Inward, from $b+1$ to $a$.** Given the outer shell, the continuation inward is ordinary under either boundary choice. The two fixed rows start at the shells of $y,y_*$. After a first inward step the densities are positive. Iteration gives $Q_y,\mu$. There is no common inward channel for erasing the deep tilt while its support lies in the future.

To see the normalizer in either direction, let $V_r(s)$ be the positive weight of faces internal to shell $r$ and $W_r(s,t)$ the weight of faces across $r,r+1$. The outward row is proportional to $W_r(s,t)V_{r+1}(t)Z^{\rm far}_{r+1}(t)\,dt$, divided by its integral in $t$. The inward version uses the inner partition and the other incident weight. Sources in the already integrated past cancel. When fixing $c$, this same shielding gives (1). A mask reaching across the transition or a selection using unobserved variables invalidates the argument without a new disintegration. The listed charge cut at bases $R+1,\ldots,2R-1$ and noisy readings only at radii $\ge R+1$ do not reach either of these two chains after the boundary at $b+1$ is given. For general versions statements are a.s., or pointwise with the displayed finite kernels.

**The benchmark.** A channel $K\ge\varepsilon\nu$ with common probability $\nu$ is the mixture $\varepsilon\nu+(1-\varepsilon)K'$. Joint convexity then data processing give
$$
 D(\alpha K\Vert\alpha' K)\le(1-\varepsilon)D(\alpha\Vert\alpha').
$$
Use finite initial entropy before multiplying factors. The Wilson exponent here is $2\beta$ times the scalar quaternion component. Six incident faces give a log range $\le24\beta$, so the elementary single-link Haar floor is $e^{-24\beta}$. The $e^{-12\beta}$ benchmark uses a trace divided by two. Conditional mixtures preserve the floor on free links, and sequential sampling gives $e^{-24\beta m'}$ for an $m'$-link shell with no further hard constraint or source on it. A full shell at these radii has order $R^3$ links. The sum of the resulting Doeblin discounts over $O(R)$ such steps tends to zero. Single-link discounts cannot just be multiplied as contractions of all information when the transition also copies other coordinates.

After the first inward step, or one free outward step from arbitrary initial laws, a crude bound on both KL directions is $48\beta m'$ from upper and lower Haar comparisons. Here a shell in the range used has $m'\le1000 R^3$. Thus a product of valid contraction factors at most $1/(8\cdot48000\beta R^3)$ on **each** remaining chain would suffice to make the two divergences against $\mu$ at most $1/8$ apiece. Pinsker and the triangle inequality then give $\rho_y\ge1/2$ and $J_t\le\log 8$ wherever these estimates hold. They do not prove U. The two distinct chains cannot be concatenated into a single asserted channel from the tilted source to the ordinary changed boundary.

### Charge comparison for a local patch

I use the following prior paper input explicitly. [A70D15 §4, lines 103–132](SKYDIVE_WILSON_INTEGRATED_RING_OVERLAP_20261227_A70D15.md) bounds the absolute mixed log difference of a free ring by $K_0 R_0^3\beta^{2/3}$, $K_0=10^{13}$, whenever the two integer radii lie between $R_0/2$ and $9R_0/10$, have gap $\ge R_0/16$, $R_0\ge10^5$, $1\le\beta\le R_0$, $4\mid N$, $N>8R_0+8$. Its proof uses the periodic charge moment, two fixed endpoints, random tree gauges and a uniformly placed intervening cut. Here it is used only at nested **ordinary** boundaries. This is a paper dependency of the uniform-in-outer-value estimates, not a kernel theorem.

If a patch of monitored links is in the smaller ball, changing the prescribed outer field changes the log of the unnormalized inner density by oscillation at most this mixed difference. Normalization costs the same upper bound on log density ratio. Mix the reference outer assignment under the ordinary torus law. For any set $\mathcal P$ of faces reading only that smaller ball and untouched by any source in the comparison, the resulting ordinary conditional tail is
$$
 \Pr\{\sum_{p\in\mathcal P}|\operatorname{Im}U_p|^2\ge v\}
 \le\exp\{K_0R_0^3\beta^{2/3}+6|\mathcal P|-\beta v/48\}.                 \tag{4}
$$
Use $|\operatorname{Im}U_p|^2\le D_p$ and `joint_moment` on the torus, then the density bound. This applies with arbitrary data outside the larger ball when its interior is ordinary. Merely requiring the source to miss the tested faces would not suffice. The parameter $R_0$ here may be a new *local* size in the same box, without changing $\beta$.

## 5. P · A source-matched inner obstruction through free layers

The following argument detects a feature of the filled sources after eliminating all their links. It is also useful for testing spatial entropy contraction.

### Last time slice for the two actual signs

Work conditional on any $c$ at radius $a$, with the ordinary ball through $a-1$ or its normalized tilt by $e^S$. Let $n_0=L^3$, $v\in\{0,\ldots,H\}^3$, $p=(H,v)$. Write $A_v=U_{01}(p)$, $B_v=U_{kl}(p)$ and $D_v'=U_0(p)U_{kl}(p+\hat0)U_0(p)^{-1}$. Hold all links except
$$
 U_1(L,v),\qquad U_l(L,v+\hat k),\qquad v\in\{0,\ldots,H\}^3 ,
$$
where the directions in the spatial argument are spatial unit shifts. All selected links are separate from the held contact. They enter only the top-time summands of the source. The map to the $2n_0$ variables $(A_v,D_v')$ preserves product Haar. First use the link at direction 1 in the electric plaquette once at each site. Given those values, solve the magnetic faces successively in direction $k$ along each open row, starting with the held link at coordinate zero. The variable $U_l(L,v+\hat k)$ occurs once in its new face and its predecessor has already been determined. Multiplication, conjugation and inversion preserve Haar. For F112 the already determined direction-1 links enter the magnetic faces and are kept in the inversion. For F123 the direction-2 links there are held. There is no closing constraint since the lifted rows do not wrap.

At a fixed $B_v$ the maximum of $\epsilon E_h(p)$ is $8(1+|\operatorname{Im} B_v|)$. Choose the transported imaginary vector unit and opposite $\operatorname{Im}B_v$ and the electric one $\epsilon$ times that unit. Use any axis for zero. The loss is at least $8(1-|\operatorname{Im}D_v'|)\ge4(1-|\operatorname{Im}D_v'|^2)$. Inside chord caps of radius $1/128$ at both choices the loss is at most $24/128$. Their joint Haar mass at each site is at least $(b_0 128^{-3})^2$ with $b_0=8/(3\pi^3)$ by the polar density on $S^3$. The touched Wilson terms have log range at most $48\beta n_0$. Comparing the adverse numerator with this part of the actual denominator gives
$$
 \Pr_{\rm tilt}\{\sum_v|\operatorname{Im}U_{kl}(L,v)|^2<3n_0/4\mid c\}
 \le\exp\{n_0[-(1-24/128)|u|+48\beta+2\log(128^3/b_0)]\}
 \le e^{-|u|n_0/2}.                                                        \tag{5}
$$
The last step is eventual since $|u|=32R/c_h$ and $\beta=O_\delta(\log R)$. This works for every remaining background before averaging. Global high magnetization alone would not imply saturation on this last slice.

### Transmission by the free equations, with noise

Here and in §6 take an initial spatial cube of side $s$ at a fixed time $t_0$, and write $n_0=s^3$. Let $I_j$ be the initial spatial bases enlarged by $j$ positions in both directions of each spatial axis. First go towards increasing time. At $t=t_0+j$ let $A_j$ be the sum of **squared** imaginary norms of the spatial faces and the forward temporal faces based at $(t,v)$, $v\in I_j$. For the opposite propagation, let $t=t_0-j$ and use the spatial faces there and the temporal faces based at $(t-1,v)$ instead. Thus the temporal family always points towards the next slice. Its orientation in the trace is immaterial.

For $j\ge1$ let $W_j$ be the sum of squared torques on spatial links at $(t,v)$, $v\in I_j$. At a link $q$ write the six incident trace halves as $q\cdot n_p$ with unit quaternion staples $n_p$ independent of $q$, and set $h=\sum_p n_p$, torque $|\operatorname{proj}_{q^\perp}h|$. This quantity is gauge invariant. At a free link the exact conditional density is proportional to $e^{2\beta h\cdot q}$. No tilt or held constraint touches a link to which we apply this formula.

Deterministically,
$$
 A_{j-1}\le512(A_j+W_j).                                                     \tag{6}
$$
To check this, the previous spatial face is the product of a transported new spatial face and four conjugated temporal faces up to orientations, by cancellation around a unit prism. $|\operatorname{Im}(uv)|\le|\operatorname{Im}u|+|\operatorname{Im}v|$ on unit quaternions. After squaring, each intervening temporal face is used at most four times. Write $B_{\rm int}$ for the sum of the intervening temporal squared norms with spatial bases in $I_j$ needed here, counting each face once. Including the previous temporal sum gives $A_{j-1}\le5A_j+21B_{\rm int}$. Each intervening temporal face has a distinct new spatial edge. Its imaginary norm equals the norm of its tangent staple contribution. It is bounded by the torque at this edge plus the other five imaginary norms, all in the new family. The needed positions fit $I_j$ since at worst one positive and one negative transverse step are taken, in different axes or canceling. A new face is used by at most four edges. Thus the intervening sum is at most $6(W_j+4A_j)$, giving $509A_j+126W_j$. This derivation uses the difference of the two oriented temporal forces before taking magnitudes. Small imaginary parts include plaquettes near the nonidentity center as well.

For the probability bound put $z'=2\beta |h|$ and $l'=q\cdot h/|h|$ when $h\ne0$. Since $|h|\le6$, $\beta|\operatorname{proj}_{q^\perp}h|^2/12\le z'(1-l')/2$. For the spherical density the exponential moment of the latter is at most $2^{3/2}$. Indeed in the integral with $v=1-l'$ replace $e^{-z'v}$ by $e^{-z'v/2}$ against $\sqrt{v(2-v)}$ on $[0,2]$ and substitute $v=2w$. For $h=0$ the torque vanishes. Color spatial links by direction and spatial base parity. Within each of six colors no plaquette sees two selected links. Given the complement the conditional moments multiply, including under a held exterior or the deep source. For $j\le s/4$ there are at most $24n_0$ links, so
$$
 \Pr\{W_j\ge x\}\le6\exp(30n_0-\beta x/72).                                \tag{7}
$$
This is a union over colors. It uses no independence across time.

Take
$$
 j_{\max}=\left\lfloor\frac{\log\beta}{6\log512}\right\rfloor,\qquad
 1\le j\le j_{\max}\le s/4,\qquad
 D_j=\{A_j\ge n_0/(4\cdot512^j)\}.
$$
If $A_0\ge3n_0/4$ and each $W_i<n_0/(8\cdot512^j)$ for $1\le i\le j$, then (6) forces $D_j$ since $\sum_{i=1}^j512^i<2\cdot512^j$. Thus the noise loss is at most $6j\exp(30n_0-\beta^{5/6}n_0/576)$.

### At every held contact, even one chosen at the maximizer

Use $s=L,t_0=L$, initial bases $\{0,\ldots,H\}^3$, increasing time. All tested plaquettes for $j\ge1$ are source-free and read bases at radii $L+j,L+j+1$. The torque links are free. The test at $j$ uses at most $48n_0$ faces. In (4) take $R_0=R$, inner radius $L+j+1$, outer $a-1$. The width exceeds $R/16$ eventually. Consequently for every $c$,
$$
 \begin{aligned}
 \Pr_{\rm ordinary}(D_j\mid c)
 &\le \exp(K_0R^3\beta^{2/3}+288n_0-\beta^{5/6}n_0/192),\\
 \Pr_{\rm tilt}(D_j^c\mid c)
 &\le e^{-|u|n_0/2}+6j\exp(30n_0-\beta^{5/6}n_0/576).
 \end{aligned}                                                              \tag{8}
$$
Both are at most $p_I=\exp(-\beta^{5/6}n_0/2000)$ eventually. The inequalities before this simplification are explicit onset checks. They use $R^3\le8n_0$ and $|u|/\beta^{5/6}\to\infty$. The event depends on the location and $j$, not on $c$, $y$ or the sign. One may use the last $j_{\max}$, which tends to infinity. The separate inputs at any one depth suffice. A union costs at most $j_{\max}$ times the error.

Write $I=1_{D_j}$. If (23) is attempted with the extra observation $(c,I)$, its inner density becomes
$$
 T^{I}(c,i)=T(c)\,
 \frac{\Pr_{\rm tilt}(I=i\mid c)}{\Pr_{\rm ordinary}(I=i\mid c)}.
$$
Under the ordinary reference, $T(c)\le p_I^{-1/2}$ except on mass $\sqrt{p_I}$ by normalization. Off that set and the event $I=1$, $T^{I}\le\sqrt{p_I}/(1-p_I)$. Thus no fixed lower quantile with loss $<1$ survives this lift. For the tilted maximizing and ordinary $y$ laws on $(c,I)$, even the decision alone gives affinity $\le2\sqrt{p_I}$ and both KL directions $\ge\log(1/(4p_I))$ for **all** $y$. Conditional on the true $c$, the same bound holds between the two binary kernels. In particular the chain rule subtracts at least this much hidden KL when this one bit is integrated out. This is stronger than detecting the tilt on the source cube. It does not assert smallness of $T(c)$.

## 6. P · Multiscale SDPI check in both directions

There is an obstruction to a uniform contraction argument stronger than the numerical weakness of the Haar floor. In either radial channel of §4, take any block of $j$ transitions with $1\le j\le j_{\max}$, wholly in the indicated interval. For the outward channel take the ordinary reference given $y_*$, for the inward channel the ordinary torus before selecting the starting exterior. Put
$$
 s=\lfloor R^{1/4}\rfloor,\quad n_0=s^3,\quad
 p_s=e^{-\beta^{5/6}n_0/2000},\quad
 w_s=(b_0\,32^{-3} e^{-24\beta})^{4n_0}.
$$
Here $s$ is a spatial side, distinct from an interpolation parameter. All following claims are for sufficiently late levels of §2.

Start at radius $r$ on the flat face $x_0=r$. Use a cube of $s^3$ spatial bases near $(-\lfloor r/2\rfloor,0,0)$ with sides along the positive spatial axes. It lies well inside the flat face and away from the positive-orthant source cube even at $r=L$. The input event $E$ is that the sum of squared imaginary norms of its spatial plaquettes in directions 1 and 2 (one per base) is at least $3n_0/4$. This is an invariant event on the input shell. For a lower bound put the direction-1 links at 1 and direction-2 links at $\mathbf i^{v_1}$, where $\mathbf i$ is a fixed unit imaginary quaternion. The reference plaquettes have imaginary norm 1. Caps of chord $1/32$ on these at most $4n_0$ links change each plaquette by at most $1/8$, so its squared imaginary norm is at least $49/64>3/4$. The conditional Haar floor gives input probability $\ge w_s$. In particular $-\log w_s=O((1+\beta)R^{3/4})=o_\delta(R)$. This probability cannot be deleted at the permitted exponential cost. The local links involved in this lower bound are free even under the source tilt.

Use (6)–(7) with $t_0=r$ in the outward or inward direction. Every tested torque link after the input lies strictly on the new side and is free. Given any input in $E$ the probability of failure of $D_j$ is at most $p_s$. In the reference experiment without this input restriction, apply (4) to a local cube centered at the starting patch with $R_0=4s$, inner radius $2s$, outer radius $3s$. The monitored faces fit inside, there is no source or held far boundary in this local cube, and $1\le\beta\le4s$ eventually. The reference probability of $D_j$ is at most
$$
 \exp(64K_0 s^3\beta^{2/3}+288s^3-\beta^{5/6}s^3/192)\le p_s .
$$
For the inward reference one can use the torus charge moment directly. In either case this comparison is made **before** holding the input. It is not a comparison of the constrained reference with itself.

The test $D_j$ uses the output shell and one more layer on the new side. Given the output, that continuation is common by the radial Markov property. Thus it is a randomized classifier from the output shell itself. At a terminal radius $a$ the common continuation extends by one step on the free side. For the outward channel the fixed end is still at $b$, for the inward channel the inside continuation is ordinary. One can replace the random test by whether its output-conditional probability exceeds $1/2$, doubling each error. This latter test is gauge invariant by the conditional disintegration.

Consequently the output laws from the conditional input on $E$ and the unconditional reference input have TV at least $1-2p_s$, using the randomized test. For the unrestricted KL contraction coefficient
$$
 \eta_{\rm KL}(K)=\sup_{0<D(\alpha\Vert\alpha')<\infty}
                   D(\alpha K\Vert\alpha'K)/D(\alpha\Vert\alpha')
$$
one has
$$
 \eta_{\rm KL}(K)\ge 1-\frac{h_2(p_s)}{\log 2},\qquad
 h_2(p)=-p\log p-(1-p)\log(1-p).                                             \tag{9}
$$
Indeed give these two input distributions a fair binary label. Output information is at least $\log 2-h_2(p_s)$ by conditioning on the classification error. Input information is at most $\log 2$. Both informations are averages of the two divergences to their respective mixtures, hence their ratio lower-bounds the supremum. No infinite divergence between point inputs was used. Gauge quotient shell states also admit this test.

For an input deletion of reference mass $p\le C e^{-\gamma R}$ restrict both inputs to the retained set. The reference error is at most $p_s/(1-p)$, and the other error at most $p_s$ by the uniform input test. For a deletion of entire trajectories under that same reference, use the deterministic output test defined **before** deletion. Its two errors after restriction are at most $2p_s/(1-p)$ and $2p_s/(1-p/w_s)$. If the transition is rebuilt by disintegration of the retained reference, the two input distributions are its restored input marginal and that marginal conditional on $E$. They share the new block kernel because $E$ is input-measurable. This proves the analogue of (9) with $4p_s$ eventually. It does not assert that these rebuilt blocks compose across an arbitrary global deletion. A deletion measured only in a different law need not obey this calculation.

For $O(R)$ blocks of these widths even a product of the **optimal unrestricted** KL coefficients tends to one. The bound uses a patch of subexponential probability. It is stronger than a worst-boundary example that could simply be removed. It still does not lower-bound a contraction coefficient with a prescribed denominator law or the actual ratio of contracted divergences for the two endpoint inputs of §4. The denominator in the proof was a binary mixture. In particular this is no obstruction to an estimate using the specific source vector, a substantially wider block or a different coarse state with a separately controlled information loss.

For comparison, on a macroscopic unweighted ring to which A70D15 (6) applies, normalization of the output at two inputs bounds each row below by $e^{-K_0 R^3\beta^{2/3}}$ times a fixed output row. The multiplier for the continuation at the common end cancels. This improves the coupling dependence of the elementary floor but still yields no useful cumulative discount. The short-block obstruction stops at $512^j\le\beta^{1/6}$ in this proof. Taking $j$ of order $R$ in (6) would amplify the noise beyond the measured signal.

## 7. P · Invariant information in a sparse family of plaquettes

The next argument is independent of the subring input. It uses the ordinary torus charge theorem. It gives a quantitative obstruction to an environment coupling **at $a$ itself** and separately to using too much information in the outer-ring integral at $b$.

### Two positions for the same experiment

At radius $r=a$ or $b$ use the flat negative face $v_3=-r$. Take
$$
 m'\le\lfloor R/32\rfloor^3
$$
01 plaquettes with bases on a grid of step eight in the other three coordinates in $[-\lfloor R/4\rfloor,\lfloor R/4\rfloor]$. Use $m'$ growing and eventually $\ge10^{70}$, $\beta\ge10^{100}$. The deliberately loose constants simplify tail and rounding checks. Each of their four positive link variables $X_e$ is tangent on this shell. Write
$$
 F_i=|\operatorname{Im}U_{01}(v_i)|^2,\qquad Z=(F_i)_{1\le i\le m'}.
$$
Let $Y$ be the entire exterior beyond $r$. We use two possible held variables $H_0$.

* At $r=a$ hold the exterior $y$ beyond $b$.
* At $r=b$ hold the contact $c$ at $a$, or hold nothing.

In each case take two independent full configurations under the **ordinary conditional law at the same value** of $H_0$. Average $H_0$ with its true ordinary distribution. Each replica then has the original torus law. Denote the conditional joint law of $(Z,Y)$ by $\Pi_h$ at $H_0=h$. At $r=a$ the fixed part of $Y$ agrees in both draws. At $r=b$ the fixed $c$ lies well inside, away from every varied link. Let $\Pi_h^\times$ be the law from $\Pi_h^{\otimes2}$ by swapping $Y,Y'$ only. I prove
$$
 E_{H_0}\operatorname{Aff}(\Pi_h^{\otimes2},\Pi_h^\times)
 \le e^{-10^{-64}m'},\qquad \operatorname{Aff}(P_1,P_2)=\int\sqrt{dP_1dP_2}. \tag{10}
$$
No noninvariant color on the inner side of this comparison is needed. Fixed fields throughout are actual conditioning data. I do not claim (10) pointwise in all held $h$.

### An exterior estimator and its bias

For each of the four tangent links $e=(v,d')$ of a square take the parallel exterior link one step in direction $-\hat3$. Its pin is
$$
 V_e=U_3(v-\hat3)^{-1} U_{d'}(v-\hat3) U_3(v+\hat d'-\hat3).
$$
The unique face at this selected exterior link entering the ball has trace $2 X_e\cdot V_e$. The other five incident faces are exterior. Changing variables to the pins with all other links held preserves Haar. For one square put $B$ equal to the **full log Wilson weight of the exterior faces involving its four selected links**, each face included once. The conditional density in those pins is proportional to
$$
 \exp\{B+\kappa\sum_e r_e\},\qquad r_e=X_e\cdot V_e,\quad\kappa=2\beta .
$$
There is no interaction through a face between pins belonging to different squares. We use the integration-by-parts device in [0B88CC lines 333–356](SKYDIVE_WILSON_OCCUPIED_CYCLES_AND_CONDITIONAL_ENTROPY_20261227_0B88CC.md), with a four-edge scalar and explicit control on atypical conditional environments.

For this square let $F$ denote the same squared imaginary norm as a polynomial on its four vectors, using quaternion conjugation for inverses. Index the twelve tangent axes by $i=(e,l)$, write $L_i$ for differentiation along $V_e\exp(t I_l)$ and $t_i=X_e\cdot(V_e I_l)$. Write $F_i^{(1)}, F_{ij}^{(2)}$ for the ambient first and second derivatives at the pins applied to the indicated tangent vectors with these directions frozen during evaluation. Put $\mathcal L_{ij}=(L_i L_j+L_j L_i)/2$. Define a function of the exterior
$$
 U=F(V)-\kappa^{-1}\sum_i e^{-B} L_i(e^B F_i^{(1)})
   +(2\kappa^2)^{-1}\sum_{ij}e^{-B}\mathcal L_{ij}(e^B F_{ij}^{(2)})
   +(2\kappa)^{-1}\sum_i F_{ii}^{(2)} .
$$
The outer differentiations also act on the tangent frames. This is a scalar under vertex gauges, since $F,B$ are invariant and at each pin the right frame transforms by an orthogonal matrix constant in the pin variables. All derivative indices are contracted. The pins transport into the frames of the four original endpoints.

Under the actual normalized pin law, integration by parts identifies $EU$ with
$$
 E\left[F(V)+\sum_i F_i^{(1)} t_i+\tfrac12\sum_{ij} F_{ij}^{(2)}t_it_j
       +(2\kappa)^{-1}\sum_i F_{ii}^{(2)}(1-r_{e(i)})\right].              \tag{11}
$$
Indeed the first divergence changes sign and the second does not. The symmetrized second derivative of $\sum r_e$ is $-\delta_{ij}r_{e(i)}$. The last term corrects this radial part. The expectation is conditional on **all nonpin data**, not on $Y$.

Let $Q$ sum $D_p$ for the inner face, the four crossings and the distinct exterior faces in $B$, at most 25 faces. Put $C_0=10^{12}$. Pointwise the bracket in (11) differs from $F(X)$ by at most $C_0(Q^{3/2}+Q/\beta)$, and
$$
 |\beta U|\le C_0(1+\beta Q).                                               \tag{12}
$$
Here are bounds for checking the allowances. The four pin displacements have summed squared length $\le Q$. The radial displacement at a pin is $r_e-1=-|X_e-V_e|^2/2$. The imaginary word at $V$ has norm at most $3\sqrt Q$ by telescoping from $X$. An ambient first partial has norm at most $6\sqrt Q$, and through fourth order ambient directional partials using individual unit slots are bounded by $8^4$ on the product of unit balls by expansion of the eight factors. Taylor with the sum of displacement lengths $\le2\sqrt Q$ bounds the cubic remainder. The radial terms omitted from the quadratic expression cost $O(Q^{3/2})$ using the gradient bound and the sum of radial lengths $\le Q/2$. For the differential expression $|L_iB|\le 50\beta\sqrt Q$ and $|L_i L_jB|\le50\beta$, since each differentiated trace uses its link once. Derivatives of frames through order two have norm at most one. Product rule gives, for example, $\max|L_iF_i^{(1)}|\le2\cdot8^4$, $\max|L_k F_{ij}^{(2)}|\le3\cdot8^4$ and $\max|L_kL_l F_{ij}^{(2)}|\le10\cdot8^4$. Counting 12 and 144 terms gives (12) with room, using the first derivative bound on the term multiplied by $L_iB$. These estimates are independent of the exterior charge values.

For this comparison fix
$$
 G=10^8,\quad M=10^{24},\quad \delta_0=10^{-5},\quad
 \epsilon_0=10^{-34},\qquad T_i=\operatorname{clip}_{[-M,M]}(\beta U_i).
$$
Here $U_i$ denotes the exterior function of square number $i$. A nonpin environment is good at this square if the minimum of $\beta Q$ over the four pins is at most $G$. On a good environment
$$
 |E[T_i\mid{\rm nonpins}]-\beta F_i|\le\delta_0/100.                       \tag{13}
$$
To verify this, the pin density is also proportional to $e^{-\beta Q}$. At a minimizer take four caps of radius $\beta^{-1/2}$. Each face word changes by at most $4/\sqrt\beta$, so the denominator is at least $b_0^4\beta^{-6} e^{-2G-800}$. For the numerator on $\beta Q>s$ use $e^{-s/2}e^{-\beta Q/2}$ and retain just the crossing terms in the last factor. Each resulting Haar integral is $\le10\beta^{-3/2}$ by the chord density $\le(2/\pi)r^2$ on $[0,2]$. Therefore
$$
 \Pr(\beta Q>s\mid{\rm nonpins})\le\min(1,e^{2G+1000-s/2}).
$$
For $s\ge10G$ this is at most $e^{-s/4}$. The moments of orders 1 and $3/2$ of $\beta Q$ are at most $(20G)$ and $(20G)^{3/2}$ by integration. Thus the bias before clipping is bounded by $C_0[(20G)^{3/2}/\sqrt\beta+20G/\beta]$. Clipping adds at most $C_0 E[(1+\beta Q)1_{\beta Q>M/C_0-1}]$ using (12), below $10^{-9}$ by the same tail. These bounds imply (13). The estimator is constructed without knowing the inner field. Goodness is only used for the analysis.

### Exponential error without product assumptions on the background

Each bad environment forces its realized $\beta Q>G$. The sets of at most 25 faces for the grid squares are disjoint. For any fixed $j$ of them the probability all are bad is at most $\exp((150-G/48)j)$ by `joint_moment` on the **ordinary torus**. Thus the probability that either replica has more than $\epsilon_0 m'$ bad squares is at most
$$
 2\exp\{[150-G/48+\log(e/\epsilon_0)]\lceil\epsilon_0m'\rceil\}
 \le 2 e^{-10^{-28}m'} .
$$
For the event with an integer threshold one may bound the probability of at least the ceiling. This calculation uses the average over $H_0$. No charge theorem for an arbitrary frozen exterior was substituted.

A second high-probability assertion is that at least $m'/2$ indices have $|\beta(F_i-F'_i)|\ge\delta_0$. To check it, condition on the other replica, the held data and all first-replica links except one tangent edge per tested inner square. These pivots are independent with one-link fields of norm $z'\le12\beta$. For $t$ the real coordinate of the corresponding plaquette, the marginal density is at most $100(1+z')$ in any orientation, as in C51D01 §5. For detail, the normalizer is $\ge b_0 e^{z'-1/2}(1+z')^{-3/2}$ using a cap of radius $(1+z')^{-1/2}$. With $u'=\sqrt{1-t^2}$ and $v'$ the transverse length of the unit field direction, the unnormalized density divided by $e^{z'}$ is bounded by
$$
 (2/\pi)u'\,e^{-z'(u'-v')^2/2}\min(1,(2 z'u'v')^{-1}).
$$
Integrate the transverse direction on $S^2$. For $z'\ge1$ split at $u'=1/\sqrt{z'}$ and $v'=u'/2$ to bound the expression after $2/\pi$ by $2/\sqrt{z'}$. For smaller fields use 1. This proves the stated density bound. On $|t|\ge1/2$, $\beta F_i=\beta(1-t^2)$ has derivative of absolute value at least $\beta$ on each of two branches. Hence the conditional chance of $|t|\ge1/2$ and $|\beta(F_i-F_i')|<\delta_0$ is at most $4\delta_0\cdot1300=0.052$. Hoeffding bounds the chance that more than $m'/4$ such small differences occur by $e^{-0.07m'}$. For the other branch $|t|<1/2$ forces $D_p>1$. By the same torus moment applied to the set of all tested faces the chance of more than $m'/4$ of these is at most $\exp[(6-\beta/192)m']$. This proves the assertion with the indicated losses.

Now use the antisymmetric test under exchange of exteriors
$$
 Z_{\rm test}=\sum_i\operatorname{sgn}(F_i-F'_i)(T_i-T'_i).
$$
Condition again on **all nonpins of the exterior estimator** in the two replicas, including the inner squares. The estimator blocks are independent under this conditioning. On the preceding good conditions the conditional mean is at least
$$
 m'\big[(1/2-2\epsilon_0)\delta_0-2\delta_0/100-4M\epsilon_0\big]
 \ge m'\delta_0/4.
$$
Indeed every good pair contributes $|\beta(F_i-F_i')|$ up to the two biases and each bad pair costs at most $2M$. The two preceding good conditions used here are nonpin measurable. The separate inner-pivot calculation was used to estimate their probabilities, without conditioning on its pivot values in advance. By the range $4M$ per summand the conditional error for $Z_{\rm test}\le0$ is at most $\exp(-\delta_0^2m'/(128M^2))$. Including the earlier errors it is at most $e^{-10^{-62}m'}$ after averaging $H_0$. Under the swapped distribution reverse the statistic. Splitting affinity at the decision and using Cauchy on each part, then Jensen over $H_0$, proves (10). All constants are conservative.

### Removing the second replica

For any product $A(dZ)B(dY)$ at fixed $h$,
$$
 \operatorname{Aff}(\Pi_h,A\otimes B)
 \le \operatorname{Aff}(\Pi_h^{\otimes2},\Pi_h^\times)^{1/4}
 =:s_h .                                                                    \tag{14}
$$
Take common marginal dominating measures and the Hilbert–Schmidt kernel $M_h=\sqrt{d\Pi_h/d(\lambda_Z\otimes\lambda_Y)}$. The product affinity is at most its operator norm. The fourth power is bounded by the sum of fourth powers of its singular values, equal by expanding $\operatorname{tr}[(M_h^* M_h)^2]$ to the four-factor swap affinity. In this application the joint law has a positive density against the product Haar pushforwards at every fixed supported history, since the link sets are disjoint and the original finite density is positive. Additional product singular parts give no contribution. In particular
$$
 E_{H_0}s_h\le e^{-10^{-64}m'/4}.
$$
The bound is simultaneous for **every** product, even one chosen separately at each $h$. No selection of a rare held background is needed to create the obstruction.

## 8. P · Testing the marginal KL route at the actual $3R/5$ contact

Set $\theta=10^{-66}$ so $E s_h\le e^{-25\theta m'}$. Use §7 at $r=a$, holding $h=y$. Except for $\pi$-mass $e^{-13\theta m'}$ we have $s_y\le e^{-12\theta m'}$. This price permits $m'=\lfloor R/32\rfloor^3$. Everything in this section refers to the **original** $P,Q_y$ of (1).

**A non-circular proposed upper bound.** In their respective ball laws let $J,J'$ be the environments on the two neighbors of $c$, shells $a-1$ and $a+1$. Let $\gamma_j$ denote the single-layer conditional Wilson law given $J=j$. It is common to the two experiments: all source links are farther inside and the anchor is farther outside. For any coupling $\Gamma$ of the two environment distributions $\alpha,\alpha'_y$ we have
$$
 \begin{aligned}
 D(P\Vert Q_y)&\le E_\Gamma D(\gamma_J\Vert\gamma_{J'}),\\
 D(Q_y\Vert P)&\le E_\Gamma D(\gamma_{J'}\Vert\gamma_J),\\
 \rho_y&\ge E_\Gamma\operatorname{Aff}(\gamma_J,\gamma_{J'}).
 \end{aligned}                                                              \tag{15}
$$
Lift the two laws with the common $\Gamma$, then project. For example if $B_j$ is just the log action of crossing faces dependent on the environment, put $\Delta=B_{j'}-B_j$. For $P_t\propto e^{t\Delta}\gamma_j$ the first conditional divergence is $\int_0^1(1-t)\operatorname{Var}_{P_t}\Delta\,dt$, and the reverse uses $t$. This is bounded by $(\operatorname{osc}\Delta)^2/8$. A coupling paying a bounded expected square of this oscillation or a bounded integrated variance would work. It has to correlate **physical** exterior information.

**Obstruction.** At every $y$ with the above bound on $s_y$, for any fixed probability $A$ on the invariant vector $Z$ of the contact,
$$
 E_{J'\sim\alpha'_y}\operatorname{Aff}(A,\gamma_{J'}^Z)
 \le E_{Y\mid y}\operatorname{Aff}(A,Q_y^{Z\mid Y})
 = \operatorname{Aff}(A\otimes Q_y^Y,\Pi_y)
 \le e^{-12\theta m'} .                                                      \tag{16}
$$
Here $Q_y^{Z\mid Y}$ uses the full ordinary ball extension of $Q_y$. Its law given the physical exterior $Y$ beyond $a$ depends only on shell $a+1$. Integrating the other neighbor of $J'$ produces exactly this conditional law. Concavity of affinity in the second argument gives the inequality. For the same reason one can condition on just the outer neighboring layer from the start. Equation (14) gives the last step and allows every $A$.

Take $A=\gamma_J^Z$ and integrate $J$ independently. The expected conditional **projected** affinity is $\le e^{-12\theta m'}$. Thus both averaged KL prices of independent environments in (15) are $\ge24\theta m'$ by (2) applied to the two rows, projection and Jensen. This holds uniformly in the first environment law, including the actual law with either source at its own maximizer. The lower bound is on the costs on the right of (15), not the left.

Here is a quantitative constraint on attempts to improve the coupling. The function $A(j,j')=\operatorname{Aff}(\gamma_j^Z,\gamma_{j'}^Z)$ is unchanged by independent vertex gauges of the two environments, since the contact conditional transforms covariantly and the tested scalar vector is invariant. Denote by $I_{\rm inv}$ the relative entropy of the coupling of the two gauge classes to the product of their marginals. Equivalently one may use just the random probabilities $\gamma_J^Z,\gamma_{J'}^Z$ as the two invariant observations for this lower bound. Under the independent product the probability of $A\ge e^{-6\theta m'}$ is $\le e^{-6\theta m'}$ by (16). Binary data processing gives
$$
 E_\Gamma A\le e^{-6\theta m'}+
              \frac{I_{\rm inv}+\log 2}{6\theta m'}.                       \tag{17}
$$
Indeed the entropy on a binary event of product probability $p$ and actual probability $q$ is at least $q\log(1/p)-\log2$. An infinite entropy simply gives no restriction. To achieve either averaged divergence $\le D$ in (15), Jensen requires $E_\Gamma A\ge e^{-D/2}$. Thus
$$
 I_{\rm inv}\ge6\theta m'(e^{-D/2}-e^{-6\theta m'})-\log2 .
$$
For a fixed positive affinity substitute that floor for $e^{-D/2}$. This is an area-order necessary cost in environment correlation. In particular a scheme that adds mutual information to either averaged row divergence cannot have bounded total cost. It does not prohibit using information for free in a genuine joint transport, coupling the environments with singular support or integrating them before comparison. Correlating gauge choices alone cannot repair (16). The test uses just gauge-invariant plaquettes in the actual layer, even if the two conditional laws are compared after individual gauge changes. It therefore avoids a false obstruction based only on distinguishable gauges.

**Deletion qualification.** The bound holds on the displayed ordinary typical $y$ set against every anchor. Removing another ordinary set of exteriors of mass $C e^{-\gamma R}$ leaves the intersection with at least the difference of these masses. If a method discards coupling pairs, (17) still bounds the contribution of any subset to its unnormalized affinity average. A change to conditional kernels by deleting configurations internally requires actual losses in both laws. No transfer of an ordinary deletion to the tilted branch was used here.

## 9. P · Why lifting the outer quantile can reverse the repeated-trial verdict

Now use §7 at $r=b$. Retain the same $Z$, in the **last layer of $w$**. Augment the contact observation from $c$ to $(c,Z)$. Define $\mu^+$ here as the joint ordinary $(c,Z)$ law given $y_*$, $Q_y^+$ as that law given $y$, $P^+$ as the tilted law at $y_*$, all without a charge cut. The superscript in this section means this extra observation only. The exact densities are
$$
 \frac{dP^+}{d\mu^+}=T(c),\qquad
 f_y^+(c,Z)=\frac{dQ_y^+}{d\mu^+}
  = f_y(c)\frac{d\mathcal L(Z\mid c,y)}{d\mathcal L(Z\mid c,y_*)},\qquad
 E_{\mu^+}[f_y^+\mid c]=f_y(c).                                             \tag{18}
$$
Inside and ring are separated by $c$. This is why $T$ is unchanged and $E_{P^+} f_y^+=r_y$. The ratio and the maximizer of the **partition** are exactly unchanged by the lift.

Take empty $H_0$ in (14) and use the $Z$ marginal of $\mu^+$ against the actual ordinary exterior marginal. Projection can only increase affinity, so
$$
 E_\pi\operatorname{Aff}(\mu^+,Q_y^+)\le e^{-25\theta m'} .
$$
The same statement with $P^+$ in place of $\mu^+$ holds using its own fixed $Z$ marginal. Apart from $\pi$-mass $\le2e^{-13\theta m'}$, both affinities are $\le e^{-12\theta m'}$. For these $y$,
$$
 \mu^+\{f_y^+\ge e^{-8\theta m'}\}\le e^{-8\theta m'},\qquad
 Q_y^+\{f_y^+\le e^{8\theta m'}\}\le e^{-8\theta m'}.                       \tag{19}
$$
Use Markov on the square root of the density and on its reciprocal in the other law. This rules out the fixed outer lower quantile on the lifted reference and forces both contact KL prices on the lift to be at least $24\theta m'$. Together with §5 one could retain **both** extra records and obtain simultaneous failure of the two lifted lower quantiles. The inner bit changes $T$ by the conditional binary likelihood, while the outer vector changes $f_y$ by (18). They are conditionally independent given $c$ within each endpoint law.

The first bound of (27) also fails on this lift. Define $B_R^+(\ell)$ exactly as in §3 with the enlarged contact and compare $f_y^+$ at the two enlarged draws. Whenever the ordinary draw satisfies $f_y^+>e^{8\theta m'}$, the maximizing draw succeeds with probability at most $e^{\ell-8\theta m'}$ by Markov since $E_{P^+}f_y^+=r_y\le1$. Consequently
$$
 B_R^+(\ell)\ge
 (1-2e^{-13\theta m'})(1-e^{-8\theta m'})
 (1-e^{\ell-8\theta m'})_+^R.                                              \tag{20}
$$
It tends to one for every fixed $\ell$ already with $m'=\lceil(1+\log R)/\theta\rceil$ eventually, within the grid capacity. The larger choice $m'=\lfloor R/32\rfloor^3$ gives an exponential error on the area scale. For the finite-degree comparison the positive underlying pointwise bounds survive disintegration to these finitely many observables. More explicitly, every pushed normalized measure has log ratio error at most $\varepsilon=R^{-8}$ against its exact version. Comparing the two branch densities and then their values at the two draws costs at most $4\varepsilon$ on the log contrast. Thus the lifted polynomial all-fail probability at $\ell$ is at least $e^{-(R+1)\varepsilon}B_R^+(\ell+4\varepsilon)$, with the same fixed anchor. A near-maximizer can be treated by allowing the stated $e^{2\varepsilon}$ in the mean bound. The obstruction is unrelated to truncation errors.

**Quantitative consequence even in computing the original, unlifted integrals.** Take $H_0=c$ in (14). Use the product of the law of $Z$ at $(c,y_*)$ and the ordinary conditional exterior law given $c$. Then
$$
 E_{(c,y)\ {\rm ordinary}}\operatorname{Aff}
 \big(\mathcal L(Z\mid c,y_*),\mathcal L(Z\mid c,y)\big)
 \le e^{-25\theta m'} .
$$
Except for joint ordinary mass $e^{-13\theta m'}$, the conditional affinity is $\le e^{-12\theta m'}$. For $G=f_y^+/f_y(c)$ as a random variable in the reference $Z\mid c,y_*$ at such a pair, $EG=1$, $E\sqrt G\le e^{-12\theta m'}$ and $EG^2\ge e^{24\theta m'}$ by Hölder. Each conditional KL direction costs at least $24\theta m'$. The mean of $M$ independent samples of $f_y^+$ estimating $f_y(c)$ therefore has relative variance at least $(e^{24\theta m'}-1)/M$. In fact a conditional mean of the normalized $G$ exceeds $1/2$ with probability at most $\sqrt{2M}\, e^{-12\theta m'}$ by subadditivity of the square root. This obstruction remains after everything except the sparse **invariant** record has already been integrated. It applies even at pairs where the true $f_y(c)$ is close to 1. The inner binary comparison in (8) gives an analogous obstacle for $T$. Neither step bounds the signed means after those records are integrated analytically.

## 10. The surviving signed quantity and the price of the remaining claims

Here is an alternative that does not first sample or compare the two neighboring environments. Use the full ordinary ball through $b$ at $y$ as base. Write $B_y$ for the part of the log action involving both sides of the boundary at $b$. All terms supported entirely outside cancel in the normalized row. Set
$$
 \Lambda=S+B_{y_*}-B_y,\qquad
 d\nu_t=e^{t\Lambda}d\nu_0/E_{\nu_0}e^{t\Lambda},
 \qquad M_t(c)=E_{\nu_t}[\Lambda\mid c],\quad \lambda_t=\nu_t^c.
$$
Then $\lambda_0=Q_y,\lambda_1=P$, and the score of the contact law is $M_t(c)-\lambda_t M_t$. This uses an affine interpolation of log actions, not a path on which every intermediate assignment is a Wilson exterior. Differentiation is legitimate by positivity and compactness at the current cutoff. In particular the score contains the **sum** of the projected source and the signed boundary change, with the same normalization at that parameter. One obtains
$$
 \begin{aligned}
 D(P\Vert Q_y)&=\int_0^1 ds\int_s^1 dt\ \operatorname{Cov}_{\lambda_t}(M_s,M_t),\\
 D(Q_y\Vert P)&=\int_0^1 ds\int_0^s dt\ \operatorname{Cov}_{\lambda_t}(M_s,M_t).
 \end{aligned}                                                             \tag{21}
$$
Integrate the score in $s$ first at each contact. For the forward divergence the expected integrand becomes $(\lambda_1-\lambda_s)M_s$. Differentiate the expectation of the **fixed function** $M_s$ from $t=s$ to 1. The reverse integrand is $(\lambda_s-\lambda_0)M_s$. No derivative of a changing choice of good event appears. The two triangular integrals need not have the same value.

A positive sufficient estimate would be
$$
 \int_0^1\sqrt{\operatorname{Var}_{\nu_t}(M_t(c))}\,dt\le\pi-\delta_1
 \quad\text{outside an exponentially small ordinary exterior set},          \tag{22}
$$
for fixed $0<\delta_1<\pi$. Here $\pi$ in the numerical threshold is the circle constant. The unit vectors $\sqrt{d\lambda_t/d\mu}$ have Hilbert speed half the integrand. The angle between the endpoints is at most their path length, by differentiating the arccosine of the inner product with the initial vector and using orthogonality of the velocity to the current vector. Thus $\rho_y\ge\sin(\delta_1/2)$. This is a projected-score test of the **contact**, distinct from a full-source BMO assumption or a bound on the exterior log likelihood being sought.

By (5)–(8), data processing to the inner bit alone forces the full endpoint divergences in both directions to diverge. More specifically the full path with the unprojected $\Lambda$ in place of $M_t$ has $\operatorname{Var}_{\nu_t}\Lambda\ge10^{-12}\beta\lfloor R/10\rfloor^3$ for $|t-1/2|\le1/512$, outside ordinary exterior mass $\exp(-\lfloor R/10\rfloor^3/32)$. This uses the **first ring only** in C51D01 lines 253–292. Given the entire core, $S$ is fixed and the ring has exactly the outer action interpolation there, uniformly over the core, so total variance gives the same floor. This is an earlier paper input for this supplementary check. It rules out applying the unprojected speed bound. Equations (8), (16) and (19) independently show the danger of revealing extra variables before testing entropy.

A finite upper bound on the genuine contact divergences follows from the prior subring estimate for both halves, $\max\{D(P\Vert Q_y),D(Q_y\Vert P)\}\le2K_0 R^3\beta^{2/3}$. Indeed $|\log f_y|$ has the single-ring bound by normalizing the mixed-difference comparison. For $|\log T|$, compare the source-support ball through $L$ between prescribed contacts at $a$, integrate the positive multiplier and normalize in $\mu$. Neither (21) nor (22) has been bounded at a fixed physical price by this argument.

### Integration ledger

| Requirement | Result here |
|---|---|
| C51D01 (23) at the exact layer $a$ | Open for both lower quantiles. A contact affinity or one orientation of contact KL suffices for the partition without these two separate quantiles. |
| First bound of (27) | Equivalent at the level of existence of fixed prices to U and V in §3, with truncation slack. In the presence of a fixed affinity floor only U remains. This does not assert U. |
| Common ordinary exception | If the affinity route fails on at most $p$ for each sign, take the union of the two exceptions and condition once to radius $R$, costing at most $4p$ per slot and paying $\log(2/h_0^2)$. For U and V use their respective joint and exterior exceptional masses, lifting both to the ordinary field before union. No union over a continuum of arbitrary reference tilts is needed for this endpoint test. |
| Tilted-law losses | The positive inner estimate uses its own normalized tilted kernel at every $c$. The outer and coupling statements use ordinary $y$. A separate loss under $\pi_s$ or the tilted configurations needs its own estimate. |
| Actual signed site | With $v(c)=K_{a-1,c}\psi_h(z)$ and $\bar f=E_\pi f_y$, $K_b\psi_h(z)=\mu[(v-\mu v)(f_y-\bar f)]$. The ordinary subtraction is essential. A $J R^{-5}$ bound off exponential ordinary loss would transfer to radius $R$ by the tower, losing $32\sqrt p$ off probability $\sqrt p$. No such estimate follows from (2). |
| Annulus and tower | For tuples $S=\sum_i u_i C_i$, $X=L^4\sum_i u_i\psi_{h_i}(z_i)$, $\mathcal F_j$ holds the exterior at $R+j$. The signed paper quantity is $R^{-1}\sum_{j<R}\{E[X\mid\mathcal F_j]-\log(E[e^S\mid\mathcal F_j]/E e^S)\}$ in one common ordinary law. Separation gives conditional factorization and $E e^S\le\prod_i M_{u_i}$, with one joint denominator. See C51D01 lines 451–517 for the remaining capped tail and site use. The all-label excess-variance condition additionally quantifies over every sign, radius and interpolation point on its retained set. The signed endpoint tests do not imply that pointwise statement. |

**Most useful remaining calculation.** For the partition test, attack the mixed projected covariance of (21) with $M_t$ formed by integrating **both** sides of the contact. A source-specific strong data processing inequality on a block wider than the range in §6 is also compatible with all obstructions here. For the repeated-trial route test the independent requirement U at the genuine integrated layer. The density in U is ordinary but its denominator is the ordinary core at the **sign-specific maximizing exterior**. It cannot be replaced by an arbitrary typical denominator. Do not insert the diagnostic bit or the adjacent curvature observations into that test.

## 11. S · Evidence pins

Files below are relative to `LEAN/aperanton/Aperanton/` at `23bedc242fa9d0d4daf08215fe3c60ed16716cd3`. These are source checks. Results in this paper have not been added to Lean.

| Path and lines | Role |
|---|---|
| `LatticeGaugeModel4D.lean` 334–342, 566–576, 604–611 | Fundamental representation, face word, gauge action, Wilson action and weight. |
| `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` 162–178, 456–464, 4699–4707 | `icnrCurvQuadCovDerivRem` and `canonicalReflWiredPUV`. |
| `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` 329–335, 369–381 and `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758 | `wiredExponent`, `idcRawField_loopChannel`, late centering, mix and powers. |
| `TwoLoopRescaledSchedule4D.lean` 144–153, 249–252, 439–440 and `UVCompositeOperatorLocalization4D.lean` 369–372, 501–508, 2426–2427 | Schedule, spacing, side, `ballLinkPred`, `ballCondExpect`, `uvAnnulusRadius`. |
| `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` 75–79, 109, 146–160, 440–444 | `joint_moment` on twice doubled periodic sides with nonnegative coupling at most each side. The exponent is $\beta/48$ and the log allowance per face is $(8+6\log 50)/6<6$. |
| `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` 476–482, 704–716, 766–794 | `coreBoxAt`, `boxTilt` and `JointExcessVarianceHyp`. |
| `EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean` 1326–1331, 1375–1393 | `su2_complete_of_cold_schedule_with_furtherMixing` has further premises and its own input tower. No identification of arbitrary mixed rows with these switched heads. |

Predecessor SHA-256 checks at inspection

* C51D01, particularly lines 56–101, 253–292 and 329–517, `E9B855D937B9531556E13FCEFB61BC369CE05E2121F229BC6DEBEBB7FFC9CA8A`.
* A70D15, lines 103–132, `35A445C29E9DF0800DB9E23E9B2886EBB420881AE2171C9ED22C8BD7288F6A16`.
* 0B88CC, lines 333–356, `D5453508C3E6EC372FF59E7F72E1D683E7B5DBD8204919EB5AAE0A124A58ADDE`.
* 604324, lines 30–57 and 109–125, `63380D6B47CD57CF3594E0CB16EB67568EE4F1C4A7EAFA0F1C201DBD0DB5EAEE`.

This is a local uncommitted snapshot. No shared proof inputs, caches, build slots or coordination records were changed. No mass-gap conclusion is drawn.
