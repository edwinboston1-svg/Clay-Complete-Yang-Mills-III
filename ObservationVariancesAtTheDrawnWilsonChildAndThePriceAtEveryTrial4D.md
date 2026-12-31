# Observation variances at the drawn Wilson child and the price at every trial

27 December 2026. Continue [The common raw layer §§1, 5, 8–11](TheCommonRawLayerAndTheChangeOfTheWilsonPrediction4D.md) (L) at a2bab906e1. I move the inverse trial density out of the square budget of L (13), prove a bound on its cost in ordinary probability, and remove a class of rough wall outcomes **under each actual child**. A tail for the remaining conditional variation is still needed.

## 1. The terminal observation and the site term

Use CG418 §1 and L §1 on the original radius $R$ with a fixed signed tuple. Write $X$ for its ordinary-periodic-centered **site** sum and $T=e^{S_0}$ for its one joint exponential of the box sums, including the actual factors $32R\sigma_j/c_{h_j}$ and $d_R=(\lfloor R/2\rfloor+1)^4$ on the site. Keep the prescribed $01$ head against the transported $12$ or $23$ difference. Use the ordinary stopped filtration of L §8 at fixed auxiliary seed. All raw history and earlier evidence are held. Fix one active prefix $h$ at radius $r$, before the fresh raw link in its incoming frame. The uncut Wilson density on its complement at trial $z$ is $w_z$, including all held faces. Set
$$
 a(z)=\int w_z,\quad b(z)=\int w_z T,\quad x(z)=\int w_z X,\quad
 p_z=w_z/a(z),\quad q_z=w_z T/b(z).
$$
Integrals use probability Haar in each remaining free coordinate. The two predictive densities are $a/\bar a,b/\bar b$ with bars denoting probability Haar integration in the trial. Thus
$$
 g=x/a-\bar x/\bar a,\qquad \ell=\log(b/a)-\log(\bar b/\bar a),
 \qquad G=\nabla g,\quad L_1=\nabla\ell,\quad C=G-L_1 .
$$
No likelihood change is attributed to a frame fixed by the prefix. In an incomplete record every unobserved link is integrated. Use no conditioning on later survival.

For the layer under consideration complete the observation, in the conditional integral only, down to a fixed full wall $W_s$ with $s\le r-1$, $s\ge\lfloor R/2\rfloor+3$. Use all centers at the first layer. At a later layer L §2 permits using only the pivot box after cancelling the other boxes in the two separate ratios. Denote the relevant site and tilt by $X',T'$. Use the ordinary interior predictions
$$
 m=E_P[X'\mid W_s],\qquad k=E_P[T'\mid W_s].
$$
These functions do not depend on the trial. The $s=r-1$ choice at the last layer $r=R+1$ uses $W_R$. One cannot omit the inward contact of the force from the argument. More generally $s=r-l-4$ below is valid even at that last layer. No additional physical disclosure or price is inserted in the run.

In fact every face touching the trial has its bases at radii at least $r-1$ from the pivot center, since they differ pairwise by at most one. All such faces miss the interior of every other wall by separation. Thus $F=\nabla\log w_z$ and all earlier pins are exterior or wall functions. Integrate the interior as in L §1. For any bounded such function $f$ one has
$$
 E_{p_z}fX'=E_{p_z}fm,\qquad
 E_{q_z} f=E_{p_z}[f k]/E_{p_z}k                                  \tag{1}
$$
where in the local case the second identity is for local $f$ after the exterior cancellation. This includes the full angular force, with a held deterministic term allowed. For a late layer the other site terms in $E_{p_z}X$ are constant in $z$. In the joint version $E_{p_z}k=b(z)/a(z)$ and its incoming counterpart is $\bar b/\bar a$. The local version uses precisely L §2's local masses and parent masses. The external tilt divisor cancels only against its own numerator. In local identities concerning the force and site together take $f$ local as well.

Completing the record through the indicated wall gives final ordinary site and tilt forecasts $m,k$ in the joint version. In a local calculation the external contributions are removed first. Set
$$
 I(z)=\operatorname{Var}_{p_z}m,\quad
 J(z)=\log E_{p_z}k-E_{p_z}\log k,\quad V=k/E_{p_z}k.
$$
These are the site and relative entropy potentials of L §9 for this completion, evaluated **after** the trial. The $J$ formula is the ordinary-to-tilted divergence of the observation by (1). In particular, with $S_{\rm obs}=\log k$ the observation exponential has the right ordinary forecasts on this prefix and its ancestors for the corresponding terminal observation. A change of $s$ between layers is not one martingale. The argument below makes no such summation.

The site derivative is controlled separately. Differentiating under the normalized child integral in the fixed invariant frame gives
$$
 G=E_{p_z}F(m-E_{p_z}m),\quad L_1=E_{p_z}F(V-1),\quad
 C=E_{p_z}F(m-E_{p_z}m-(V-1)).
$$
Indeed (1) handles the site flux as well as the site mass. Neither tilt entropy nor a derivative of a hidden forecast has been substituted for that flux. Using $|F|\le12\beta$ and
$(v-1)^2/(1+v)\le2(v-1-\log v)$, Cauchy gives
$E_{p_z}|V-1|\le2\sqrt{J(z)}$. Hence
$$
 |G|^2\le144\beta^2 I,\quad |L_1|^2\le576\beta^2 J,\qquad
 |C|^2=|G|^2+|L_1|^2-2G\cdot L_1
 \le\beta^2(288 I+1152 J).                                        \tag{2}
$$
These estimates allow $J=0$ with nonzero $I$. A constant observed likelihood alone gives no bound on the site response.

## 2. A cap for the conditional variations themselves

Use $\Phi(t)=t-1-\log t$ for $t>0$. Both potentials are infima of expectations of nonnegative functions on the **same raw complement**,
$$
 I(z)=\inf_c E_{p_z}(m-c)^2,\qquad
 J(z)=\inf_{\lambda>0} E_{p_z}\Phi(\lambda k).
$$
The optimizers are $E_{p_z}m,1/E_{p_z}k$ respectively, by expanding the square and by $\Phi(\lambda E_{p_z}k)\ge0$. If two physical trials are at round distance $\alpha$, six incident traces give
$$
 e^{-12\beta\alpha}\le w_z/w_{z'}\le e^{12\beta\alpha},\qquad
 e^{-24\beta\alpha}\le p_z/p_{z'}\le e^{24\beta\alpha}.
$$
For the deterministic $w=(r-R)/R$ put $D(z)=w^2 I(z)+wJ(z)$, and let $D^*(z)$ be its maximum over the entire sign family at this parent. Thus
$$
 D^*(z)\le e^{24\beta\alpha}D^*(z').
$$
This includes zero potentials. The maximum can also include sign-dependent prices with the same fixed positive thresholds. The actual raw prefix and fresh-link choice here are common to the signs. For different sign-dependent stopping times use the full compatible raw order and flag each still active sign predictably.

At threshold $b_r>0$ a violation $\sup_z D^*(z)>2b_r$ forces $D^*>b_r$ on the cap of radius $1/(48\beta)$ about a violating argument. The ordinary predictive density is at least $e^{-24\beta}$ at every argument by the full six-trace range and its normalizer. With $c=8/(3\pi^3)$ that cap has conditional ordinary probability at least
$$
 \kappa=c(48\beta)^{-3}e^{-24\beta}.                               \tag{3}
$$
Use the actual first incoming violation. Its time is predictable since the suprema of the continuous integrals are measurable by a countable dense set. On its disjoint pieces condition on this parent and use (3) at the actual next draw $Z_i$. Summing and integrating over the seed gives
$$
 P\{\exists i:\sup_z D_i^*(z)>2b_{r_i}\}
 \le\kappa^{-1}P\{\exists i:D_i^*(Z_i)>b_{r_i}\}.                  \tag{4}
$$
There is **one** ordinary event. No pivot count, sign count or conditional tilted transfer enters this conversion. It is a conversion for all-trial variations from sampled variations. It is not an exchange between a trial supremum and an integral of a signed square.

## 3. A uniform child estimate for the rough sector

Use $l\ge2$ of [First crossings §3](FirstCrossingsAndRoughPartsOfAJointWilsonPrediction4D.md) (F) at threshold one. Put $s=r-l-4$ in §1. On each required single wall use **all** faces whose links it contains. Use F's graph with $J_0=6(4l+9)^4$. A bad wall has at least $\lceil R^{3-1/32}\rceil$ rough faces, or a connected set of size at least $\lceil g_0 R/\log R\rceil$ with rough fraction at least a fixed $\rho>0$. Use their union $B$ across all required walls. Uniformly over actual parents, physical trials and signs, eventually
$$
 \max(p_z(B),q_z(B))\le \epsilon
 = n\left(e^{-\lceil R^{3-1/32}\rceil\log R/(160J_0)}
                +e^{-\rho g_0 R/(100J_0)}\right).                 \tag{5}
$$
Here is the conditional check. Each tested radius-$l$ ball misses every pin and the trial by the radial clearance and center separation, and misses both core stencils eventually. Use the free BallLink coordinates and condition on the entire complement as in F §3. In the ordinary law the multiplier is one and in the tilted law it is the entire positive $T$, constant on this fiber. The full held factors and the divisors $a(z), b(z)$ cancel **inside their own conditional integrals**. Thus root 2927 applies separately under each child. Any earlier selected faces at graph distance greater than one read no link of this ball. Successive conditioning bounds the joint rough probability on $k$ independent vertices by $(C_1 e^{-\beta/4})^k\le R^{-k/24}$ on the specified two-loop schedule. The wall has $O(R^3)$ candidates. Greedy deletion yields an independent subset of at least the marked count divided by $J_0$. The binomial bound and the spanning tree traversal count of F §3 therefore give (5). No unconditioned tilted mass was used. The calculation is uniform even when the argument is chosen by a test.

Let $I_g,J_g$ be the two potentials computed under $p_z$ restricted and renormalized on $B^c$. In particular $J_g=\log E_{p_z|B^c}k-E_{p_z|B^c}\log k$ uses the new divisor. With $A_X=32d_R\sum_j|u_{Rj}|$ and $L_*=48n\beta[(2s+1)^4-(2s-3)^4]$ one has
$$
 I\le I_g+\epsilon A_X^2,\qquad J\le J_g+(2+L_*)\epsilon .          \tag{6}
$$
For $I$ evaluate at the good conditional mean. For $J$ write $p_g=p_z(B^c)$ and $q_g=q_z(B^c)$. In the local case take $B$ only on the pivot box. Then (1) gives $E_{p_z|B^c}k/E_{p_z}k=q_g/p_g$. The log difference costs at most $-\log q_g\le 2\epsilon$ for $\epsilon\le1/2$, and the change in the mean log costs at most $\epsilon\,\operatorname{osc}\log k\le\epsilon L_*$ by the face count in L §7. The good force is never differentiated. All force estimates continue to use the **original** laws in (1)–(2).

## 4. The numerical test and its remaining cost

Take $R\ge3$, $a_*=\min(1,\sqrt{C_{\rm tar}})$ and
$$
 \theta_{2R}=\theta_{R+1}=1/4,\quad
 \theta_r=1/[2(R-2)]\quad(R+2\le r\le2R-1),\qquad
 b_r=\frac{a_*^2\theta_r}{2^{32}\beta^2 R^3}.
$$
For the single middle layer when $R=3$ this assigns $1/2$, as required. Equation (6) adds at most $(A_X^2+2+L_*)\epsilon\le b_r/2$ eventually for every pivot. The decay needed here is only against polynomial factors for fixed list. No rough outcome is charged as an ordinary failure. Let
$$
 E_g=\{\exists i,\sigma:\ w_i^2 I_{g,i}^\sigma(Z_i)
                         +w_i J_{g,i}^\sigma(Z_i)> b_{r_i}/2\}.
$$
It follows from (4) that the exceptional probability is at most $\kappa^{-1}P(E_g)$. The exact missing physical estimate for this route is
$$
 P(E_g)\le C_{n,h,\delta}\,c(48\beta)^{-3}
                              e^{-24\beta-\gamma R}.              \tag{7}
$$
For example a proved bound with any strictly higher fixed exponential rate absorbs this polynomial cost. Merely assuming the same exponential rate with no polynomial gain does not give that inference. This uses one placement, fixed leading constants and rate before the ordered repeated tuple, and eventual onset allowed to depend on the tuple.

Outside the event on the left of (4), the **independent suprema of the completed vector norms** in (2) give
$$
 w_i U_{L,i}^2\le1152\beta^2 b_{r_i},\qquad
 w_i^2 U_{C,i}^2\le2304\beta^2 b_{r_i},
$$
using $w_i^2\le w_i$. There are at most $2304nR^3$ fresh raw links at each layer by L §6. Therefore
$$
 \mathcal N_R^2\le\frac{2304\cdot3456}{2^{32}}a_*^2 n
                         < a_*^2 n/64 .                           \tag{8}
$$
In particular the last-layer budget on the drawn child in (7) permits $I_g$ of order $a_*^2/(\beta^2 R)$ if $J_g=0$, and $J_g$ of order $a_*^2/(\beta^2 R^2)$ if $I_g=0$. The factor $e^{24\beta}$ is absent from (8).

For the original polynomial test take its exact denominator
$Z_\phi=\int\phi^2\widetilde H^2 dz$, $\widetilde H=\tilde a^2\tilde b$. Write $e_G=\widetilde J_G/\widetilde H-G$, $e_L=\widetilde J_L/\widetilde H-L_1$ at the same trial. If $Z_\phi>0$, integrate the two expressions
$$
 |L_1|^2+2L_1\cdot e_L+|e_L|^2,\qquad
 |G|^2+|L_1|^2-2G\cdot L_1+2C\cdot(e_G-e_L)
                 +|e_G|^2+|e_L|^2-2e_G\cdot e_L
$$
against $\phi^2\widetilde H^2 dz/Z_\phi$. In particular the cross term of the polynomial vectors is $-2\int\phi^2\widetilde J_G\cdot\widetilde J_L\,dz$ before division. The two CG418 (13) errors and Minkowski give the two (51) prices $U_{L,i}+R^{-16},U_{C,i}+R^{-16}$. A null square needs zero. Thus $\mathcal T/\sqrt n\le a_*/8+48\sqrt2 R^{-14}$. Add L §3's error for the corrected $\mathcal P/\sqrt n$ and L §4's separate four retention logs, ordinary site restrictions, lower charge failure and moving price for the original radius. Large cubes allow the original rate. No new heat integration is involved.

The present unconditional bounds are $I_g\le A_X^2/4$ and $J_g\le L_*$. The paid rough contribution in (6) does not control the variation within the regular wall. In particular (7) has not been obtained. This is a finite paper calculation, neither a registered Lean proof of the new estimates nor a physical proof of (51).
