# One boundary sphere for the six Wilson detours

27 December 2026. Continue [Drawn child](ObservationVariancesAtTheDrawnWilsonChildAndThePriceAtEveryTrial4D.md) (D) at d30cfc650b and [Common raw layer](TheCommonRawLayerAndTheChangeOfTheWilsonPrediction4D.md) (L). Here the actual site, likelihood and signed current at every argument use **three measures on one sphere**, with no polynomial truncation. This removes all scalar differences invisible to the full family of angular masses. The variances seen on that sphere can be smaller than D's interior observation costs. The necessary tail estimate for the resulting sufficient condition remains open.

## 1. Sweeping the detour sum to its boundary

At the actual prefix take the fresh link in the given frame. Use the ordinary Wilson density with all six incident faces factored out. Call the remaining finite positive density $c(u)$ against probability Haar in the unobserved complement, retaining constants common to all trial values. With $\lambda=2\beta$ and $z\in S^3$ the raw argument, the exact weight is
$$
 w_z(u)=c(u)\exp(\lambda z\cdot d(u)),\qquad
 d=\sum_{p\ni e}s_p\in\mathbb R^4,\quad |d|\le6 .
$$
The defining character is twice the quaternion real part. Cyclicity and inversion put a forward or reversed occurrence of the link in the indicated form. This keeps the vector of every held detour too. An isometric change of trial frame transports the representation and all tangent directions together.

Let $\Sigma=\{y:|y|=6\}$. For each $|x|\le6$ there is a positive subprobability kernel $B_x$ supported on $\Sigma$ such that
$$
 \int e^{\lambda z\cdot y} B_x(dy)=e^{\lambda z\cdot x}
 \qquad\text{for every }|z|=1.                                  \tag{1}
$$
Use independent uniform $S^3$ vectors $u_i$ in this proof only. Start $x_0=x$, $r_i=(6-|x_i|)/2$ and $x_{i+1}=x_i+r_i u_i$. All $x_i$ remain in the closed ball. They form a bounded vector martingale and $E|x_{i+1}|^2=E|x_i|^2+E r_i^2$. Hence $x_i$ converges almost surely, $\sum r_i^2<\infty$ almost surely, and $|x_\infty|=6$. For any unit $z$ set $A(r)=E\exp(\lambda r z\cdot u_0)\ge1$, independent of $z$ by rotation invariance. Then
$$
 W_k=\prod_{i<k}A(r_i)^{-1},\qquad
 W_k e^{\lambda z\cdot x_k}
$$
are respectively a decreasing weight and a bounded martingale. Take $B_x(f)=E[W_\infty f(x_\infty)]$ and use bounded convergence. Choose a fixed boundary vector on the null set where the limit fails. This construction is Borel in the start since every finite update is continuous and the convergence set is Borel. If $|x|=6$ the measure is $\delta_x$. This is a positive kernel construction, not an interchange of individual SU(2) links. In particular $x_i$ need not be a group element.

The measure in (1) is **unique** even among finite signed measures on $\Sigma$. For a difference $\nu$ with zero transform, integrate that transform at $z=y'/6$ against $\nu(dy')$. Uniform absolute convergence gives
$$
 0=\sum_{j=0}^\infty \frac{(\lambda/6)^j}{j!}
           \left\|\int y^{\otimes j}\nu(dy)\right\|^2.
$$
Since $\beta>0$ all moments vanish. Polynomials are uniformly dense on this compact sphere. Thus $\nu=0$. The same argument applies to any two finite signed distributions of detour sums after applying $B$. Equal angular masses for every physical argument are equivalent to equality of their swept measures. No independently variable trial occurs in the comparison. The extra integration above proves injectivity of a deterministic transform only.

## 2. Both physical laws and all three fluxes

Keep the full simultaneous tilt $T$ and the separate site $X$ from D §1, with both head choices, all repetitions, $d_R=(\lfloor R/2\rfloor+1)^4$, the original $32R\sigma_j/c_{h_j}$ and ordinary periodic centering. Define finite measures on $\Sigma$ by
$$
 \mu_f(dy)=\int c(u) f(u) B_{d(u)}(dy)\,du,\qquad f=1,X,T .
$$
Their angular transforms are exactly $a,x,b$ of D §1. In particular $a,b$ are separately positive. If $A_6=\int e^{\lambda z\cdot y}\,dz$ for any $y\in\Sigma$, rotational invariance gives
$$
 \bar a=A_6\mu_1(\Sigma),\qquad \bar x=A_6\mu_X(\Sigma),\qquad
 \bar b=A_6\mu_T(\Sigma).
$$
This yields $g=x/a-\bar x/\bar a$ and $\ell=\log[(b/a)/(\bar b/\bar a)]$ with their actual parent divisors. Nothing in (1) changes either fresh-link probability.

At fixed $z$ the auxiliary transition from the hidden complement is
$$
 K_z(u,dy)=e^{\lambda z\cdot(y-d(u))}B_{d(u)}(dy).
$$
Its mass is one **for every completion and every trial**. Augment $p_z=w_z/a$ and $q_z=w_zT/b$ separately by this same transition. The two marginal laws on $u$ are still precisely $p_z,q_z$. The two marginal laws on $\Sigma$ are
$$
 P_z(dy)=e^{\lambda z\cdot y}\mu_1(dy)/a(z),\qquad
 Q_z(dy)=e^{\lambda z\cdot y}\mu_T(dy)/b(z).
$$
In particular, with $M=d\mu_X/d\mu_1$ and $K=d\mu_T/d\mu_1$,
$E_{P_z}M=x/a$ and $dQ_z/dP_z=K/E_{P_z}K$, where $E_{P_z}K=b/a$. The functions $M,K$ are independent of the trial. The joint density on $(u,y)$ has a common factor $e^{\lambda z\cdot y}$, so the conditional ordinary law of $u$ given $y$ is independent of $z$ as well. All Radon–Nikodym derivatives here are bounded for a fixed finite volume, with $K$ bounded away from zero. There is no required uniform lower bound on the bulk tilt.

For the orthonormal trial tangents $w_i(z)$ let $F^Y_i=\lambda w_i(z)\cdot y$. Differentiating (1) along a great circle proves $E_{K_z(u)}F^Y_i=\lambda w_i(z)\cdot d(u)$, the actual angular score at that completion. This identity uses the derivative of the full transform. Merely treating the auxiliary transition as trial-independent would be incorrect. In particular each mass and each of its three fluxes agrees. Write $G=\nabla g$, $L_1=\nabla\ell$ and $C=G-L_1$. Then exactly
$$
 G=E_{P_z}F^Y(M-E_{P_z}M),\qquad
 L_1=E_{P_z}F^Y(K/E_{P_z}K-1),\qquad
 C=E_{P_z}F^Y(M-E_{P_z}M-K/E_{P_z}K+1).                          \tag{2}
$$
All the hidden variables, including incomplete detours and the auxiliary randomization, are integrated. The process is the original reveal process. No choice of $y$ or inner wall outcome is appended to the incoming history.

For example, if the ordinary site prediction is constant on the trial sphere, $x/a=c_X$, uniqueness gives $\mu_X=c_X\mu_1$ and $M=c_X$ almost everywhere. The analogous result holds for the positive tilt. Any part of the hidden scalar with identically zero angular mass is thus removed exactly, at all degrees and in both signed terms. There can still be nonconstant $M$ with constant $K$. Even fixing both tilted and ordinary trial marginals does not bound that site variation.

## 3. The second moment is different

Take unit $v\perp z$. Twice differentiate (1) along $z\cos t+v\sin t$ at zero. The normal acceleration is $-z$, so
$$
 \operatorname{Var}_{K_z(u)}(\lambda v\cdot Y)
       =\lambda(E_{K_z(u)}[z\cdot Y]-z\cdot d(u))=:b_z(u).
$$
Polarization gives conditional covariance $b_z(u)$ times the three-dimensional identity. Thus $0\le b_z(u)\le12\lambda=24\beta$. For either original child law $\nu=p_z,q_z$, total covariance gives
$$
 \operatorname{Cov}_{\nu K_z}(F^Y,F^Y)
   =\operatorname{Cov}_\nu(F,F)+E_\nu b_z\,{\rm Id}_3.             \tag{3}
$$
At $d=0$ the added variance is strictly positive, since $B_0$ is a nonzero multiple of uniform surface probability by (1) and uniqueness under rotations. The force in (2) is averaged before squaring. I use $|F^Y|\le12\beta$ below, which already includes (3). There is no second-moment equality in this argument.

A second construction gives the same kernel. In scaled coordinates start standard four-dimensional Brownian motion at $\lambda x$, stop at the first exit from the ball of radius $6\lambda$, and multiply by $e^{-\tau/2}$. The stopped exponential $\exp(z\cdot B_{t\wedge\tau}-(t\wedge\tau)/2)$ is bounded by $e^{6\lambda}$, using $|z|=1$. Its mean is $e^{\lambda z\cdot x}$. The exit time is finite almost surely by boundedness of the domain, for example by a geometric bound from independent unit-time increments. Take the limit and use the exit point divided by $\lambda$. By uniqueness the weighted exit measure is exactly $B_x$. The elementary construction in §1 needs no Brownian input.

## 4. Conditional projection, contact layers and rough walls

Write
$$
 I_Y(z)=\operatorname{Var}_{P_z} M,\qquad
 J_Y(z)=\log E_{P_z} K-E_{P_z}\log K .
$$
For comparison take $s=r-l-4$ in D §3, with $l$ the fixed radius of root 2927 for deficit one. Use the full joint wall $W_s$, including at the first layer. Write $m,k$ for the ordinary predictions of the full $X,T$ there. The actual detour vector reads only exterior and wall links, including at $r=R+1$. Each face reads bases at pairwise maximum torus distance at most one. The same separation holds for the auxiliary transition, which depends only on $d,z$. Consequently
$$
 M=E_{p_z K_z}[m\mid Y],\qquad K=E_{p_z K_z}[k\mid Y].
$$
To prove these identities test against any bounded function of $Y$, integrate the transition and then the interior in the original pinning. Conditional Jensen for the square and for $-\log$ gives $I_Y\le I$, $J_Y\le J$ of D for that joint wall. The argument works for **every** separating $s$ between the core and the detours. For two such walls the inner prediction forecasts to the outer one under the same ordinary child by face separation, so the two upper bounds can only decrease as the wall is moved outward. One cannot add the improvements at different radii as independent savings.

At a later layer the full completed wall outside the pivot box gives L §2's factorization. In that product the conditional expectation of the other site terms given $Y$ is constant and that of the other tilt factors is a positive constant multiplier. Thus only the local site and normalized local tilt occur in $I_Y,J_Y$. This proof of the localization does not apply to an incomplete first layer.

For $B$ the rough event on the joint wall specified in D §3, with $p_z(B),q_z(B)\le\epsilon$ there, let $I_{Y,g},J_{Y,g}$ use the same conditional projection after restricting to $B^c$ under each child, with both resulting divisors. Explicitly start from $\mu_{f,g}$ with $1_{B^c}$ inserted in the complement integral. Its two masses at $z$ are $a(z)p_z(B^c),b(z)q_z(B^c)$. Since $B$ reads no fresh link, the resulting $M_g,K_g$ are still fixed as $z$ varies. The case of zero mass of $B$ needs no correction. Otherwise
$$
 I_Y\le I_{Y,g}+2\epsilon A_X^2,\qquad
 J_Y\le J_{Y,g}+\epsilon(2+L_*),\qquad
 L_*=48n\beta[(2s+1)^4-(2s-3)^4].                              \tag{4}
$$
For the first inequality refine the prediction by $(Y,1_B)$. The contributions from the within-sector variance on $B$ and the between-sector variance are each at most $\epsilon A_X^2$, since the range of the original site is at most $A_X$. For the second, refinement can only increase the relative entropy. Put $p_g=p_z(B^c),q_g=q_z(B^c)$. On $B^c$ the refined divergence contributes $p_g[J_{Y,g}+\log(p_g/q_g)]\le J_{Y,g}+2\epsilon$. On $B$ the full joint density ratio of tilted to ordinary observations is the conditional expectation of $k/E_{p_z}k$ given $(Y,1_B)$, between $e^{-L_*}$ and $e^{L_*}$ by L §11. This bounds the remaining contribution by $\epsilon L_*$. No comparison is taken between unnormalized child masses alone.

For clarity, the free balls for (4) stay clear of the pins and trial by $r-s=l+4$ and of all core stencils by $s\ge R+1-l-4$. Conditioning on the complement of each ball makes $T$ fixed. The estimate of root 2927 applies in both normalized conditional laws. The count in D (5) gives, for $J_0=6(4l+9)^4$,
$$
 \epsilon=n[\exp(-\lceil R^{3-1/32}\rceil\log R/(160J_0))
                   +\exp(-\rho g_0 R/(100J_0))].
$$
The bounds are uniform at every admissible prefix and trial. Equations (2) and (3) always refer to the original uncut child. No differentiation through a rough restriction is used.

An exact zero case is worth recording. Form the graph of held raw links at this prefix, including the ones determined by earlier solves, with both incidence endpoints and isolated vertices. Suppose the pivot endpoints are in different components and on one of them every held loop has central holonomy. Propagate an arbitrary gauge rotation at its pivot endpoint along the held edges by conjugation, taking the identity on the other components. Central loop holonomy makes this well defined. It preserves all held links, acts transitively on the trial link and preserves product Haar on every unheld complement coordinate. Every plaquette trace, each transported scalar head and its fixed centering are preserved. Thus all three angular masses are constant and the two projected costs vanish by uniqueness. A tree component qualifies. This argument does not cover a connected pair of endpoints or a component carrying noncentral loops in general.

## 5. Predictable selection with no sign charge

Take a fixed auxiliary seed first. Enumerate the full compatible raw disclosure order, including path, tree and intermediate data, by $1,\ldots,N_*$. Let $\mathcal H_{i-1}$ be the ordinary sigma field of all earlier disclosures. The next active raw link, frame and radius are fixed by this past. An inactive step contributes zero. Pad after the stop. For sign-dependent predictable stops in the same order one may continue the uncut order for the other signs and use the finite $\mathcal H_{i-1}$-measurable active subset $\mathcal S_i$. The construction requires a common next raw coordinate for the active signs. It does not compare separately run sign-dependent reveal orders.

Let $w_i=(r_i-R)/R$ and $D_i^\sigma(z)=w_i^2 I_Y^\sigma(z)+w_i J_Y^\sigma(z)$. Define $D_i^*(z)$ as the maximum over $\mathcal S_i$ with value zero for the empty set. Here are explicit measurability details which avoid choosing conditional densities jointly at uncountably many trials. For the countable set $\mathcal A$ of rational polynomials on $\Sigma$,
$$
 I_Y=\sup_{f\in\mathcal A}
       [2E_{p_z K_z} X f(Y)-E_{P_z} f(Y)^2]-(E_{p_z}X)^2,
 \qquad
 J_Y=\sup_{f\in\mathcal A}
       [E_{P_z}f-\log E_{Q_z}e^f] .
$$
For $I_Y$ complete the square and use polynomial density in $L^2(P_z)$. For $J_Y$ Jensen gives the upper bound and the bounded optimizer is $\log(dP_z/dQ_z)$. Approximate this bounded function in $L^1(P_z+Q_z)$ by continuous functions clipped to its range and then uniformly by rational polynomials. Their exponentials converge in $L^1$ by uniform boundedness. This proves the second identity. All integrals in the suprema are measurable in the pins and argument by the Borel construction in §1, positivity of the normalizers, and integration with fixed reference measures. There are only finitely many masks. The same proof with a good-sector indicator gives measurability of the restricted costs.

For each fixed incoming history the functions $M,K$ may be fixed for all trial arguments since $P_z$ is equivalent to $\mu_1$. Use
$$
 I_Y(z)=\inf_c E_{P_z}(M-c)^2,\qquad
 J_Y(z)=\inf_{\lambda'>0} E_{P_z}[\lambda' K-1-\log(\lambda' K)] .
$$
Both infima are of nonnegative integrals. At angular distance $\alpha$ the factor $e^{\lambda z\cdot y}$ changes by at most $e^{12\beta\alpha}$ in either direction, as does its normalization. This proves
$D_i^*(z)\le e^{24\beta\alpha}D_i^*(z')$ in both directions, including at zeros. In particular $D_i^*$ is continuous.

Fix deterministic $b_r>0$. The first index $T_*$ such that $\sup_z D_i^*(z)>2b_{r_i}$ is predictable. Indeed use an enumerated countable dense set of unit quaternions, for example nonzero rational four-vectors divided by their norms. Test the strict inequality at those points. At a violation select the least successful index in this enumeration and then the lexicographically first active sign satisfying it. The selected point $z_*$ and sign are $\mathcal H_{i-1}$-measurable on $T_*=i$, by countable comparisons. No supremum over hidden completions is used. Throughout the cap of radius $1/(48\beta)$ about $z_*$ this selected sign gives $D_i^\sigma>b_{r_i}$ since $e^{1/2}<2$.

The conditional law of the fresh **physical** argument $Z_i$ against probability Haar is $a(z)/\bar a$ by the raw cylinder calculation of [root 3028](Aperanton/TheStoppedOrdinaryWilsonForecastOnActualRawRecords4D.lean), or directly by integrating the unrevealed coordinates at the specified mask. Conditioning further on the above selection changes nothing. The selection is a function of that same past. Six traces give $a(z)/\bar a\ge e^{-24\beta}$ and the cap Haar mass is at least $c(48\beta)^{-3}$, $c=8/(3\pi^3)$. Thus
$$
 \kappa P(T_*=i)\le P(T_*=i,\ D_i^*(Z_i)>b_{r_i}),
 \qquad \kappa=c(48\beta)^{-3} e^{-24\beta}.                       \tag{5}
$$
Sum over disjoint first indices and integrate the independent seed. There is no sum over signs on either side. This proof also applies verbatim to the unprojected costs of D, using its two nonnegative infima. An ordinary-law guarantee only for an individually fixed sign at a fixed nonrandom step would not establish the right side of this comparison.

## 6. The cost at both original squares

Set $a_*=\min(1,\sqrt{C_{\rm tar}})$, $\theta_{2R}=\theta_{R+1}=1/4$ and $\theta_r=1/[2(R-2)]$ elsewhere for $R\ge3$. Put $b_r=a_*^2\theta_r/(2^{32}\beta^2 R^3)$. By (4) the change in $D_i^\sigma$ from above is at most $\epsilon(2A_X^2+2+L_*)\le b_{r_i}/2$ eventually. Define the one ordinary event
$$
 E_Y=\{\exists i,\ \sigma\in\mathcal S_i:
   w_i^2 I_{Y,g}^\sigma(Z_i)+w_i J_{Y,g}^\sigma(Z_i)>b_{r_i}/2\}.
$$
Equation (5) prices the all-trial failure by $\kappa^{-1}P(E_Y)$. At
$\beta=c_1\log R+(51c_1/121)\log\log R+O_\delta(1)$,
$c_1=11/(6\pi^2)$, this factor is
$$
 \Theta_\delta\big(R^{44/\pi^2}(\log R)^{3+1224c_1/121}\big).
$$
For the original exponent at one placement the unproved sufficient estimate is
$$
 P(E_Y)\le C_{n,h,\delta}\,c(48\beta)^{-3}e^{-24\beta-\gamma R}.     \tag{6}
$$
A rate strictly above $\gamma$ absorbs the polynomial factor eventually for each fixed list. There is no $n\log2$ in this conversion. The factor $n$ in the rough-wall count is absorbed at the onset, and the head constants, rate, physical range and budget precede the ordered list. No ordinary charge failure has been used here.

Outside $\{T_*<\infty\}$, Cauchy in (2) and $E_{P_z}|K/E_{P_z}K-1|\le 2\sqrt{J_Y}$ give
$$
 |G|^2\le144\beta^2 I_Y,\quad |L_1|^2\le576\beta^2J_Y,\quad
 |C|^2=|G|^2+|L_1|^2-2G\cdot L_1\le288\beta^2 I_Y+1152\beta^2J_Y .
$$
Consequently $w_i U_{L,i}^2\le1152\beta^2 b_{r_i}$ and $w_i^2 U_{C,i}^2\le2304\beta^2 b_{r_i}$ for the **separate** suprema of the completed angular vectors, since $w_i\le1$. The raw-link bound of $2304nR^3$ per layer and $\sum\theta_r=1$ give $\mathcal N_R^2\le2304\cdot3456\,a_*^2 n/2^{32}\le a_*^2n/64$.

Use the original CG418 (13)–(14) trial numerators and denominator $\widetilde H=\tilde a^2\tilde b$, with no replacement by an auxiliary sphere density. For every permitted $\phi$ at its original pivot the inequalities on this same event are
$$
\begin{split}
 \int\phi^2|\widetilde J_L|^2dz
 &\le (U_{L,i}+R^{-16})^2\int\phi^2\widetilde H^2dz,\\
 \int\phi^2\big(|\widetilde J_G|^2+|\widetilde J_L|^2
                    -2\widetilde J_G\cdot\widetilde J_L\big)dz
 &\le (U_{C,i}+R^{-16})^2\int\phi^2\widetilde H^2dz .
\end{split}
$$
This is Minkowski with the two original vector errors, retaining the linear, quadratic and mixed error terms as expanded in D §4. A null square vanishes. Summing the two squared prices with the two prescribed weights costs at most $(a_*/8+48\sqrt2 R^{-14})^2 n$. For $\mathcal P$ add L §3's correction in square-root units. Restore cuts only after the uncut calculation, with the four log retentions, the two ordinary restricted site ratios, the one lower charge failure and motion cost of L §4. The large cubes permit the specified rate.

The projected regular cost above is no larger than that of D §4 on the same restricted joint wall by conditional Jensen. Equality of angular masses removes the exact null signals, but no estimate in this argument supplies (6) for small nonzero signals. In particular neither the auxiliary sphere nor its second moment proves an exponential tail for a site or density prediction. This is a finite paper result. The new kernel and its quantitative consequences have not been registered as a Lean root.
