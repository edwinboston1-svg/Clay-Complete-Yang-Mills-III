# Two integrations by parts for the ordinary Wilson electric–magnetic site

27 December 2026. Paper proof for both F112 and F123. Use [N, narrow rectangles](WilsonElectricMagneticSiteAndNarrowRectangles4D.md) and [E, normalized contact laws](ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md) at `34af929792045badd73e408e0a35fc22c7490bbe`. The only probabilistic estimates on the interacting field used below are N (6) and N (15). They concern the ordinary finite periodic Wilson probability, including its spatial action and partition function. There is no Gaussian assumption on a Wilson field. All coordinate derivatives use Haar integration on the original links.

## 1. Estimate and conventions

On the periodic $N^4$ torus of unit quaternion links take density proportional to $\exp(2\beta\sum_p\operatorname{Re}U_p)$ relative to product probability Haar. The letter $\mathbf E$ denotes this normalized law. Let $4\mid N$, $\beta\ge2$, $N\ge100(1+\beta)^2$, $2\le p\le\beta$. Set
$$
 u=\sqrt{p/\beta},\qquad b=\lceil u^{-1/2}\rceil,\qquad L=\log(2b).
$$
Use the exterior $\mathcal E$ of the cube of periodic sup radius $r\ge 1000 b$ about the base, with links classified by their positive bases. Write $\Pi Z=\mathbf E[Z\mid\mathcal E]$. Translate the base to 0. With increasing oriented plaquettes, $(k,l)=(1,2)$ or $(2,3)$, let
$$
 E_h=8\operatorname{Im}U_{01}(0)\cdot
 \operatorname{Im}\big[U_0(0)U_{kl}(\hat0)U_0(0)^{-1}-U_{kl}(0)\big],
 \qquad \psi_h=E_h-\mathbf E E_h .
$$
There is an absolute $C$ such that
$$
 \boxed{\quad \|\Pi\psi_h\|_p\le
 C(p/\beta)^{7/4}\log^3(2\beta/p).\quad}                                 \tag{1}
$$
This improves N (23) in its small-$p/\beta$ range. In particular the ordinary projected variance is at most $C\beta^{-7/2}\log^6\beta$. Every coarser record of that exterior with conditionally independent readout noise inherits (1) by conditional Jensen, including predictable stopping of such a record. At a retained event of probability $q>0$ measurable in the original exterior, the norm of the same projection under the retained law is at most $q^{-1/p}$ times the bound. Keep the original centering. The proof gives no pointwise-in-history estimate. The occurrence of $p$ below as a coefficient comes from $\beta u^2=p$.

We may take $u$ smaller than an absolute constant throughout. Otherwise $|\psi_h|\le32$ proves (1) upon changing $C$. Use a lifted patch of the infinite lattice. For clarity, $\|Z\|_{jp}$ below is always the ordinary Wilson norm for fixed auxiliary choices. We only use fixed multiples $j$ of the moment order and constants may depend on that fixed multiplier. An average over path shifts is taken **outside** the norm. The symbols $C$ in estimates can increase by absolute factors.

## 2. Compact cochains with small tails

Use the exterior difference $\partial$ with forward differences, its counting adjoint $\partial^*$ and $\mathcal L=\partial^*\partial+\partial\partial^*$ as in N §5. The Laplacian is the positive scalar lattice Laplacian on each increasing component. For either a unit face at the origin ($m=0$) or its translate by one step minus that face ($m=1$), write the test as $\eta$. We have
$$
 \eta=\partial h+\partial^* g+\xi,\qquad
 |h(y)|+|g(y)|\le C(1+|y|_\infty)^{-3-m},
 \qquad \|\xi\|_\infty\le C b^{-4-m},\quad
 \|\nabla\xi\|_\infty\le C b^{-5-m}.                                      \tag{2}
$$
All are supported through $2b+3$. Here $\nabla$ permits either unit difference. The $\ell^1$ cost of $h,g$ is $O(b)$ for $m=0$ and $O(L)$ for $m=1$. In either case
$$
 \sum_{e\in\mathcal P}|h_e|\le C                                          \tag{3}
$$
for any monotone coordinate path $\mathcal P$ and also, with the adjusted constant, a bounded concatenation of such paths, including reverse segments. Indeed a monotone path in the cube of radius $s$ uses at most $8s+O(1)$ links there. Sum the pointwise bound on dyadic annuli. All estimates translate to an arbitrary center of the test.

Here are details of (2). The infinite-lattice Green kernel has multiplier $[4\sum_j\sin^2(\theta_j/2)]^{-1}$, integrable in dimension four. Its differences of order $k$ are $O_k((1+|y|_\infty)^{-2-k})$. To check this split a smooth cutoff at the frequency origin into dyadic annuli of radii $a=2^{-j}$ by subtracting consecutive dilates. On an annulus the differenced multiplier and its order-$s$ derivatives are bounded by $C_{k,s}a^{k-2-s}$, by the product rule and the quadratic zero of the denominator. Integrating by parts in a maximal spatial coordinate bounds the Fourier coefficient by $C_{k,s}a^{k+2}(1+a|y|_\infty)^{-s}$. Sum with $s>k+2$. The remaining smooth periodic part has arbitrary power decay. This proves the estimate including backward differences.

Multiply the Green convolution of $\eta$ by a smooth scalar cutoff equal to one through radius $b$ and zero beyond $2b$, sampled at scale $b$. Call the result $W$. Take $h=\partial^*W$, $g=\partial W$ and $\xi=\eta-\mathcal LW$. On the transition region the commutator has either two differences on the cutoff or one difference each on cutoff and convolution, up to unit shifts. The difference of that commutator has one further difference distributed among the factors. The bounds in (2) follow, using the extra Green difference for $m=1$. In particular the tail is on a shell and has $\ell^1$ norm $O(b^{-m})$.

## 3. Frames and an additional moment of the path cost

Choose frames $T_y$ by N §8.1 at size $b$, with top grid side the least power of two at least $8b$. For each independent uniform shift modulo that side take increasing dyadic corner paths $Q_y$ from the common lower anchor, and $T_y=Q_0^{-1}Q_y$. Thus $T_0=1$. For estimates centered at another face translate the construction. Every such path is made of a bounded number of monotone paths, with bounded occurrence count for each link. The construction uses no field-dependent selection. Let
$$
 L_i(y)=T_y U_i(y) T_{y+\hat i}^{-1},\quad
 F_{ij}(y)=u^{-1}\operatorname{Im}(T_y U_{ij}(y)T_y^{-1}),\quad
 F^{\rm raw}_{ij}(y)=u^{-1}\operatorname{Im}U_{ij}(y).
$$
Write $\mathbb A$ for averaging over the shifts. We use
$$
 \|1-U_{ij}(y)\|_{jp}\le C u,\quad
 \mathbb A\|1-L_i(y)\|_{jp}\le C u L,\quad
 \mathbb A\|1-L_i(y)\|_{jp}^{\,2}\le C u^2 b .                            \tag{4}
$$
In particular both scaled face vectors have bounded ordinary $L^{jp}$ norms at every fixed shift. These estimates are used for vertices within $3b$ of the frame center, including the paths along which two frames are compared below.

For the first inequality use N (6). In the dyadic path comparison, first common cube side $s$ costs probability at most $2/s$ by the residue in the varying coordinate. No common cube at the top side costs at most its reciprocal. At a fixed such scale the two paths have a common prefix, or use the original anchor in the top case. Reorder remaining positive segments into coordinate order. The sum of the square roots of segment lengths on each path is $O(\sqrt s)$ by the geometric series, and the total length is $O(s)$. Each interchange costs a rectangular chord. For width $w$ and height $d'$ at most $C b$, N (15) bounds the $jp$-norm by
$$
 C\left(u\sqrt{wd'}+
 \frac{(wd'+p\min(w,d'))\log(2b)}{\beta}\right)\le C' u\sqrt{wd'} .
$$
Indeed $ub\log(2b)$ is bounded here. Axis interchange is allowed. Thus after summing over interchanges the norm at scale $s$ is at most $Cus$. Average its first and second powers with the displayed probabilities. This gives (4). It would be incorrect to square the first averaged bound as a substitute for the last one.

A local product $D$ of a bounded number of neighboring $L_i^{\pm1}$ obeys the same two bounds for $|1-D|$ by triangle. Write $\operatorname{Ad}(D)$ for its matrix on the three imaginary colors. It differs from identity in norm by at most $2|1-D|$. For any two independently shifted frames $T,T'$ anchored at the same point and $|y|_\infty\le 2b+5$, the relative color rotation along a path from the origin to $y$ differs from identity by at most twice the sum of the two sets of link errors on that path. This follows by telescoping both frame words against the same original path product. A coordinate path of $O(|y|_\infty)$ steps suffices. This comparison is local even when the individual paths start far away.

### Smooth coefficients

We use components of products, conjugations and rotations of a bounded number of path words, their inverses, and fixed unit insertions. The paths consist of boundedly many monotone pieces, including the dyadic paths just defined. Allow sums with boundedly many terms and uniformly bounded coefficients. Call these smooth coefficients. Their sizes are $O(1)$. A derivative on a single link, scaled by $u$ and with a transported unit axis, is a sum of $O(1)$ smooth coefficients times $u$, supported on the paths in the original expression. This follows by differentiating at occurrences, and remains true for a derivative of the resulting coefficient with the additional axis paths included. There is no bound proportional to total path length at one edge. When summing such derivatives against $h_e$, (3) applies to the original paths. The new axis can depend on $e$.

## 4. A formula with a differentiated test and a small residual

Let $a$ be one unit imaginary basis vector. At $e=(y,i)$ differentiate by left multiplication with infinitesimal axis $u T_y^{-1}aT_y$. Denote this vector field by $\mathcal D_{e,a}$. Haar divergence is included. In components the divergence is a sum of derivatives of the three coefficients against fixed left multiplication generators. Thus it is $u$ times a smooth coefficient by the occurrence bound, even if the axis word reads the varied link.

For $m=0,1$ in (2), there is an exact representation, for every smooth scalar tester $Z$,
$$
 \Pi[Z\langle F^a,\eta\rangle]
 =\frac1{2p}\sum_e h_e\Pi[\mathcal D_{e,a}Z]+\Pi[Z\,\mathcal R^a_\eta],
 \qquad
 \mathbb A\|\mathcal R^a_\eta\|_{jp}\le
 \begin{cases} C\sqrt u L & m=0,\\ C u L^2 & m=1 .\end{cases}              \tag{5}
$$
Here is the construction and the exact form of the errors, needed when differentiating a second time.

* For the action $\mathcal A=2\beta\sum\operatorname{Re}U_p$, inserting the generator at a forward occurrence and its negative after an inverse occurrence gives
$$
 \mathcal D_{e,a}\mathcal A=-2p\sum_{f\ni e}\sigma_{fe}
             a\cdot O_{fe} F_f .
$$
Here $\sigma_{fe}$ is the oriented incidence and $O_{fe}$ the rotation from moving the axis along the face prefix in frames $T$ (use its transpose when moving the vector instead). In fact the prefix product in the two frames telescopes into at most four $L_i^{\pm1}$. Hence $O_{fe}$ is a local rotation of the kind in §3. Integrate the derivative of $Z$ against the full density, using periodic Haar invariance and the divergence. The term of $\partial h$ in (2) gives the derivative term in (5), and errors with coefficients $h_e$ consisting of $u$ times smooth coefficients divided by $2p$ and signed components of $(O_{fe}-I)F_f$. All these statements hold upon multiplication by a bounded exterior test because no varied link enters that test.

* For $\partial^*g$ in (2) use $\partial F$ on each cube. The two ways of reordering its three positive directions give the exact product identity in N §4. Subtract linear increments from the two triple products. Each remainder is a sum of products of two increments, with bounded unit factors. Indeed $abc-1-(a-1)-(b-1)-(c-1)=(a-1)(b-1)+(ab-1)(c-1)$ and $ab-1=(a-1)b+(b-1)$. The shifted face increments use frames $T_y U_i(y)$ instead of $T_{y+\hat i}$. Thus, with coefficients from $g$, the errors are signed components of $(O-I)F_f$ for local rotations, and terms
$$
 u\,Z_0\,X_f X_{f'},\qquad X_f\ \text{a component of } (U_f-1)/u,          \tag{6}
$$
where $Z_0$ is a smooth coefficient. The $U_f$ here denote raw face words. Conjugations are absorbed in the smooth coefficient. The linear components give the alternating cube difference, with common sign chosen according to the side of the product identity. Neither a commutator nor a second-order term has been discarded.

* For the tail use $\langle F^a,\xi\rangle$ itself. The product of the four frame links around each face is its conjugated plaquette. Its imaginary part agrees to first order with the additive curl of $\operatorname{Im}L_i(y)$, since inversion negates imaginary part. The error in the expansion is bounded by the sum of pairwise products of the four chord deviations, by telescoping. Move the additive curl to $\xi$. Equations (2) and (4) give
$$
 \mathbb A\|\langle F^a,\xi\rangle\|_{jp}
 \le C u^{-1}\left(b^{-1-m}uL+b^{-m}u^2 b\right)
 \le C b^{-1-m}L .                                                        \tag{7}
$$
The quadratic terms use Cauchy over shifts and Hölder in the Wilson law. No norm of a sum of dependent paths is replaced by an independent average.

Each nonsmoothing error before the cochain weights has averaged norm $O(uL)$ by (4) and Hölder. Multiplication by the $\ell^1$ costs in (2), together with (7), proves (5). The same representation holds translated to any face in the patch, using a fresh set of shifts around its base. All estimates are local to a lifted region within $1000b$ of the original base, including such translations. For the single-face case the frame at its center is the identity, so the left side is independent of that fresh shift when $Z$ is held fixed.

### A single scaled face with a smooth insertion

For any smooth coefficient $Z_0$ of §3 and any raw increment component $X_f$ in the region of use,
$$
 \|\Pi[Z_0 X_f]\|_p\le C\sqrt u L .                                       \tag{8}
$$
For an imaginary component use (5) with $m=0$ centered at $f$, keeping the coefficient fixed while averaging over the fresh shifts. The derivative term is bounded by $Cu/p$ by (3), or by $Cub/p$ even without the path bound. The residual costs at most $C\sqrt u L$. For the real component use $\operatorname{Re}(U_f-1)=-|1-U_f|^2/2$ and (4). The lemma allows fixed insertions resulting from a previous differentiation, since a new differentiation uses the product rule on the remaining bounded number of paths. There is no price depending on the length of a path in (8).

## 5. Two uses of the identity

Use $\eta$ with $m=1$ in the $kl$ component, translate by $\hat0$, subtract at 0. Write $A^a=F^a_{01}(0)$. We first treat $\sum_a A^a\langle F^a,\eta\rangle$ and then restore the actual time transporter. In (5) the derivative term summed over $a$ is deterministic up to error $O(u^2 b)$ in shift-averaged $L^p$. Indeed only the four edges of $U_{01}(0)$ occur. At each the differentiated scaled face is, up to incidence, the map
$$
 a\longmapsto \operatorname{Im}[(O a)U_{01}(0)]
$$
with $O$ a local rotation. Contraction over the three basis vectors takes its real matrix trace on imaginary space. Write $P=U_{01}(0)$. The map $v\mapsto\operatorname{Im}(vP)$ is $\operatorname{Re}P$ times identity plus a skew matrix of norm at most $|1-P|$. Since $3-\operatorname{tr} O=\|I-O\|_{\rm HS}^2/2$, the trace differs from 3 by at most $C(|1-P|^2+\|O-I\|^2)$. Apply (4). Hence the leading contribution is the fixed number
$$
 \frac{3}{2p}(\partial h)_{01}(0).                                         \tag{9}
$$
In particular there is no linear color-frame error in this contraction.

It remains to bound the term pairing $A$ with the residual from (5), and also
$$
 A\cdot (\operatorname{Ad}(L_0(0))-I) F_{kl}(\hat0)                         \tag{10}
$$
which restores the true transported face, since $T_0=1$. We give the three bounds that pay for all terms. The second use of (5) always takes the single electric test at zero. Write its cochain as $h'$ and use an **independent** shift with frame $T'$. Independence here concerns two finite path choices. The field, its law, all products in the expectation and the exterior tester stay the same.

### Terms with two raw increments

For a smooth coefficient times $u$, (8) already pays $C u^{3/2}L$ when paired with $A^a$. For $Z=uZ_0 X_f X_{f'}$, apply the second identity to $\Pi[A^a Z]$. The residual costs $C u^{3/2}L$ by (5) and Hölder. Differentiating $Z_0$ costs $Cu^2$ after (3). Differentiating either raw increment cancels its denominator and leaves a smooth coefficient, supported on the four edges of that face, times the other increment and $u$. Apply (8) and the pointwise bound on $h'$. Thus all the terms of (6) paired with $A^a$ cost at most $C u^{3/2}L$ per term before their first cochain weights.

### Rotation errors

We claim, for each of the vector errors in §4 and for (10),
$$
 \mathbb A\left\|\Pi\big[A\cdot(O-I)F_f\big]\right\|_p
     \le C u^{3/2} L^2 .                                                    \tag{11}
$$
Write $y$ for the base of $f$. Use the second identity on the three components of $Z=(O-I)F_f$ and sum. The residual costs at most $C(\sqrt u L)(u L)$ by independence of the shifts, Hölder on the actual field and (4)–(5). Any derivative of the coefficients, including the frames in $F_f$, leaves $u$ times a smooth coefficient times one raw scaled face. The total price is $Cu^{3/2}L$ by (8) and (3), since all these derivatives are supported on the bounded list of original paths. This use of (3) is essential. Paying the full $\ell^1$ cost of $h'$ here would lose a factor $b$.

Consider the derivative of the raw face word itself at an incident edge $e$. With incidence sign suppressed, the contracted expression is the trace of
$$
 (O-I)\,\mathcal M,\qquad
 \mathcal M a=\operatorname{Im}[(O' a)(T_y U_f T_y^{-1})].
$$
Here $O'$ comes from the path $T_y$, the face prefix up to $e$, and the inverse of $T'_{\mathrm{base}(e)}$. To compare it to identity insert the shared physical coordinate path from zero to $y$, followed by the face prefix, in the two frames. The chord error is bounded by a sum of $C(1+|y|_\infty)$ neighboring frame errors of $T,T'$ as in §3. Consequently
$$
 |\operatorname{tr}((O-I)\mathcal M)|
 \le C\big(\|O-I\|^2+\|O-I\|\,\|\mathcal M-I\|\big)
$$
has shift-averaged $L^p$ norm at most $C(1+|y|_\infty)u^2 b$, by Cauchy and (4), including the extra raw face error. Multiply by $|h'_e|\le C(1+|y|_\infty)^{-3}$ and sum just the four edges. The price is $O(u^2b)$, proving (11). This is where a matrix trace, as opposed to bounding each differentiated color separately, gains a second small deviation.

### Smoothing term

For $Z=\langle F^a,\xi\rangle$ from the first use, its averaged norm at $2p$ is $O(b^{-2}L)$ by (7). The residual in the second use therefore costs $C b^{-2}\sqrt u L^2$. When a derivative hits a frame, use (3) for each face separately, then sum the weights $|\xi_f|$. The cost is $O(u/b)$ since a scaled face has bounded norm. For derivatives hitting the raw word the cancellation of its denominator leaves a bounded coefficient on its four incident edges, so the cost is bounded by $C\|\xi\|_\infty\|h'\|_1\le C b^{-4}$. All three terms cost at most $C u^{3/2}L^2$.

## 6. Conclusion, checks and price

The residual estimates with the $\ell^1$ cost of the first cochains, and (9)–(11), give
$$
 \left\|\Pi\left[\frac{E_h}{8u^2}\right]
       -\frac3{2p}(\partial h)_{01}(0)\right\|_p
 \le C u^{3/2} L^3 .                                                        \tag{12}
$$
Here $h$ inside $\partial h$ names the deterministic test cochain from (2). The site on the left is independent of every shift. Subtract its normalized torus mean by taking expectation of (12), costing at most a factor of two. Multiply by $8u^2$ and use $L\le C\log(2\beta/p)$. This proves (1). The three logarithms allow the first cochain sum, the first shift mean in (11), and the second single-face estimate.

Checks on scope and normalization follow.

* The derivative of the action has coefficient $-2\beta u^2=-2p$. The leading trace in (9) sums three real imaginary coordinates. The quaternion convention gives $8u^2$ for restoring the original head, with the transported face positive and the present face negative.
* The formula works for $k=1$ as well as $k=2$. When a derivative hits an edge shared by an electric and a magnetic word the product rule includes both occurrences. Contraction in (11) is at the level of the differentiated vector, with inverse occurrences contributing the oriented sign. No separation of these two faces is assumed.
* Each error in (5) is a product of genuine variables at the same field. We have only used conditional contraction followed by ordinary norms. No pointwise estimate for the moments of a conditional Wilson fiber is used.
* At $p=2$, conditional Jensen gives the same variance upper bound for any subrecord and for the contact projection when the whole contact lies outside the protected cube. For histories $H$ of that record, the residual projected variance averaged over $H$ obeys the same bound by total variance. This does not bound every individual history. Under a charge cut measurable in the exterior use the retained mean factor stated in §1. An internal charge or a growing source changes the integration by parts and needs its own estimates.
* The exponential tail from (1) at $e$ times the displayed bound is at most $e^{-p}$ by Markov. On the two-loop schedule of E §1 one has $\beta=O_\delta(\log R)$ and all size assumptions hold eventually for each fixed physical separation. This tail at $p\le\beta$ does not pay exponential loss in $R$, and the norm estimate still decays much more slowly than $R^{-5}$. Both signs of the ordinary site share one absolute-value test. For the simultaneous tilted partition, [the divergence calculation](StoppedRoughRowsAndDivergenceOfTheSignedWilsonScore4D.md#L86) at `2c1824f3e619b8eb9c388961ddaf9c0819f1bcde` shows why varying just an outer collar cannot suffice.
