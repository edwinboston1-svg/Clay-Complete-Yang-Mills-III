# From angular derivatives to function size on Wilson contact layers

27 December 2026. Integrated Ring, III/master. Paper proof at `c25e824cb35b373b4f2c0cdc0d7913116449968d`. All statements below are about the true Wilson law. I get a comparison at a cost strictly below $R^2$, a signed endpoint alternative on ordinary histories, and a lower bound for the term missed by commuting a redraw and a prediction. The derivative prices for the two growing sources remain open.

## 1. The result and its law

Use [the mixed law and equation (2)](HiddenVarianceAndPropagationOfTheCleanWilsonContactScore4D.md#L5), denoted by H. In particular $4\mid N$, $N>8R+8$, $\beta\ge1$, full trace, $a=\lfloor3R/5\rfloor$, $b=\lfloor4R/5\rfloor$. The source is $S=\epsilon(32R/c_h)\sum(E_h-\mathsf W E_h(0))$ over $z+[0,\lfloor R/2\rfloor]^4$, for either F112 or F123 and either sign. Here $E_h$ is the signed transported-minus-present expression of [raw_eq](Aperanton/ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D.lean#L59). Use the same maximizer $y_*$ for a fixed sign throughout its path. The law and score are
$$
 d\nu_t=\frac{e^{(1-t)S+tD_y}}{\nu_*(e^{(1-t)S+tD_y})}\,d\nu_*,
 \quad X_t=D_y-S-\nu_t(D_y-S),\qquad 0\le t\le1 .
$$
Here $\nu_*=\nu_{y_*}$ is the ordinary filling through $b$ and $D_y$ is the difference of crossing exponents. The compared endpoints are tilted $y_*$ and ordinary $y$. Consider the entire positive-base layer at $a$, or either pair of layers $a\pm jD$ of H for fixed $j\ge1$, with the two surfaces separated by at least four. We only need $j\le5$. Use a large enough $R$ for the buffers. The result works also on the union of such layers for a fixed separated tuple. The graph and row estimates apply with any interactions away from the layers that do not pin their vertices or alter the rows and free detours used below. In particular they apply to the torus law with a **single** simultaneous tilt $e^{t\sum S_i}/\mathsf W e^{t\sum S_i}$, with its own signed derivative $\sum S_i-E_t\sum S_i$. This is a different interpolation from the mixed one. No estimate below changes intermediate laws between them.

For one deterministic order constructed in §2 let $q_i$ be the next raw link. All probabilities are conditioned on the actual preceding prefix, leaving every unread link integrated. The bare density against probability Haar at fixed other links and the true prediction are
$$
 k_A(q)=\frac{e^{2A\cdot q}}{Z(A)},\quad
 Z(A)=\int_{S^3} e^{2A\cdot q}\,dq,\quad
 A=\beta v_i,\quad p_i=E_-k_A.
$$
The six unit detours sum to $v_i$. Write $G_i=\{|v_i|>s\}$, $s=1/10$ or $1/4$. Put
$$
 f_i(q)=\frac{E_-[X_t1_{G_i}k_A(q)]}{p_i(q)}-E_-[X_t1_{G_i}],\qquad
 D(t)^2=\sum_i E_t\int p_i f_i^2 .
$$
This is [J (5)](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L66), with no conditioning on survival. The statement holds also with $G_i$ the whole space, giving exactly the unflagged contact speed by orthogonality. Let $P_i$ integrate the one link in the full law with all others fixed. I obtain, at each $t$,
$$
 \begin{split}
 D(t)^2&\le (2/\rho_\beta-1)\sum_i\|(I-P_i)f_i(q_i)\|_{2,t}^2,\\
 D(t)^2&\le C_\beta\sum_i E_t\int p_i(q)|\nabla_q f_i(q)|^2\,dq,\\
 \rho_\beta&=\frac{e^{-4\sqrt6\,\beta-1}}{648\pi^3\beta^3},\qquad
 C_\beta=\pi^2(1+800\beta^2 e^{4\sqrt6\,\beta}).
 \end{split}                                                              \tag{1}
$$
All constants precede the tuple, physical separation, placements, prefixes and signs. Both costs are $o(R^2)$ since
$$
 4\sqrt6\,\beta=\alpha\log R+(51\alpha/121)\log\log R+O_\delta(1),
 \qquad \alpha=\frac{4\sqrt6\cdot11}{6\pi^2}<1.821.
$$
In particular a squared derivative price $O(n/R^2)$ integrated over the full interpolation would give $o(n)$ integrated clean energy. The same is true for the sum of squared redraws. These are sufficient prices. The new comparison does not assert them.

One can return to a different deterministic order for the flagged energy by estimating the unflagged speeds on this layer and the next buffering pair. In the notation of [J (6)](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L84), any order has $D_j\le U_j+\sqrt\eta\,U_{j+1}$. At $n$ simultaneous centers the same free-patch proof gives $\sqrt{n\eta}$ instead, eventually at most one after fixing the tuple. Thus the unflagged $O(n)$ squared estimates at both layers would imply $O(n)$ for any original deterministic order. This transfer requires the same full set of observed links at the end of the order.

## 2. Ordering the raw links

On the lifted shell of radius $r\ge2$ consider the graph of all positive links based at $\|x\|_\infty=r$. Its edges between vertices of the surface of $[-r,r]^4$ are exactly the edges of that surface. First visit surface vertices in increasing sum of coordinates, breaking ties lexicographically. At each vertex $y$ add its incoming surface edges. At the all-negative corner there are none. Choose one incoming edge first at all other vertices. It joins a new vertex. Each remaining edge into that vertex will close a square with **three already read edges**.

Here is the choice. The indices available at $y$ are $I=\{i:y-\hat i\text{ is on the surface}\}$. Choose a hub $j\in I$ such that $y-\hat i-\hat j$ is on the surface for every other $i\in I$. If a coordinate is $-r$, all indices in $I$ leave it fixed. If none is $-r$ and there is one maximum coordinate $r$, all available indices leave that maximum fixed. For exactly two maximum coordinates choose a nonmaximum index as hub. In four dimensions one exists and it lies in $I$. For three or four maxima any index works. The two lower edges of the square enter strictly earlier vertices. The hub edge supplies the third.

The other positive links from the surface end either one unit farther out, at leaves, or one unit inward. Each inward vertex $y$ can have several incoming edges from the negative faces, in the directions with $y_i=-r+1$. For any two, $y-\hat i-\hat j$ is on both negative faces and both lower edges have been read. These inward edges can therefore be processed at the end, in groups with one hub per new vertex. This accounts for **all** positive bases, including corners, without reflecting a mask. Disjoint layers and disjoint boxes may be processed successively. The separation prevents identification of their vertices.

The first edge into a new vertex has Haar prediction. Its flagged numerator is constant as a function of $q$, by a gauge change at the new vertex. That change fixes the earlier readings and the held exterior, preserves the plaquette weights, $\rho_i=|v_i|$ and both insertions, and acts transitively on the link. It follows that $f_i=0$ there for the flagged and the unflagged test. Every edge that remains has a fixed detour $u$ with $|u|=1$, so every posterior parameter satisfies
$$
 |A-\beta u|\le5\beta .                                                   \tag{2}
$$
This argument is for the stated reveal order. It does not reorder a separately prescribed noisy or geometric record. The total unflagged norm and endpoint entropy are order independent. The flagged norm can depend on order.

As a finite check I enumerated every positive edge on the four shells $r=2,3,4,5$, verified every new square against the set already read, compared the final edge sets, and counted new vertices and square closures. The triples (edges, first edges, closures) were $(2176,1108,1068)$, $(7104,3516,3588)$, $(16640,8180,8460)$ and $(32320,15868,16452)$. The argument above gives the general result.

## 3. Two estimates for the actual mixture

For any two parameters $A,B$ from (2), put $c=(1-v)A+v B$, $0\le v\le1$. Then
$$
 (1-v)|A|+v|B|
 \le\sqrt{24\beta^2+2\beta u\cdot c}
 \le\sqrt{24}\,\beta+|c|/\sqrt{24}.                                      \tag{3}
$$
The first step uses the squared ball inequality and Jensen. The second uses the tangent line of the square root. In particular the maximum of $(1-v)|A|+v|B|-|c|$ is at most $\sqrt{24}\,\beta$. Without a shared detour the simple radius estimate here gives $6\beta$ and a resulting exponent $12\beta$, whose slope in $\log R$ exceeds two.

**Redraw.** There exists a unit $q_*$ with $\max(|A|-A\cdot q_*,|B|-B\cdot q_*)\le\sqrt{24}\,\beta$. To see this, map the closed unit ball by the two affine costs. If the compact convex image misses the closed lower rectangle up to this threshold, strict separation gives a nonnegative separating normal with weights summing to one. Minimizing their combination over the ball contradicts (3). Adding a component perpendicular to both parameters takes a minimizing point in their span to the sphere. In chord distance $1/(12\beta)$ about this point each normalized density is at least $e^{-4\sqrt6\,\beta-1}$ by $|A|,|B|\le6\beta$ and the bound on each partition by the maximum weight. The Haar mass is at least $8/(3\pi^3(12\beta)^3)$ by integrating the angle density. Thus the densities overlap in mass at least $\rho_\beta$.

For any real test $f$, let $m_A,V_A$ be its mean and variance under $k_A$. Taking the normalized common part with mass $\rho\ge\rho_\beta$, its mean differs from $m_A$ by at most $\sqrt{(1/\rho-1)V_A}$ by Cauchy, since its density relative to $k_A$ is bounded by $1/\rho$ with mean one. Thus $(m_A-m_B)^2\le 2(1/\rho_\beta-1)(V_A+V_B)$. Integrate over independent parameters under the **same prefix posterior**. Total variance proves $\operatorname{Var}_{p_i} f\le(2/\rho_\beta-1)E_- V_A$. At $f=f_i$ this last averaged within-row variance, after prefix integration, is exactly $\|(I-P_i)f_i\|^2$. This proves the first part of (1).

**Angular derivatives.** For every parameter $A\in\mathbb R^4$ the spherical density $k_A$ has Poincaré constant at most $\pi^2$ in the unit round metric. In polar coordinates with axis $A$ the angle density is proportional to $\sin^2\theta\,e^{2|A|\cos\theta}$ and is unimodal, by the sign of $\cos\theta-|A|\sin^2\theta$. For a scalar on this interval subtract its value at the mode and integrate the squared segment estimate by Cauchy. On either side the density at an endpoint farther from the mode is at most the density everywhere on the intervening segment. Exchanging integrals gives cost at most $\pi^2$ times the integrated squared derivative. Apply this to the spherical mean. At fixed angle the conditional measure is uniform on $S^2$. The same constant suffices there by joining two independent points by the shorter geodesic, using its length at most $\pi$ and the uniform distribution of every fractional point by rotation invariance. The intrinsic $S^3$ gradient pays the angular term with a factor $1/\sin^2\theta\ge1$. The variance decomposition proves the claim, including $A=0$.

Differentiating $m_c$ and applying Cauchy gives
$$
 (m_A-m_B)^2\le4|A-B|^2\int_0^1\operatorname{Var}_{k_c} f\,dv .
$$
The ratio $Z(A)^{1-v}Z(B)^v/Z(c)$ is at most $4 e^{4\sqrt6\,\beta}$. Indeed in the direction of $c$ the Haar fraction with coordinate at least $1/\sqrt{24}$ is at least $1/2-2/(\pi\sqrt{24})>1/4$. Use that fraction in the denominator and (3) in the numerator. Therefore
$$
 k_c\le 4e^{4\sqrt6\,\beta}\big((1-v)k_A+v k_B\big).
$$
Use the bare Poincaré inequality, $|A-B|\le10\beta$ and integrate the two independent parameters as before, with factor $1/2$ on the squared difference. Adding the within-row variance gives the second part of (1). There is no comparison of different histories in these arguments.

## 4. Endpoint alternative on ordinary prefixes

Keep $C_0$ at radius $a$. Let $P$ be the contact law at tilted $y_*$, $Q$ the ordinary contact law at $y$, and $p_i,q_i$ their **normalized** row densities at the same earlier readings. Here $q_i$ denotes a density. The conditional likelihoods are strictly positive and $\max(q_i/p_i,p_i/q_i)\le e^{48\beta}$ by the bare range. On first edges both are Haar. The preceding Poincaré bound under $p_i$ yields
$$
 D(Q\Vert P)\le(1+24\beta)C_\beta
     \sum_i E_Q\int q_i|\nabla\log(q_i/p_i)|^2 .                          \tag{4}
$$
Indeed set $u=\sqrt{q_i/p_i}$. The function $u^2\log u^2-u^2+1$ and its derivative vanish at one. Its second derivative is $2\log u^2+4\le96\beta+4$ on the interval of comparison with one. Also $E_{p_i}(u-1)^2=2(1-E_{p_i}u)\le2\operatorname{Var}_{p_i}u$ and $E_{p_i}|\nabla u|^2=E_{q_i}|\nabla\log(q_i/p_i)|^2/4$. Apply the chain rule, retaining the ordinary prefix law throughout. One can reverse both endpoints throughout if the resulting prefixes are priced under $P$.

Let $\mu$ be ordinary contact at $y_*$, $T=dP/d\mu$ and $f_y=dQ/d\mu$. Screening gives the partition ratio $\nu_y(e^S)/\nu_{y_*}(e^S)=\mu(T f_y)$, bounded below by $\exp(-D(Q\Vert P))$ by Cauchy and Jensen. Thus a price $O(R^{-2})$ on the **sum** in (4) for each of the two ordinary comparisons would give a partition fraction tending to one, a stronger conclusion than needed. For a fixed fraction the sum need only be at most $K/((1+24\beta)C_\beta)$ with $K$ fixed before the tuple and physical separation. These are conditional statements. The unconditional bound $24\beta$ on each vector in (4) gives only $O(\beta^2 R^3)$ on that sum. The comparison itself makes no exceptional deletion.

The distinction from a change of measure at a held trial can be seen by differentiation. At a fixed prefix and link value $q$, write $E_q$ for the full remaining posterior and take orthogonal projection onto the tangent space at $q$ via $\mathsf T_q$. In (1) the actual gradient and in (4) the actual endpoint gradient are respectively
$$
 \nabla f_i(q)=2\beta\,\mathsf T_q\operatorname{Cov}_q(X_t1_{G_i},v_i),
 \qquad
 \nabla\log(q_i/p_i)(q)=2\beta\,\mathsf T_q(E_{Q,q} v_i-E_{P,q}v_i).     \tag{5}
$$
In the second formula the letters denote posterior completions under the two full laws. The derivative of a prefix normalizer is zero in the fresh variable. In (1) the globally centered $X_t$ is fixed before differentiating. It is essential that the covariance also differentiates the probability of the flag through the posterior. For the unflagged test the signed integral of the first vector in $t$ gives the second, by differentiating the same normalized family. Its squared integral in time against moving predictions is a different quantity from (4).

## 5. Redraws at a direction and parity, and the cost of conditioning

Split the observed links into eight colors using the direction and parity of the sum of the four base coordinates. Even period makes this well defined. Two links of one color share no plaquette, since parallel edges of an elementary face differ by one transverse step. Given the complement of a color, its conditional law is the product of its bare rows. The sources miss the contact. Let $P_c$ redraw a whole color. In the true $L^2$ space,
$$
 \sum_i\|(I-P_i)f_i\|_2^2\le
 \sum_c\sum_{i\text{ of color }c}\|(I-P_c)f_i\|_2^2.                      \tag{6}
$$
Conditioning on the complement of one row retains more information. One can enlarge the color by other free links of the same parity and direction missing source, boundary modification and pins. Equation (6) is a comparison for the **predictions**. It carries no assertion about the difference of two independently redrawn source samples.

There is a strict and quantitative obstruction to using redraws of unprojected functions here. At any of the rows and preceding prefixes, take $\Phi=v_i$ itself as a four-vector in the reading frame. Then $(I-P_i)\Phi=0$. Nevertheless, for the prefix difference $\Delta_i$,
$$
 E_-\big|(I-P_i)\Delta_i\Phi\big|^2
       \ \ge\ \frac{12\beta^2}{(4+12\beta)^5}.                              \tag{7}
$$
This also obstructs the substitution for a color made of contact links, since none of the eighteen detour links has the central color. The vector test may be expressed relative to a pinned detour on closures. Only its norm estimate is used. It is a Wilson obstruction to commuting the two operations. It gives no lower bound on the two head scores.

To prove (7), first consider a Haar quaternion with density proportional to $e^{b\cdot q}$. Its covariance has transverse eigenvalues $\mu'(0)=1/4$ at zero, or $\mu(r)/r$ for $r=|b|>0$, and radial eigenvalue $w=\mu'(r)$, by differentiating the radial log partition. Here $\mu$ is the axial mean in H §7. The lower bound $\mu\ge r/(4+r)$ there gives
$$
 w'+(2\mu+3/r)w=3\mu/r^2\ge3/[r(4+r)].
$$
The subsolution $(4+r)^{-2}$ has left side at most $(2r+3)/(r(4+r)^2)$. Integration with factor $r^3\exp(2\int_0^r\mu)$ proves $w\ge(4+r)^{-2}$. Thus the covariance dominates $(4+r)^{-2}I$, and its trace is at least $3/(4+r)$.

Extend the posterior with the fresh link fixed at a Euclidean $x$ in the closed unit ball by the deleted-link representation in [H §7](HiddenVarianceAndPropagationOfTheCleanWilsonContactScore4D.md#L237). The likelihood after deleting the six faces is restored as $e^{2\beta x\cdot v_i}$. There is always a free link in one detour. At a transverse extremum take the parallel link in the outward detour, and at a sole extremum in the pivot direction take the transverse link based at the forward endpoint. These bases leave the current layer and miss all other revealed layers. Holding the other links, the chosen unit term in $v_i$ has the preceding law with $|b|\le12\beta$, since only five other faces and the restored term enter. It occurs once. Hence $\operatorname{Cov}_x(v_i)\succeq(4+12\beta)^{-2}I$ by total covariance, uniformly in the prefix and $x$. For $g(x)=E_x v_i$,
$$
 \nabla g(x)=2\beta\operatorname{Cov}_x(v_i),\qquad
 |g(q)-g(q')|\ge\frac{2\beta}{(4+12\beta)^2}|q-q'|
$$
by integrating on the chord and taking its scalar product with that chord. Under each bare central row, half the mean squared distance of independent copies is at least $3/(4+12\beta)$. The subtracted prefix mean in $\Delta_i\Phi$ is unchanged by the redraw. Combining the estimates proves (7).

The defect occurs in the exact formula for any differentiable raw input $B$. At fixed prefix,
$$
 \nabla_q E_q B=E_q[\nabla_q B]+2\beta\mathsf T_q\operatorname{Cov}_q(B,v_i).
$$
The first term vanishes for a return supported strictly beyond the layer. The second can survive. In particular the estimate on a gradient of a long return **before** conditional prediction cannot simply be used on the right side of (1).

## 6. The long return that actually enters (5)

The derivative in (5) itself has a long-return representation, retaining the term in (7). Here is an explicit estimate valid for the whole interpolation. Work under the posterior at the previous contact prefix **and at the fresh value $q$**, with no later observations. Use pairs of full layers at radii
$$
 a\pm(jD+3+h),\qquad h=0,\ldots,2m,\qquad m=\lfloor R/25\rfloor.
$$
Use $j=0$ on the single contact. For a tuple take the union at each $h$ with the same contact geometry at every center. For late placements the outermost pairs still lie within $b-1$ and the innermost enclose the cores. All layers are separated from the pins, and all the local detour terms lie in the open strip at $h=0$. The union separates those terms from the supports of the signed score even when the outer regions are connected. Let $\Pi_h$ condition on pair $h$, $P,Q'$ retain even, respectively odd, pairs, and $K=P Q'P$. These are conditional integrations of the pinned law, including its own normalization. Put
$$
 Z_i=\Pi_{2m}X_t,\qquad
 W_i=\Pi_0\big[1_{G_i}(v_i-E_q v_i)\big],\qquad
 \tau=\left\lfloor m^2/(64\log R)\right\rfloor .
$$
Neither $Z_i$ nor $W_i$ is artificially centered at this pin. In particular their constant components may pair. By conditional independence and the angular identity, (5) is $2\beta\mathsf T_q E_q[W_i Z_i]$. For
$$
 B_i(q,t)=2\beta\mathsf T_q E_q[W_i K^\tau Z_i]
$$
the error at every prefix and trial is at most
$$
 |\nabla f_i(q)-B_i(q,t)|\le96\beta R^{-32}\|X_t\|_\infty .               \tag{8}
$$
Indeed $\Pi_0 f(K) Z_i=\Pi_0 Z_i$ for $f(1)=1$ and degree up to $m$ by H (11), which only uses conditional independence. The pins do not lengthen any interaction. On $x=(1+\cos\theta)/2$, $x^\tau$ is the average of $\cos(L\theta)$ for a walk of $\tau$ independent steps with masses $1/4,1/2,1/4$ at $-1,0,1$. For $|L|\le m$ use the Chebyshev polynomial of degree $|L|$ and (11) of H. Each other term costs at most $2\|Z_i\|_2$ after taking the difference. Exponential Markov with step moment at most $e^{u^2/2}$ gives probability at most $2e^{-m^2/(2\tau)}\le2R^{-32}$ at positive $\tau$. Use $|W_i|\le12$. This is also a direct proof of the projected **difference** estimate underlying this application of [root 2942](Aperanton/DiffusiveReturnBoundForTheProjectedWilsonForce4D.lean#L149).

There are at most $640 n R^3$ readings and $\|X_t\|_\infty\le C n R^5$ on the two-head schedules. With the previously specified order, (1) and (8) prove
$$
 \left(\int_0^1 D(t)^2\,dt\right)^{1/2}
 \le \sqrt{C_\beta}\left(\sum_i\int_0^1 E_t\int p_i(q)|B_i(q,t)|^2\,dq\,dt\right)^{1/2}
       + O\left(\sqrt{C_\beta}\,\beta n^{3/2} R^{-51/2}\right).           \tag{9}
$$
This includes the true posteriors at every time in the integral. The error vanishes after fixing the tuple and separation. In particular there is an explicit sufficient $O(n)$ test involving the **signed scalar product** before taking its squared vector norm, rather than the product of two worst return norms. Formula (8) also works with the unflagged derivative for (4), integrating in time at the **fixed** earlier data and trial $q$ and taking the square under the ordinary law. The $t$-dependent posterior inside $B_i$ is still required.

The bare estimate on the displayed sum in (9) by Cauchy and contraction is $C\beta^2 n^2 R^8$. Indeed $E_t\int p_i E_q Z_i^2\le E_t X_t^2$ by Jensen and disintegration. The integrated full variance is at most the oscillation of the log-weight derivative, bounded by $C nR^5$, by differentiating the mean in an exponential family. This does not give $O(n/R^2)$ or even $O(n/C_\beta)$. The discrepancy in (7) explains why a small energy for a color redraw of the **input** of the prediction cannot be used to eliminate this price.

## 7. Distinguishing the trials

[One separating belt, §§1–5](WilsonCurrentsThroughOneJointSeparatingLayer4D.md#L9) at `4e512b3dcf` uses raw pivot trials after its own earlier disclosures and a different ordered record. The force formula there agrees with (5) for the same fixed pivot and normalized pin law. The endpoint field $L$ there has the opposite sign from $\nabla\log(q_i/p_i)$ when the first endpoint here is the tilted one and the same pair of measures is compared. Its current $C$ also includes an ordinary site term. The $\phi^2\widetilde H^2$ trial average in its §5 and the actual $p_i$ average here are distinct. An arbitrary earlier path record can remove the three-link detour condition, or pin a link used to obtain (7). The separate redraw lead does not supply (9) here. Conversely the order in §2 and the resulting constants are not claimed for that record.

The full physical comparison requires a constant before the tuple and separation, with only the onset and the exceptional prefactor allowed to depend on them. For the partition alternative use both signs off ordinary $y$-mass $C_{h,\delta}e^{-\gamma R}$ with fixed $\gamma>0$. For the length route use H with an angle margin at each required sign. The signed-site estimate at height $R^{-5}$, the common exceptional event, the joint excess-variance hypothesis for all channels and continuum reconstruction are separate. No root or compiled theorem is claimed by this paper.
