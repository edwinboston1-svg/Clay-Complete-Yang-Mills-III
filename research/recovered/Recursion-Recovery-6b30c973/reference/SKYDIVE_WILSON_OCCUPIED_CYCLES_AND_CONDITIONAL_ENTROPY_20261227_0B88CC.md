# III/master · Signed short cycles, late observations and the conditional entropy of the Wilson exterior

27 December 2026 EST. Additive paper handoff for Edwin. Opening source pin `0b88cc92d3d1c356f3bfc3d9f7b50a15a6a77d24`. The tree advanced during reading. S denotes a source statement read as data, P a paper argument here, C a conditional implication, O an open estimate. No build, Lean check, agent, bundled calculation, external communication, commit or live proof edit. No continuum or mass-gap result.

## 1. Decisions for integration

* **P, §§3–4.** On the actual periodic law, each of the deep site projections is nonconstant. For each filled growing source and either sign, the normalized density on the first layer is also nonconstant, already for a single slot, at every sufficiently late finite level. There is an explicit sufficient strength. Even with arbitrarily many readings of every coordinate, some positive-probability histories retain information about each such quantity. The lower bound depends on the oscillation at that level. No polynomial lower rate at physical distance is inferred.
* **P, §§5–6.** For a suffix of the currently observed layer there is a common good-history bound on the actual reverse entropy of order $\beta^2 J/M$ and on the projected variance of a bounded variable of order $\operatorname{osc}(Z)^2\beta^2 J/M$, up to constants and negligible restriction errors. $J$ counts links in this joint layer, $M$ counts complete rounds per coordinate. The bounds include all prior complete layers, with an explicit failure price. The earlier observations still have to be paid.
* **P, §§7–8.** Edwin's predictable KL and triangular arguments work. For binary reads the KL input is equivalent up to constants to conditional future energy. The lower density floor in the second argument can be removed. A uniform lower bound on **conditional overlap**, even just up to a predictable stop, suffices. A sharp core swap fails this overlap certificate exponentially in area under the true two laws. The proof bounds acceptance itself, which does not follow from large KL alone.
* **P, §9.** On 604324's occupied stencil a local exterior differential test gives a $c/\beta$ ordinary projected standard deviation and a matching upper order without a Gaussian extrapolation. There is also a weaker same-law estimate for arbitrary core tilts. This adjacent statement and the separate deep assertion of §3 use different locations.
* **C/O, §10.** A sufficient remaining lemma uses a ring partition integrated across a real buffer and a signed site test, at the actual early histories. The site contribution and the likelihood contribution have separate scales. Neither is paid by counting revealed links or by charging the raw tilt. The original fixed-height outer supremum remains separate.

## 2. S and P · The two experiments and their normalizers

Use the periodic fundamental SU(2) law $P$ on positive links of the $N^4$ torus. The reference is product probability Haar and the density is proportional to $\exp(\beta\sum_p 2\operatorname{Re}P_p)$, with one face per increasing pair per base. Quaternion real part is half the trace. $D_p=2-2\operatorname{Re}P_p=|1-P_p|^2$. Write $h=(1,k,l)$, $(k,l)=(1,2),(2,3)$ respectively. To fix the F112/F123 convention here use
$$
 A=P_{01}(x),\quad B=P_{kl}(x),\quad D=U_0(x)P_{kl}(x+\hat0)U_0(x)^{-1},
 \quad E_h(x)=8\,\operatorname{Im} A\cdot(\operatorname{Im}D-\operatorname{Im}B),
 \quad \psi_h(x)=E_h(x)-P E_h(0).
$$
This is the raw head and its centered field. Each plaquette minus inverse is twice its imaginary part. The negative real trace of the product gives the factor 8, with transported minus present magnetic face. $|E_h|\le16$. At the late wired rows the two powers cancel, $a_m^5 a_m^{-5}=1$. The subtraction uses the ordinary torus throughout. No $1/64$ enters the physical score.

Use $a_m=\ell_{\rm conf}/(2^m M_1)$, $N=2^{1+K(m)+m}M_1$, $K(m)\ge m$, $R=\lfloor\delta/(16a_m)\rfloor$, $L=\lfloor R/2\rfloor+1$, $d=L^4$. At each fixed positive $\delta$, the specified two-loop schedule with positive slope and vanishing remainder gives $\beta=c_1\log R+O_\delta(1+\log\log R)$, eventually $1\le\beta\le N$, $4\mid N$, $N>8R+8$. No cold estimate is used to prove the calculations here. Fix positive $c_h,r_*$, rates and moment constants **before** arbitrary finite $n\ge1$, ordered labels with repetition, $0<\delta\le r_*$. Allow an onset and exceptional prefactor depending on this fixed data. Require every later level, every placement with $a_m d_\infty(z_i,z_j)\ge\delta/3$, and all signs on a common final event. Thus separations are at least $16R/3$. Bounds with $n$ in a polynomial or union cost retain it. There is no uniform onset over all $n$.

For independent choices $\epsilon_i=\pm1$ put
$$
 u_i=32R\epsilon_i/c_{h_i},\quad C_i=\sum_{y\in[0,L-1]^4\cap\mathbb Z^4}\psi_{h_i}(z_i+y),
 \quad S=\sum_i u_i C_i,\quad X=d\sum_i u_i\psi_{h_i}(z_i),\quad
 D_*=32d\sum_i |u_i|.
$$
Both oscillations are $\le D_*$. At parameter $s\in[0,1]$, write $P_s=e^{sS}P/Z_s$, $Z_s=P e^{sS}$. $P_1$ includes the chosen signs. For a held past $\mathcal H$, the conditional change is $e^{sS}/P[e^{sS}\mid\mathcal H]$. With a common charge restriction $G^+$ first take $P^+=P(\cdot\mid G^+)$, then make the same change with $P^+$ in both places. All posterior means in a comparison are centered at their own entry when taking variances. Increments of the site mean use the ordinary posterior, even in the comparison to the tilted posterior. On a held law with ordinary and tilted failure probabilities $\eta_0,\eta_s$, respectively,
$$
 \log\frac{Z_s^{\rm held}}{Z_s^{\rm held,cut}}
 =\log\frac{1-\eta_0}{1-\eta_s}.
$$
Ordinary rarity alone gives no upper bound on this expression.

Let $\mathcal F_j$ specify the exterior of the union of link-**base** balls at radius $R+j$, $0\le j<R$, and $Y_b$ the joint sphere of bases at $b+1$. A face has base diameter one. Uncut interior expectations given the exterior at $b$ depend just on $Y_b$. Disjoint interior kernels factor given the exterior. Write $K_{ij,W}$ for the ordinary normalized interior kernel at slot $i$. Then
$$
 h_j=P[X\mid\mathcal F_j],\quad f_{j,s}=\frac{\prod_i K_{ij,W}e^{s u_i C_i}}{Z_s},
 \qquad H=R^{-1}\sum_j h_j,\quad D_{\rm log}=-R^{-1}\sum_j\log f_{j,1},
 \qquad B_u=H+D_{\rm log}.                                                   \tag{1}
$$
One global denominator divides the product. For cut quantities use the restricted kernels and global cut denominator. At $j=0$ the cut is entirely exterior, so the rows are unchanged on support. At other $j$ parts of a cube may be inside. The second derivative of $\log f_{j,s}$ is the sum of $u_i^2$ times the corresponding inner tilted variances of $C_i$ less the full tilted variance of $S$. Its mean under $P_s$ is minus the variance of $P_s[S\mid\mathcal F_j]$.

Two targets should be recorded separately.

1. [604324](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md) lines 35–64, 99–103. In one slot let $m=K_R\psi_h(0)$, $z_u=K_R e^{uC}$, $M_u=\sup_W K_{2R+1,W}e^{uC}$. Require $|m|\le J_s R^{-5}$ and $z_u\ge e^{-J_t} M_u$ simultaneously for both signs off ordinary mass $C_{h,\delta}e^{-\gamma R}$. The constants precede $\delta$. This compares with an outer maximum, even at rows of extremely small probability.
2. [05D1FF](SKYDIVE_WILSON_DYADIC_SIGNED_MOMENTS_AND_SWAP_COST_20261227_05D1FF.md) lines 35–94. A different sufficient goal is
$$
 P^+\!\left[(1_{G^-}\min(R,[B_u^+]_+))^{2k}\right]\le A_0^n B_0^k(k!)^2,
 \quad k=1,2,4,\ldots,\ k\le R.                                             \tag{2}
$$
Here $B_u^+$ designates the cut law. The positive part is applied to the unaltered signed quantity. Its mean contains reverse entropy. Centering the whole expression at zero by subtracting its mean would lose this cost. The actual Lean premise in §11 has all labels, pointwise variance inequalities and an additional oscillation integral.

## 3. P · A deep response survives on a genuinely occupied layer

**Proposition.** Take one slot and $R\ge 8$, $N>8R+8$, $\beta>0$. At every $R\le b\le2R+1$, the ordinary projection of $\psi_h(0)$ onto $Y_b$ is nonconstant. So is $K_b e^{s uC}/Z_s$ for either sign whenever
$$
 6s|u|>96\beta+2\log(1/\rho),\qquad
 \rho=\frac{8}{3\pi^3}\,16^{-3}.                                             \tag{3}
$$
In particular this holds at $s=1$ eventually for each fixed head and $\delta$, and uniformly for any fixed $s\ge s_0>0$ after its onset. At $b=R$ the conclusion survives the charge cut of §5. This does not assert a uniform size of the distant change.

### The injectivity test

Slice in time. For consecutive spatial fields $U,V$ and temporal links $g_x$, the kinetic factors are $\exp(2\beta\operatorname{Re}(g_x V_e g_{x+\hat i}^{-1}U_e^{-1}))$ on spatial edges $e=(x,i)$. Integrate $g$ and include a square root of each spatial Boltzmann weight at both ends to obtain $T$. On spatial gauge invariants this is $M K M$ where $K$ is the product convolution with kernels $\exp(2\beta u\cdot v)$ and $M$ the strictly positive spatial multiplier. This follows by changing $V$ by the spatial gauge. $K$ is positive and injective. Indeed its quadratic form expands into nonnegative multiples of the squares of all tensor monomial moments. For $\beta>0$ every degree occurs, and polynomials are dense on the finite product of spheres. The multipliers are bounded and invertible at each finite volume. Thus $T$ is self-adjoint with dense range on the invariant subspace. The integrated kernels here annihilate the noninvariant complement by independent gauge changes at their two ends.

For a multiplier $F$ on the first $l$ time bonds write $T_F$ for the integral across these bonds with $F$ inserted. Use $l=1$ for the site, $l=L$ for the full core. If the projection of $F$ on $Y_b$ were constant $c$, it would be constant on the full exterior by shielding. Fix both complete spatial slices at times $-b-1$ and $b+1$. Their joint density includes the remaining return kernel $T^{N-2b-2}$, strictly positive pointwise. Cancelling it gives
$$
 T^{b+1}(T_F-cT^l)T^{b+1-l}=0 .
$$
The kernels are continuous, so the a.e. identity extends to all endpoints. Injectivity on the left and density on the right imply $T_F=cT^l$. No uniform inverse or limit in volume has been taken.

### Two freely chosen links for the full signed core

Ignore the common deterministic exponential from centering. At the bottom slice choose spatial $x$ with $x_k=L-1$, $x_l=0$, other spatial coordinate zero. Vary just $U_1(x)$ and $U_l(x+\hat k)$. The first occurs in this one electric face and, for 112, also in $B$ at $x$. Its other possible magnetic base $x-\hat l$ lies outside. The second occurs only in this $B$, since its own base is beyond the $k$ face. Neither occurs in a transported magnetic face from the previous time, as there is no such time in the core. These checks use the actual positive core, without translating a source to the observation.

Fix any bottom field with $B=1$. For any remaining integration variables and terminal field, the signed contribution $\epsilon E_h(x)$ there is at most $8|\operatorname{Im}D|$. By choosing the first link one can make $\operatorname{Im}A=\epsilon v$ for a unit imaginary $v$ along $\operatorname{Im}D$ (arbitrary at zero). Then the second link sets $\operatorname{Im}B=-v$, even when $k=1$. The value is $8(1+|\operatorname{Im}D|)$. On the product of round caps of radius $1/16$ the loss is at most $8(2/16+2/16)=2$ by telescoping the changed factors. The gain is therefore at least 6. Each cap has mass at least $\rho$ by the radial Haar formula. In the Wilson weight only faces meeting the two links change, at total log loss at most $48\beta$. Other terms of the source are identical. The caps can be chosen **inside** the averaging over the two bottom values at each fixed choice of the other variables.

Consequently the averaged inserted kernel divided by its value at that bottom field is at least $\rho^2 e^{6 s|u|-48\beta}$. This statement alone needs a comparison to the averaged **ordinary** kernel. Its ratio to its value at the same field is at most $e^{48\beta}$. Thus the log oscillation of $T_{e^{sS}}/T^L$ on the two endpoint fields is at least $6s|u|-96\beta+2\log\rho$. This excludes proportionality under (3). The intervening powers of $T$ can attenuate this oscillation, which is why the bound does not transfer numerically to the exterior. This proof applies without time reflection positivity of the tilt. It tests a whole positive partition, with its genuine joint normalization.

### The site without any tilt

At unit bottom and top both magnetic faces are 1. A constant inserted ratio for raw $E_h$ would have to be zero. Put the top field at 1 and vary one bottom link $U_1(0)=\exp(\theta I)$ for a fixed imaginary unit $I$, initially keeping the other links at 1. In the kinetic integral $K(\theta)$, $\partial_\theta\log K=2\beta\,E[\operatorname{Im} A\cdot I]$ with the normalized conditional temporal law. The spatial multipliers cancel in that law. $K$ is nonconstant. To see this allow the varied link to be any quaternion $q$ and integrate $K(q)\operatorname{Re}q$ over it. The one-edge integral is a strictly positive constant times $g_0\cdot g_{\hat1}$, by rotation and the positive first moment at field $2\beta$. The remaining graph has a path joining these two sites without that edge. Expanding all its $e^{2\beta g_x\cdot g_y}$, each coordinate monomial integrates to zero or a nonnegative product of even moments. Taking the same coordinate on that path and in the dot product gives a strictly positive term. Conjugation invariance makes $K(q)$ a function of $\operatorname{Re}q$. There is some $0<\theta<\pi$ with nonzero derivative.

For 112, $B=\exp(\theta I)$, $D=1$, yielding a nonzero conditional mean. For 123, perturb the bottom link $U_l(\hat k)$ to $\exp(\zeta I)$ for small nonzero $\zeta$. Now $B=\exp(\zeta I)$, $D=1$, and the electric component stays nonzero by continuity. This contradicts the zero ratio for each head. Ordinary centering does not change nonconstancy.

## 4. P · A genuinely occupied closure and the failure of all-history decay

Let $J_b=4[(2b+3)^4-(2b+1)^4]$ be the number of positive links in one $Y_b$. In a direct first-layer experiment one can first reveal a spanning forest of its graph. Under either global invariant law the forest is product Haar and independent of any invariant statistic by successive unused vertex rotations. With the tree links set to one by a gauge choice the remaining link coordinates are the holonomies closing the tree paths, up to root frames. Thus §3 implies an actual nonzero response among these closures. It gives no guarantee that one prescribed plaquette alone realizes it. With earlier layers pinned one cannot rotate their endpoints freely.

Here is an actual late-history test for $b=R$. Use either $g=m$ or $g=\log z_u$ from §2. Write $\Delta_g=\max g-\min g>0$. Varying the links successively between extremizers gives one link with a change at least $\Delta_g/J_R$ holding all others fixed. The varying edge is tested with all the other links in place. It need not close a prescribed short loop by itself. Two points of $S^3$ can be joined by at most three successive chords of angular length $\pi/3$. For separation up to $2\pi/3$ use a common intermediate point at angle $\pi/3$ to each, and otherwise first move $\pi/3$ along a shortest arc. Thus a pair at dot product $1/2$ gives at least $\Delta_g/(3J_R)$. Independent rotations at the two endpoints of that link realize $SO(4)$ via left and right multiplication. Rotate the entire pair of configurations so the two values are vertices of $\{\pm1/2\}^4$ differing in one sign. The other link values of the pair still agree.

Take $M$ even rounds of fresh independent bits per real coordinate, success parameter $p_a=1/2+q_a/4$. On this link choose exactly half successes in each coordinate. On every other link take counts nearest its prescribed probabilities times $M$. These are admissible records even in a cycling order, each specified string having probability at least $4^{-4MJ_R}$ given any field. At fixed volume as $M\to\infty$ the other links concentrate at their prescribed values under the product likelihood with reference Haar. Indeed the limiting log likelihood is uniquely maximized there by strict Bernoulli KL. On the balanced link the likelihood is proportional to $\prod_a(1-q_a^2/4)^{M/2}$. Strict concavity in the squares makes its maximizers precisely the 16 vertices, equally weighted by symmetry. Concentration follows by a strict maximum gap outside any neighborhoods. The true uncut marginal density on the layer is continuous and strictly positive. It multiplies these limiting masses. At fixed other links its ratio over the last link is at most $e^{24\beta}$ under either tilt, since the source does not read that link. This applies also after fixing the earlier exact outer layers. At $b=R$ the observations can be made in the actual last layer, since its normalized interior response ignores all earlier observations. For a restricted experiment use earlier exact outer data satisfying the partial $G^-$ tests in §5. All first-layer values then satisfy $G^+$ eventually. In a first-layer-only cut experiment the extra marginal multiplier is in $[1-nq_c,1]$ by §5.

Let $p_* = e^{-24\beta}/32$. For the ordinary posterior and for the posterior reweighted by $z_u^\alpha$, $0\le\alpha\le1$, each of the two vertex neighborhoods has limiting lower mass at least $p_*$, using the geometric interpolation of the two densities. Shrink neighborhoods after taking the lower limit. It follows that
$$
 \liminf_M\operatorname{Var}_0(m\mid{\rm data})\ \ge\
 p_*^2(\Delta_m/(3J_R))^2,
 \qquad
 \liminf_M D_{\rm KL}(P_0^{\rm future}\Vert P_1^{\rm future}\mid{\rm data})
 \ \ge\ \tfrac12 p_*^2(\Delta_{\log z_u}/(3J_R))^2 .                        \tag{4}
$$
For the second assertion the remaining infinite readings recover the true layer by the strong law. Their density ratio is $z_u/E_0[z_u\mid{\rm data}]$. The reverse KL is the integral of $(1-\alpha)\operatorname{Var}_\alpha(\log z_u)$ by differentiating the posterior log moment, so use Fatou. The two witness records need not coincide. The small prefactor in (4) is explicit, while $\Delta_g$ is a finite-volume oscillation, not bounded from below uniformly here. This refutes decay to zero with reading count **uniformly over histories** even at fixed large cutoff. It does not refute a fixed positive budget or a paid stop. The balanced counts alone cost probability at most $2 e^{-M/32}$ since some coordinate has $|q_a|\ge1/2$. Edwin's two-atom Bernoulli example has the same mechanism, with central-count probability $\binom{M}{M/2}(3/16)^{M/2}$.

## 5. P · Exterior cuts, the real filtration and the four-coordinate screens

### Cut bookkeeping

Use the two charge tests of [05D1FF](SKYDIVE_WILSON_DYADIC_SIGNED_MOMENTS_AND_SWAP_COST_20261227_05D1FF.md) lines 58–68. Take $k_c=\lceil R^{1/4}\rceil$ or $\lfloor R/8\rfloor$, $v=6k_c^4$, $K_D=48((8+6\log50)/6+4)$, $q_c=(4R+1)^4 e^{-2v}$. In each translated annulus of bases $R+1,\ldots,2R-1$ take every contained translate of $\{0,\ldots,k_c\}^4$. Sum charges of the six increasing faces based in the corresponding smaller $\{0,\ldots,k_c-1\}^4$. $G^-$ requires all sums $\le K_D v/\beta$, $G^+$ twice as much.

The ordinary `joint_moment` of §11 and exponential Markov give $e^{-4v}$ per cube. When conditioning on everything outside a cube the crossing cost in the log density is $O(\beta k_c^3)$, by comparing any two exteriors and normalizing. The source reads no links there. One may condition also on a fixed first sphere. Only $O(k_c^3)$ bases and faces of the cube can be hit by that sphere, which costs $O(k_c^3)$ charge deterministically. Apply the ordinary moment to the fully free faces, comparing their free-link law to its ordinary marginal by the same surface count. This gives $\exp(-4v+O(\beta k_c^3))\le e^{-2v}$ eventually, for either sign, every $s$, every such sphere value. With several earlier outer layers held, require the sum of wholly frozen face charges in each cube to be at most the $G^-$ allowance. The still free bases are the rectangular intersection with the remaining ball. The crossing layer costs $O(k_c^3)$ again and there is a full threshold left for the free faces in $G^+$. These are positive finite Haar kernels. In particular
$$
 P_s((G^-)^c)\le n q_c,\quad
 P_s((G^+)^c\mid\mathcal F_j)\le n q_c\quad\text{on }G^- .
$$
The first bound is for the global tilted law, the second uses the given row. After a supported prefix the normalizer is reset. A change of posterior law by deleting mass $\eta$ changes a bounded mean by at most $\eta$ times its oscillation. Hence on $G^-$ the errors between the two versions of (1) are at most $D_* n q_c+2[-\log(1-nq_c)]$ for the sum, negligible at fixed tuple. Arbitrary further deletions have no tilted bound from this argument.

### Order and weights

Start with trivial data. Read the joint layers $Y_{2R-1},Y_{2R-2},\ldots,Y_R$ in that order. In a layer cycle deterministically over its $J=n J_b$ links and four coordinates, with fresh conditionally independent Bernoulli readings as above. At the countable end recover all its links. The next history includes this completion. Independent extra noises conditional on the recovered field carry no source information. At completed layers the ordinary site means and the log likelihoods equal the rows of (1). In the cut version all charge-cube coordinates outside the current interior have already been read. More distant unobserved links above $2R$ cancel. At intermediate times use the **actual** integrated posterior with likelihood of all bits already seen.

Write $\mathcal H_{i-},\mathcal H_i$ for before and after a bit. In this paragraph use $P_0,P_1$ for the common uncut pair or the common cut pair. Put $f_i=E_0[e^S\mid\mathcal H_i]/E_0 e^S$, $L_i=f_i/f_{i-}$, $M_i=E_0[X\mid\mathcal H_i]$. A bit at $b=R+j$ has weight $\omega_i=(j+1)/R$. Summation by parts gives
$$
 H=E_0 X+\sum_i\omega_i\Delta M_i,\qquad
 D_{\rm log}=\sum_i\omega_i\ell_i,\qquad \ell_i=-\log L_i .
$$
Use the corresponding cut superscripts throughout in that case. The ordinary initial mean is zero, and $|P^+X|\le D_* n q_c$. The terminal likelihood is $f_{0,1}$ of (1), never a product of the radius densities. With nontrivial initial data account for the initial log as well or reset the comparison. The entry initial term cannot be discarded in a global calculation.

### Independent screen checks

For signs of mean $c q_a$, clipping the raw estimate $\bar Y_a/c$ to $[-1,1]$ only reduces error. Conditional Hoeffding gives $8e^{-M c^2 r^2/2}$ for sup error above $r$ on one link. Conditional Markov on its posterior probability gives the stated division by $\varepsilon$. On the complement the trace of the conditional covariance is bounded by squared loss about the estimator, at most $4r^2+16\varepsilon$. For a common future kernel given just that link and log tilt $h(q)$ of Lipschitz constant $L_h$ and oscillation $A$, data processing gives reverse entropy at most
$$
 \log E e^{h-Eh}\le \frac{e^A-1-A}{A^2}L_h^2\operatorname{tr}\operatorname{Cov}(q).
$$
Use the integral remainder of the exponential, $\log x\le x-1$ and two independent copies to bound variance. The fraction tends to $1/2$. Other unread links may carry extra information, so the one-link application alone would miss their costs.

For the deterministic screen use the **unclipped** four-vector $z$ of empirical signs divided by $c$. Writing $\eta=(1-c)/2$, if $\|z-q_0\|_2\le t$ and the before-read prior dominates $e^{-M_0}$ Haar, the posterior tail outside radius $r$ around $z$ is at most
$$
 \frac{e^{M_0}}{\mathrm{Haar}(B_\rho)}
 \exp\!\left(-M c^2 r^2/2+M c^2(t+\rho)^2/[4\eta(1-\eta)]\right).
$$
Indeed the likelihood divided by its unconstrained binomial maximum is the exponential of minus $M$ times the sum of four forward empirical KL terms. Apply Pinsker above and the chi-square bound below on the cap. For chord radius $\rho\in(0,2]$ the cap mass is $(\phi-\sin\phi\cos\phi)/\pi$, $\phi=2\arcsin(\rho/2)$. With $c=1/2$ this is the actual experiment. A positive link occurs in six faces and these traces have range width 4. Thus here $M_0=24\beta$, whereas normalized trace at the same numerical coupling would give $12\beta$. The lower bound survives mixtures given other links or their readings, provided these are the same uncut laws and there is no own-link likelihood yet. Collect all own readings once. It need not survive hard restrictions or a core tilt reading this link. At a fitted history below, $c=1/2$ gives $t\le8\epsilon$ for a completed equal-count cycle. This screen is then useful for fixed radii and $M\gg\beta$. To resolve a vanishing radius one must shrink the fit tolerance as well. In a genuine one-link comparison with the other measured links integrated or fixed and with no direct source there, the two log marginal densities each have chord Lipschitz constant at most $12\beta$ by the same incident-face calculation. Their log ratio has $L_h\le24\beta$, $A\le48\beta$ before a hard cut. The prior-free variance argument can therefore pay an exponential in $\beta$ even in that one-link case. The next proof avoids this exponential and avoids multiplying Haar lower bounds over the layer.

## 6. P · Quantitative late-layer control in the interacting law

Let $\epsilon=10^{-5}$. At a history during one layer with $m\ge1$ full rounds and at most one further cycle in progress, every coordinate count $m_a$ lies in $[m,2m]$. Call the history fitted when, for each link, there is a unit quaternion $x_*$ with $|\hat p_a-p_a(x_*)|\le\epsilon$ for its four success frequencies. This is a measurable test of the past. For all histories with $m\ge M$ in all layers simultaneously the probability of ever failing is at most
$$
 8 R J_{\max}\frac{e^{-2M\epsilon^2}}{1-e^{-2\epsilon^2}},\qquad
 J_{\max}=\max_b n J_b .                                                     \tag{5}
$$
Use the true link as witness, condition on the field and sum over counts, without multiplying by the number of histories. This bound works under each original, tilted or charge-restricted field prior with that channel. No simultaneous coupling of the fields is required.

**Product reference.** On one sphere of unit quaternions for one link let
$$
 \Phi(x)=-\sum_a m_a[\hat p_a\log p_a(x)+(1-\hat p_a)\log(1-p_a(x))].
$$
On the ambient unit ball $mI/9\le\nabla^2\Phi\le2mI$, by differentiating the four terms. At the witness $\|\nabla\Phi(x_*)\|\le(16/3)m\epsilon$. A minimizer $y$ on the sphere satisfies $|y-x_*|\le18\|\nabla\Phi(x_*)\|/m$ by strong convexity and comparison. Its gradient is radial, of norm at most $37\|\nabla\Phi(x_*)\|\le m/32$. Using $y\cdot(x-y)=-|x-y|^2/2$ gives
$$
 m|x-y|^2/32\le\Phi(x)-\Phi(y)\le2m|x-y|^2 .
$$
For the probability proportional to $e^{-\Phi}$ against Haar this yields $E e^{c_0 m|x-y|^2}\le C_0$ for absolute $c_0,C_0$. Integrate the lower mass on a cap of radius $m^{-1/2}$ and the upper integrand against the radial Haar density, bounded by a constant times chord radius squared. Both integrals have order $m^{-3/2}$ up to fixed factors.

Take $\sigma$ the product of these likelihood-only probabilities over the current layer. If $g$ is separately $l_e$-Lipschitz per quaternion in chord distance, then
$$
 \log \sigma e^{t(g-\sigma g)}\le C t^2\sum_e l_e^2/m .                       \tag{6}
$$
For one factor, Jensen with an independent copy reduces to a symmetric difference. Its $2k$ moment is at most $k!(C l_e^2/m)^k$ by the preceding exponential-square bound. Expand the cosh and use $(2k)!\ge(k!)^2$. Reveal product coordinates successively and apply this estimate to the conditionally averaged functions. No Wilson independence is assumed.

**Restoring the interactions.** Given previous complete layers, integrate the uncut field off the current layer under either endpoint or any intermediate tilt. The resulting log density $g_s$ against Haar, excluding the current noisy factors, is separately $12\beta$-Lipschitz. A face trace changes by at most twice chord distance, at most six faces vary, and the full source is disjoint. Integrating positive weights preserves the ratio bounds, including at the first layer when no exterior is frozen. Hence the true current posterior is $e^{g_s}\sigma/\sigma e^{g_s}$. Put $U=\beta^2 J/m$. For any $r,s$ in the interpolation, their layer posteriors $\mu_r,\mu_s$ satisfy
$$
 \log E_{\mu_s}(d\mu_r/d\mu_s)^2\le C U,\qquad D_{\rm KL}(\mu_r\Vert\mu_s)\le C U .  \tag{7}
$$
Indeed the log second moment is the log-integral of $2g_r-g_s$ plus that of $g_s$ less twice that of $g_r$. Linear terms cancel, and (6) bounds the rest, using Jensen on the subtracted term. The same estimate holds against $\sigma$. By data processing this controls the remaining observations **through completion of this layer**, with equality of the entropy for full recovery. It does not control later interior layers. For example the uncut $D_{\rm KL}$ in (7) compares **two marginals of this layer**. Knowing one measured link generally leaves other links whose conditional distributions differ at the two endpoints. Plugging a one-link field bound into the full remaining-path entropy without this Markov check would be invalid.

For $Z=X$ or $S$, $g_{s,Z}=E_s[Z\mid\text{entry, completed layer}]$ is separately $12\beta\operatorname{osc}(Z)$-Lipschitz. Differentiate along the straight chord using linear extension of the incident traces, with $Z,S$ independent of the layer as functions of the field. The derivative is a covariance with the action derivative. Equations (6) and (7), Cauchy and the fourth centered moment under $\sigma$ give
$$
 \operatorname{Var}_{\mu_s}g_{s,Z}\le C e^{CU}\operatorname{osc}(Z)^2 U .        \tag{8}
$$
This is a projected variance at a fitted history, uniform in the source strength. The full posterior variance of $Z$ may be much larger.

### Simultaneous cut correction

For a cube's failure of its $G^+$ threshold call the event $A$. Under uncut laws at any prefix, even at completion, the local conditional likelihood of readings factors from the other links given the field and a realized history. The source is outside. The crossing log action has mixed oscillation at most $w=C\beta(k_c+3)^3=o(v)$, by counting faces meeting both sides. Comparing the normalized cube kernels at two exteriors and mixing bounds $P_s(A\mid\mathcal H)\le e^w P(A\mid\mathcal H)$ simultaneously. Held exact links reduce the set of free coordinates. The formula uses common finite-integral versions, and at countable ends exact recovered links. Ville's inequality under $P$ and the $e^{-4v}$ ordinary bound give, off mass $n(4R+1)^4e^{-3v}$, every past with
$$
 \sum_A P(A\mid\mathcal H)\le n(4R+1)^4 e^{-v},\qquad \xi=n(4R+1)^4 e^{-v+w}.
$$
The first bound follows by applying Ville at $e^{-v}$ to each cube and taking a union. The ordinary and tilted conditional losses are at most $\xi$. Also, averaged under the ordinary posterior of the completed layer, the tilted conditional loss **at completion** is at most $\xi$, by the same odds inequality at completion and the ordinary tower. This last comparison is important for reverse entropy.

Indeed let $p(y),q(y)$ be the two conditional retention probabilities there. The cut log inverse density of the layer changes by $\log(p(y)/q(y))$ plus the log ratio of entry retentions (tilted over ordinary). Where $q(y)\ge1/2$, the positive change from the first term is at most $2(1-q(y))$. Else its absolute value is at most $D_*$ on support, by the bounded range of the source for the two conditional laws. The ordinary layer mass of this latter set is at most $2\xi$. Reweighting the original log density by retention costs at most $2 D_*\xi$, since its absolute value is bounded by $D_*$. Thus (7) for ordinary-to-tilted KL gains at most $C(1+D_*)\xi$. For (8), write projected variance as total variance minus the minimum mean squared prediction error given the layer. Both infima can restrict predictors to the range of $Z$. Each changes by at most $\operatorname{osc}(Z)^2\xi$ upon retention. These estimates apply at the specified good pasts, not after conditioning the channel on future success. For $P^+$ the ordinary exception bound divided by $1-nq_c$ suffices.

For any fixed target choose $M$ large enough to make (5) exponentially small in $R$, and $U$ sufficiently small. Entropy of the current suffix costs $O(1)$ after $M\gtrsim\beta^2 J_{\max}+C_\epsilon(R+\log(RJ_{\max}))$ rounds. For both variance budgets of constant size take
$$
 M\gtrsim \beta^2 J_{\max}(1+D_*^2)+C_\epsilon(R+\log(RJ_{\max})) .
$$
At fixed tuple this is $O_{n,h,c}(R^{13}\beta^2)$ per coordinate. Constants can depend on the desired target and failure rate. To charge **all** such late suffixes with bounded total, multiply the first term by $R$ and use a budget of order $1/R$ for each suffix. All these readings exist in the countable experiment. This argument does not truncate the entry cost to zero.

## 7. P and C · Endpoint entropy, triangular discrimination and the signed price

### What the two reductions actually assume

At a bit write $p=P_0(B_i=1\mid\mathcal H_{i-})$, $q=P_1(B_i=1\mid\mathcal H_{i-})$. Both are in $[1/4,3/4]$. If the coordinate is $x_i$, then $q-p=(E_1 x_i-E_0 x_i)/4$ at that past. For a realized bit $B_i$, put
$$
 d_i=\operatorname{kl}(p\Vert q),\quad t_i=\operatorname{logit}p-\operatorname{logit}q,\quad
 a_i=\frac{\operatorname{Cov}_0(X,x_i\mid\mathcal H_{i-})}{4p(1-p)} .
$$
Then $\Delta M_i=a_i(B_i-p)$ and $\ell_i=d_i+t_i(B_i-p)$. This keeps the full signed sum over sites inside the covariance. In particular
$$
 B_u=E_0X+W+\sum_i\omega_i(a_i+t_i)(B_i-p),\quad
 W=\sum_i\omega_i d_i,\quad I=\sum_i\omega_i(p-q)^2,\quad
 2I\le W\le(16/3) I.                                                       \tag{9}
$$
Use conditional Pinsker and $\operatorname{kl}\le\chi^2$. At each history the expected **unweighted** remaining sum of $d_i$ is exactly the reverse KL of the remaining path conditional on that history. The weighted version is bounded by the supremum weight times it, and inside a dyadic weight band also bounded below by half the band upper weight times it. A nontrivial initial likelihood must be removed from the chain rule. For a bounded $[0,1]$ statistic at a general step, the squared mean change is bounded by $d_i/2$ using total variation, without the reverse inequality in general.

If predictable charges $v_i\ge0$ have $E_0[\sum_{j\ge i}v_j\mid\mathcal H_{i-}]\le C$ for every remaining prefix, then for $Q_i=\sum_{j\ge i}v_j$,
$$
 E_0[Q_i^k\mid\mathcal H_{i-}]\le k!C^k .
$$
Use $Q_i^k\le k\sum_{j\ge i}v_j Q_j^{k-1}$ and induction conditioning at $j-$. Consequently Edwin's KL test with $v_i=\omega_i d_i$ gives $E_0 e^{\lambda I}\le(1-\lambda C/2)^{-1}$ for $0\le\lambda<2/C$. Expected KL only at entry gives a first moment, without this induction.

For a general likelihood step $L_i$ define $\tau_i=\tfrac12 E_0[(L_i-1)^2/(L_i+1)\mid\mathcal H_{i-}]$. Apply Cauchy to $(L_i-1)(X_i-1/2)$ with weight $L_i+1$ to obtain the claimed squared mean bound. For $f_j\ge a f_{i-}$ on the entire suffix, $0<a\le1$ known at entry,
$$
 E_0\!\left[\sum_{j\ge i}\omega_j\tau_j\mid\mathcal H_{i-}\right]
 \le\frac{\Omega}{4a^2 f_{i-}^2}\operatorname{Var}_0(f_{\rm end}\mid\mathcal H_{i-}),\qquad \omega_j\le\Omega .
$$
Indeed the integrand for $\tau_j$ is $(\Delta f_j)^2/[2 f_{j-}(f_j+f_{j-})]$. Use orthogonality. The factor $1/4$ and the factorial bound $(1-\lambda C)^{-1}$ with this conditional budget are correct. A second improvement, even on a general common support, is
$$
 \tau_i\le d_i,\qquad
 D_{\rm KL}(P_0^{\rm remaining}\Vert P_1^{\rm remaining}\mid\mathcal H)
 \le\frac{a-1-\log a}{(1-a)^2}
     E_0[(f_{\rm end}/f_{\mathcal H}-1)^2\mid\mathcal H]
$$
when the terminal ratio is at least $a$. Indeed $(x-1-\log x)/(x-1)^2=\int_0^1 t/(1+t(x-1))\,dt$ decreases from the left, equals $1/2$ at 1 by continuation, and is at least $1/[2\max(1,x)]$. Integrate against the appropriate unit-mean likelihood. Thus with a floor one can lose only logarithmically as $a$ decreases by using the entropy chain rule. In the binary channel $L_i\in[1/3,3]$, so $\chi^2(P_{1,i}\Vert P_{0,i})/8\le\tau_i\le3\chi^2(P_{1,i}\Vert P_{0,i})/8$. No change of order in (9) results. The normalized variance is the forward chi-square of the future record. Late in the current layer it is $\le e^{CU}-1$ uncut by (7). A pathwise lower ratio for *every possible future* may still be tiny. Bounded source alone gives $a=e^{-D_*}$. Even a one-layer price from $6J$ incident faces only gives a guaranteed $a=e^{-48\beta J}$ by comparing two normalized integrals. Neither produces a constant budget. A high-probability lower test as in 604324 is not this pathwise condition.

**Infinite reading.** All physical densities at fixed cutoff are strictly positive with the same field support, also after the common cut. Conditional densities of finite records are bounded between $e^{-D_*}$ and $e^{D_*}$ after reset. Martingale convergence and bounded convergence for the logarithms give the endpoint chain rule on completion. Orthogonal sums pass in $L^2$ at fixed cutoff. Conditional monotone convergence gives the nonnegative charge bounds. For several layers argue in their order with the completed sigma-fields, or take increasing finite subsets in the actual ordered index set for the factorial inequality. One need not sample the next layer after a fictitious last finite bit. Unbounded general likelihoods require the corresponding entropy or square-integrability hypotheses. There is no passage to the continuum in this step.

### A floor-free alternative

Here is a useful replacement for the lower ratio and the second moment. In a group of consecutive bits assume at **every** live past that the remaining ordinary and tilted records have overlap
$$
 {\cal A}(\mathcal H)=E_0\left[\min(1,f_{\rm end}/f_{\mathcal H})\mid\mathcal H\right]\ge\varepsilon>0 .\tag{10}
$$
This is one minus total variation. Stop a segment when the likelihood divided by its segment-entry value first falls to $a=\varepsilon/2$ or below. The part of the overlap on hitting is at most $a$ by optional sampling of the density. Therefore conditional probability of no hit is at least $\varepsilon/2$. Restart at hits, so their expected number is at most $2/\varepsilon$. At a hit the likelihood multiplier is at least $a/3$, and on the last nonhitting segment at least $a$. A hit at a layer limit without an earlier crossing has no additional overshoot. Consequently
$$
 D_{\rm KL}(P_0^{\rm remaining}\Vert P_1^{\rm remaining}\mid\mathcal H)
 \le (1+2/\varepsilon)\log(6/\varepsilon)=:C(\varepsilon).                    \tag{11}
$$
For a single layer truncate at a finite horizon (projection increases overlap), then take limits. Across several layers restart on the ordered layers including their endpoints, using bounded sampling of the conditional densities. The needed tower at a countable end follows from bounded convergence. At a completion with a following layer the next pre-bit history includes that end. The chance of infinitely many hits vanishes by the geometric bound. A conditional normalized second moment $\le K$ alone at every past would give (10) with $1/(8K)$ by Paley–Zygmund at $1/2$. No deterministic lower ratio is necessary. Conversely bounded future reverse KL $D$ forces overlap at least $e^{-D}/2$ by Jensen for affinity and Cauchy applied to the smaller and larger densities. Thus **uniform** overlap is another form of the conditional cost at fixed constants. A principle for proving overlap without first bounding that cost is needed. Section 8 gives a candidate and rejects one implementation.

For predictable failure, stop before a bit whenever (10) fails for the full remaining group. The stopped future is a common projection of the original one, so (10) holds for that future on live histories. Previously stopped histories have no further cost. This uses the same policy as a function of the history under both laws. It does not condition on completing the experiment. A second stop for a site budget is permitted. Continue the underlying sampling so later groups have their original histories.

### A precise sufficient bridge

Split the actual observation into deterministic groups, each with weights $\le\Omega_g\le1$. On the retained steps require a conditional bound $C_g$ for the expected remaining $W$ of that group, and $V_g$ for the expected remaining
$$
 J_{\rm sign}=\sum_i \omega_i^2(a_i+t_i)^2 .
$$
Use stopped versions throughout. Require $\sup_g(C_g+V_g)\le K_0$ and $\sum_g(C_g+V_g)\le K_1 n$ with fixed constants. Require any stop to cost ordinary probability $\le C_{n,h,\delta}e^{-\gamma R}$ over the experiment. The charge cut and the noisy failure prices are in §§5–6. Excesses of the new budgets are **open**. Given (10) one may take $C_g=\Omega_g C(\varepsilon_g)$. With a conditional bound $A_g$ on $\operatorname{Var}_0(E_0[X\mid{\rm group\ end}]\mid\mathcal H)$ one can use
$$
 V_g=(32/3)\Omega_g^2 A_g+(256/9)\Omega_g C_g .
$$
Indeed the site innovation variance is $a_i^2p(1-p)$, $|t_i|\le(16/3)|p-q|$, and use (9). Directly testing the signed square can cost less. One option is at most $c_0n$ groups per dyadic band $\Omega_g=2^{-k}$, with $A_g\le A2^k$ and $\varepsilon_g\ge c\,2^{-\alpha k}$, $0\le\alpha<1$. The series with terms $2^{-(1-\alpha)k}(1+k)$ converges. For a separate late suffix per layer one can instead use (7)–(8) and their cut errors with the $1/R$ budget of §6. Simply requiring bounded cost per layer for $R$ layers would not suffice.

For the proof, the factorial estimate and entry conditioning give $E_0\exp(\lambda(W^*+J_{\rm sign}^*))\le\exp(2\lambda K_1 n)$ for $\lambda K_0\le1/2$ (positive $\lambda$, stars indicate stopped charges). Conditional Hoeffding gives $E_0\exp(tN^*-t^2 J_{\rm sign}^*/8)\le1$ for the stopped centered sum $N^*$ of (9), by iteration and Fatou. Cauchy with $t=2\theta$ bounds $E_0\exp(\theta(W^*+N^*))$ by the square root of $E_0\exp(2\theta W^*+\theta^2 J_{\rm sign}^*/2)$. Choose a fixed small $\theta>0$. Add the initial term and the failure probability in the tail. This proves a tail $A^n e^{-\theta y}+C_{n,h,\delta}e^{-\gamma R}$ up to $R$. By enlarging onset the second term is at most $e^{-\gamma y/2}$ there. Integration gives (2), using $(2k)!\le4^k(k!)^2$. No exponential of an unbounded post-stop score has been assumed.

The starred quantities agree with the original ones on a path without any stop. Their exponential estimates pass to the full path tail with one additive failure probability, regardless of its probability under the opposite tilt. For a field event intersect $G^-$ with $B_u^+<R$ for all signs and pay the endpoint tail by union. A smaller positive exponential on that event has expectation bounded by a fixed base to the power $n$. Transfer by §5. Arithmetic-geometric mean gives $P e^{-D_{\rm log}}\le1$ without renormalizing. Hölder at $\theta'/(1+\theta')$ then removes $D_{\rm log}$ from a bound at $\theta'$ on (1). Summing over signs bounds the integral on that event of
$$
 \exp\!\left[\sum_i\frac{2\theta' R^5}{(1+\theta')c_{h_i}}
 \left|R^{-1}\sum_{j<R}K_{ij,W}\psi_{h_i}(z_i)\right|\right],
$$ since $d|u_i|\ge2R^5/c_{h_i}$. This is the two-representative linear conclusion with adjusted constants. It neither proves 604324 (1) nor establishes the pointwise all-label Lean hypothesis.

## 8. P and C · A quantitative obstruction for normalized endpoint overlap

Fix any actual exterior history with common support. Let $\mu_0,\mu_1$ be the **reset** conditional field laws. For a first-layer or group test keep the same past in both replicas. Use $\Pi=\mu_0\otimes\mu_1$ and $\Pi'=\mu_1\otimes\mu_0$. Exchange the two cores by swapping all links based in the balls of radius $b_0=\lfloor 2R/3\rfloor$, leaving the exterior record untouched. Call the involution $\mathcal T$. Both the restriction and every past likelihood live outside these balls. The signed source exchanges exactly, including its centering. The two products of conditional normalizers are equal. Therefore
$$
 \frac{d(\mathcal T^{-1}_\#\Pi')}{d\Pi}=e^{-L_{\mathcal T}},\qquad
 L_{\mathcal T}=\beta\left(\sum_{\rm both}D_p^{\rm after}-\sum_{\rm both}D_p^{\rm before}\right).
$$
Every future observation of the first exterior has overlap at least $E_\Pi\min(1,e^{-L_{\mathcal T}})$ by projection and the common noise kernel. This is a genuine sufficient lower certificate. It is also **exponentially small in area** at every such entry for $\beta\ge1$. Here is a direct affinity argument. Large KL by itself would not imply this conclusion.

On the negative face in direction 3 select inner and outer pairs of direction-0 links at $-b_0,-b_0-1$ with matching three other coordinates in $[-\lfloor b_0/2\rfloor,\lfloor b_0/2\rfloor]$, spaced by 3 in each. There are at least $m_0=n\lfloor b_0/3\rfloor^3$ pairs, with no face joining distinct pairs. Condition on both configurations off the selected links of the first one. Under $\Pi$ the pairs factor, and each law after orthogonal frame changes is
$$
 \mathrm{const}\cdot\exp(2\beta x\cdot y+a\cdot x+b'\cdot y)\,dx\,dy,\qquad
 |a|,|b'|\le10\beta .
$$
There is one common face. Under the pulled-back comparison law even the two members of each pair factor, since they lie in different replicas after exchange. No held weight, source or charge indicator reads these pivots.

For completeness the following uniform bound uses the transverse calculation in [05D1FF](SKYDIVE_WILSON_DYADIC_SIGNED_MOMENTS_AND_SWAP_COST_20261227_05D1FF.md) lines 188–215 with an extra symmetrization. Write $\mathrm{Aff}$ for the integral of the square root of the two densities multiplied. For the one-site field $h$, density $p_h\propto e^{h\cdot q}$, let $Z(z)$ be its integral at $|h|=z$, $v(z)=E s^2$ for one transverse coordinate and $t$ the axial coordinate. Rotation integration by parts gives $Et=zv$, $1=4v+z E(ts^2)$ and $z E s^4=3 E(ts^2)$. Thus $v\ge1/(4+z)$. Also $v=(1-E t^2)/3$ decreases since the law of $|t|$ has increasing score $|t|\tanh(z|t|)$ up to a constant. Differentiating $v$ gives $E(ts^2)\le z v^2$, whence $E s^4\le3v^2$ including the Haar limit.

Reflect the orthogonal complement of $\operatorname{span}(a,b')$ by $J_0$ and fix that span. The pair law is invariant under simultaneous reflection. In maximizing affinity against a product law one cannot simply assume its second marginal $Q$ invariant. Cauchy in $x$ first gives an upper bound on squared affinity of
$$
 E_x\mathrm{Aff}(p_{b'+2\beta x},Q)^2 .
$$
This expression is concave in the density of $Q$, by expanding the square as a double integral of geometric means, and unchanged by reflecting $Q$. Thus averaging $Q$ with its reflection can only increase it. Singular parts give no benefit. For invariant $Q$, project $\sqrt{p_h}$ onto the reflection-invariant subspace. The squared affinity is at most
$$
 (1+\mathrm{Aff}(p_h,p_{J_0h}))/2
 \le[1+\exp(-2\beta^2|\operatorname{proj}_{\operatorname{span}(a,b')^\perp}x|^2/(4+12\beta))]/2 .
$$
Use $h=b'+2\beta x$, the ratio $Z(|(h+J_0h)/2|)/Z(|h|)$ and $(\log Z)'=zv$. To average, condition on $y$ and take a direction in the reflected space transverse to $a+2\beta y$. Its coordinate $s$ in $x$ gives $T=2\beta^2s^2/(4+12\beta)$, $ET\ge1/128$, $ET^2\le3(ET)^2$. Hence $E(1-e^{-T})\ge E[T/(1+T)]\ge(ET)^2/(ET+ET^2)\ge1/131$. The upper bound for the pair affinity is $\sqrt{1-1/262}$.

Multiply on the conditional products and integrate against the geometric mean of the remaining marginals, whose integral is at most one. This proves
$$
 E_\Pi\min(1,e^{-L_{\mathcal T}})\le \mathrm{Aff}(\Pi,\mathcal T^{-1}_\#\Pi')
 \le (1-1/262)^{m_0/2}\le e^{-m_0/524}.                                  \tag{12}
$$
The result is uniform in the coupling above one, the fixed exterior, every sign, $s$ in place of 1, and either cut convention. Already at $s=0$ the **observed** overlap is 1. Thus (12) rules out this acceptance certificate for (10), not the overlap of the observed laws. It also shows why integrating the annular degrees of freedom before comparison could matter.

## 9. P · What occupied short cycles can and cannot hide

### Physical first step with the original deep site

One may put an elementary plaquette on the face of $Y_R$ at coordinate $x_3=R+1$, with directions 0,1 and other coordinates zero at the base. Reveal three edges first in a direct layer experiment. They form a tree. The first invariant closure is the real part $T$ of the plaquette. Conditioning on the three edges alone leaves the law of every jointly invariant statistic unchanged under either global endpoint, including the cut. With the oriented product of the three edges known, $T$ is a unit linear functional of the closing quaternion. At the first fresh four coordinate bits of that link, at least one of the four **marginal** site covariances in absolute value is at least $|\operatorname{Cov}_0(X,T)|/8$, by Cauchy and the factor $1/4$. For a chosen marginal read the other fresh bits must still be unobserved. The analogous lower bound for the largest absolute $q-p$ over these marginal choices is $|E_1 T-E_0 T|/8$. These are exact low-degree signed tests. They do not evaluate a conditional covariance after other readings.

There is a concrete obstruction to replacing their integrands by absolute values. For $T$ and for either **unscaled raw** site head $F=E_h(0)$, under $P$,
$$
 E_P\big[|F-c|\,|T-c'|\big]\ge c_0\beta^{-2}                                \tag{13}
$$
for arbitrary deterministic offsets and $\beta\ge1$, with an absolute $c_0>0$. Here and below constants denoted by $c_0$ can differ. The same holds at a tree-only entry for invariant quantities. A proof follows.

Condition away all but the two site pivots $\xi=U_0(\hat1)$, $\zeta=U_k(\hat0+\hat l)$ and the closing link. No face contains two, so they are independent given the rest. Each quaternion has a linear field of norm at most $12\beta$. The imaginary vectors of the electric and the transported magnetic face are rank-three orthogonal projections of the two pivots after orthogonal changes. The present magnetic face is fixed. Each covariance dominates $(4+12\beta)^{-1}$ times projection onto a plane in three dimensions by §8. The planes intersect. In the variance of $F$ the centered bilinear term is orthogonal to the linear terms, giving at least $64/(4+12\beta)^2$.

For the closing link a scalar projection has variance at least $c/(1+12\beta)^2$ in **every** direction. To check the axial direction at $z\ge1$ the density of $y=z(1-t)$ on $[0,2z]$ is proportional to $e^{-y}\sqrt{y(2-y/z)}$. Both $[1/8,1/4]$ and $[1/2,3/4]$ have probability bounded below by a constant from comparison with the integral of $e^{-y}\sqrt{2y}$. Use continuity on $[0,1]$, the transverse bound, and axial symmetry. The same density bound gives fourth central moment $O((1+z)^{-4})$ axially and $O((1+z)^{-2})$ transversely. Hence a scalar projection has fourth central moment at most an absolute constant times its squared variance by decomposing into these directions. For the head use the same fact on the two independent centered linear terms and the bilinear term. For clarity, whiten the two pivot vectors by their positive covariance matrices. Their fourth norm moments are bounded in fixed dimension by the scalar estimate. A centered bilinear form then has fourth moment at most a constant times the fourth power of its coefficient's Frobenius norm, and its variance is the squared norm. This proves the same fourth-moment comparison for $F$. For either variable $V$, interpolation or two independent copies now give $E|V-c|\ge c_1\operatorname{sd} V$ for every offset (apply interpolation to $V-V'$). Multiply conditionally to prove (13). For offsets within the ranges the cut or deletion of $O(e^{-\gamma R})$ mass changes (13) only by that order. General offsets can first be clipped.

Thus with $X=d u\psi_h(0)$ the absolute product costs at least order $R^5/\beta^2$ for **both signs at true separation**. It cannot be an order-one substitute for the signed covariance. For the normalized partition term an equally literal obstruction is
$$
 E_0[\,|e^S/Z_1-1|\,|T-E_0T|\,]\ \ge\ c/\beta
$$
in one slot at late levels, with the corresponding normalizer under restriction. To verify it, at every exterior of the enlarged core there is an abelian maximizing pattern. Use angles $\theta_0=0$, $\theta_1=-(-1)^{x_0}\pi/4$, $\theta_l=-\epsilon(-1)^{x_0}\pi x_k/2$, zero otherwise on that enlarged cube. The electric, present and transported angles are $(-1)^{x_0}(\pi/2)(1,-\epsilon,\epsilon)$, also for $k=1$. In caps of radius $1/R$ the raw signed head is at least $16-C/R$ throughout. At most $12d$ specified links cost $O(d(\beta+\log R))$ in minus log mass by the conditional Haar lower bound. Thus the raw partition is at least $\exp((16-C/R)d|u|-O(d(\beta+\log R)))$. Centering cancels. Under the ordinary conditional core law given all links outside the enlarged cube the event $\sum\epsilon E_h>8d$ has probability exponentially small in $d$ at large $\beta$. Indeed $|E_h|\le 8D_{01}+4D_{kl}+4D_{kl}(x+\hat0)$ by $|\operatorname{Im}P|^2\le D_p$. Use `joint_moment` on the distinct faces, with bounded multiplicity, and $O(\beta L^3)$ log comparison to an arbitrary frozen exterior. This gives $\exp(-c\beta d+O(d+\beta L^3))$. On the complement the ratio is below $1/2$ eventually. Integrate the scalar absolute deviation as in (13), or use boundedness of $T$ and the negligible exception. This argument also proves that the **full** likelihood ratio can be disastrous while the projected ratio may be benign. The gain sought in (1) comes from integrating out the core *before* taking magnitudes.

### A local observable on the real exterior of 604324

Move only the **diagnostic** head to $x=(j,-b,-b,-b)$, $|j|\le b/2-3$, $R\le b\le2R-1$. Write $F=E_h(x)$. Each stencil link $X_e=U_{d'}(w)$ has a spatial $\nu\ne d'$ with $w_\nu=-b$, since its base shifts at most one spatial coordinate. Choose the smallest such $\nu$. The corresponding exterior pin is
$$
 V_e=U_\nu(w-\hat\nu)^{-1}U_{d'}(w-\hat\nu)U_\nu(w+\hat d'-\hat\nu).
$$
All pins are distinct, and the normal transporters are not selected edges. Each selected edge enters just one crossing face, with trace $2\langle X_e,V_e\rangle$. At fixed other exterior links this is a product Haar coordinate change. Write $\kappa=2\beta$, $r_e=\langle X_e,V_e\rangle$ and $B_{\rm out}$ for the **full exterior-only log action** involving the selected edges. The pin-dependent density at fixed inner links is proportional to
$$
 e^{B_{\rm out}(V)} e^{\kappa\sum_e r_e}.
$$
Dropping the first factor would test an artificial boundary law. No derivative of a cut indicator is taken.

Let $i=(e,a)$ for the three imaginary units $I_a$, let $L_i$ differentiate $V_e\exp(t I_a)$, and $t_i=\langle X_e,V_e I_a\rangle$. Write $F(V)$ by substituting the transported pins for each distinct link using the ambient polynomial with quaternion conjugates for inverses. Let $F_i,F_{ij}$ be its ambient first and second differentials in those tangent vectors held fixed **during evaluation of the differential**. Repeated occurrences of one link are differentiated together. Put $B=B_{\rm out}$ in the next display only and $\mathcal L_{ij}=(L_i L_j+L_j L_i)/2$. The following observable uses only exterior links,
$$
 T_{\partial}=F(V)-\frac{e^{-B}}{\kappa}\sum_i L_i(e^B F_i)
 +\frac{e^{-B}}{2\kappa^2}\sum_{ij}\mathcal L_{ij}(e^B F_{ij})
 +\frac1{2\kappa}\sum_i F_{ii}.                                             \tag{14}
$$
In (14) the derivatives act also on the frames inside the coefficient functions. For any integrable pin-independent tester $Z$ on the uncut law, including the tilted laws with the deep core, Haar integration by parts gives exactly
$$
 E[Z T_{\partial}]=E\left[Z\left(F(V)+\sum_i F_i t_i+
 \tfrac12\sum_{ij}F_{ij}t_i t_j+\tfrac1{2\kappa}\sum_i F_{ii}(1-r_{e(i)})\right)\right].
$$
The symmetrized second derivative of $\sum r_e$ is $-\delta_{ij}r_{e(i)}$. This explains both the sign and diagonal correction.

Let $Q$ sum the charges of the head's faces including the upper magnetic face, all selected crossings and the exterior faces in $B$, a bounded number. The bracket differs from $F(X)$ by at most $C(Q^{3/2}+Q/\beta)$. Indeed $\sum|X_e-V_e|^2\le Q$, the radial displacement at each edge is $r_e-1=-|X_e-V_e|^2/2$, and $|F_i|$ and the full gradient at $V$ are $O(\sqrt Q)$ since the two imaginary factors at $X$ are that small and the polynomial has bounded derivatives. Taylor to second order gives the asserted error. Moreover $|T_{\partial}|\le C(Q+\beta^{-1})$. Use $|F(V)|\le C Q$, $|L_i B|\le C\beta\sqrt Q$ from trace derivatives, and $|L_i L_j B|\le C\beta$. All constants here are absolute for the two fixed stencils.

Under the ordinary torus `joint_moment` gives $E Q^j\le C_j\beta^{-j}$ for fixed $j$. The bracket error is $O(\beta^{-3/2})$ in $L^2$ and $T_{\partial}$ is $O(\beta^{-1})$ there. Use $Z=F-PF$. The pivot calculation in (13) bounds $\operatorname{Var} F$ below by $64/(4+12\beta)^2$, and the charge estimate bounds it above by $C/\beta^2$. Hence $\operatorname{Cov}(F,T_{\partial})=\operatorname{Var}(F)+O(\beta^{-5/2})$. Exterior shielding and Cauchy give
$$
 c/\beta\le\operatorname{sd}_P E_P[F\mid Y_b]\le C/\beta                      \tag{15}
$$
for all sufficiently large $\beta$ in the stated regime. To use only $Y_b$, take the ordinary projection of (14) onto $Y_b$. Its covariance is unchanged by shielding. The same bounded layer test transfers to $P^+$ and further ordinary deletions of exponentially small mass by the mixture identity. This is an order estimate. It does not verify a numerical Gaussian coefficient. The exact identity also holds with a deep tilt, but uniform local $Q$ moments of that size under the tilted law were not used or proved.

**A weaker tilted floor.** For $B_p\le12$ pins, normalize the inside law with the selected crossings removed to $\mu$, retaining the chosen signed core tilt. Write $H=F/64$, $|H|\le1/4$. Integrating the normalized kernels $k_\beta(X,V)\propto e^{2\beta X\cdot V}$ in the pins gives a product convolution. On polynomials of the stencil's fixed multidegree this operator preserves the space and converges in norm to the identity as $\beta\to\infty$ by concentration at its center and finite dimensionality. Thus there is an inverse image $H'$ of $H$ of norm at most $1/2$ eventually. The two pin mixtures with densities proportional to $(\mu\prod k_\beta)(1\pm H')$ give inner laws $(1\pm H)\mu/(1\pm\mu H)$. Their means of $H$ differ by $2\operatorname{Var}_\mu H/(1-(\mu H)^2)\ge c/\beta^2$ by the same pivot calculation with some faces deleted. Relative to the true tilted pin law each mixture has density at most $3e^{24\beta B_p}$ by the exterior-only action. By Cauchy about the true pin mean the standard deviation of the row is at least $c e^{-12\beta B_p}/\beta^2$ conditional on the other exterior, hence also globally. This is a polynomial-in-$R$ lower bound up to logarithms at the two-loop scale. At $b=R$ after the common cut, transfer the uncut bounded row as a test under its own tilted law, using §5 and the exponentially small covariance error. A mere small ordinary deletion does not guarantee small tilted deletion. The stronger all-test obstruction of 604324 lines 197–247 uses $\lfloor R/\log^2 R\rfloor$ stencils spaced by four and two retained backgrounds. Its detector can depend on the remaining exterior. Neither that detector nor (15) moves the true core to distance one in (1).

## 10. C/O · A ring test that would suffice, and what each alternative buys

### Integrate before exchanging

Here is a specific sufficient input with the normalizers removed **by exchange**, retaining the posterior laws. It is stronger than necessary. Use the original joint ordinary and signed posterior at the given past as in §8. Let $A$ contain links based inside the joint balls of radius $\lfloor3R/5\rfloor$, $B$ those outside the balls of radius $\lfloor4R/5\rfloor$. Integrate all intermediate links with probability Haar and the exponential of the Wilson terms involving the intermediate region. Denote the resulting positive ring integral by $\Xi(A,B)$. Terms entirely in either retained part can be kept on that side. The resulting laws have densities of the form
$$
 {\rm const}\cdot e^{W_A(A)+W_B(B)}\,\Xi(A,B)\,e^{sS(A)} .
$$
Use $s=0,1$ at the endpoints. All prior noise likelihoods and charge restrictions go into the $B$ measure. Exact held links use the corresponding fixed-coordinate kernel. No source term occurs in $\Xi$. Common support suffices. For two draws put
$$
 L=\log\frac{\Xi(A,B)\Xi(A',B')}{\Xi(A',B)\Xi(A,B')},\quad
 r=\tanh(L/2),\qquad \Pi_{ij}=\mu_i^{AB}\otimes\mu_j^{AB}.
$$
The swap now exchanges just $A,A'$. Its normalized ratio for the reversed endpoints is $e^{-L}$, including at arbitrary held pasts. The following are **missing Wilson estimates** to try at those early histories, before seeking the full signed score.

* Under $\Pi_{01}$ prove $\Pr(L\le l_g)\ge p_g$ with $l_g\ge0$, $p_g e^{-l_g}\ge\varepsilon_g$ at the prices of §7. This implies (10) for the future group by integrating $\min(1,e^{-L})$. It tests a one-sided quantile of an integrated four-point ratio on the actual two posterior draws. A uniform absolute bound at all four boundaries is unnecessary. Replacing the ring integral by a sharp interface is ruled out for this certificate by (12).
* Under $\Pi_{00}$ let $\Pi_*=(\Pi_{00}+\mathcal T_\#\Pi_{00})/2$ for the new swap. Let $B_\partial,B'_\partial$ denote just the outer links incident to the ring factors in $\Xi$. It suffices to prove
$$
 \frac12 E_{\Pi_*}\left[
   \left(E_{\Pi_*}[r(X(A)-X(A'))\mid B_\partial,B'_\partial]\right)^2
                   \right]\le A_g .                                         \tag{16}
$$
One can condition also on a chosen subset of the inner coordinates to devise a stronger test. In (16) the **difference and the signed response stay inside the integral**. The entry histories are fixed parameters. For any centered future statistic $F$ of unit variance, include the common future noise kernel given $B$ in both replicas. Then
$$
 \operatorname{Cov}_0(X,F)=\tfrac12 E_{\Pi_*}[r(X-X')(F-F')].
$$
Indeed the integrand without $r$ is odd under the swap, and $d\Pi_{00}/d\Pi_*=1+r$. Given the two outer contact layers the remaining $B$ coordinates decouple from the $A$ factors also in the symmetrized law. Project onto the contact layers in the first factor. The second factor has second moment 2 since the swap leaves the $B$ pair fixed. Cauchy and the conditional projection characterization yield the $A_g$ bound of §7. In fact for just these contact layers the inner expectation is the difference of the two conditional site means, by the same swap identity. This explains the limitation of (16). It moves the task to a closer **different** sphere with the true posterior exterior distribution. By itself it is no decay estimate. Replacing it by the unprojected second moment of $r(X-X')$ would demand extremely small exchange error on a source of oscillation $O(nR^5)$.

For either test an additional common predictable failure must be paid under the ordinary experiment to $C_{n,h,\delta}e^{-\gamma R}$. A deterministic $O(1)$ price on a whole tuple cannot be inferred by multiplying per-slot conditional overlap lower bounds of size $c<1$. Before the first complete layer the common torus denominator and posterior generally correlate the slots. The first test may instead be tried one group at a time. For the late suffixes use §6 directly. Earlier group ends have to be analyzed in the actual order, even if intervening late suffixes have already been priced. There is no claim that (16) is the weakest possible site condition. The direct signed $J_{\rm sign}$ test in (9) permits more cancellation.

### Other routes compared on the actual scales

| Route | What survives | Remaining cost or failure |
|---|---|---|
| Sequential tilted failure | For $A\in\mathcal H_i$, $P_1(A)=E_0[1_A f_i]$. For field retention use the conditional ratio in §2. A first failure measurable before a bit can be deleted under the ordinary law for (2). | A change to the **restricted prior** also changes the tilted denominator. Charge failures are paid by §5. A global inverse moment or unproved tilted rarity of a new event cannot be inserted. |
| Localized future partition | With finite whole-layer steps $i=1,\ldots,R$, let $h_i,l_i$ now be the accumulated site mean and log density at that step and $w_i=(R-i+1)/R$. The exact future exponential of $t w_j(\Delta h_j-\Delta l_j)$ summed from $j=i$ is $e^{-tw_i(h_{i-1}-l_{i-1})}E_0[\exp((t/R)\sum_{j=i}^R(h_j-l_j))\mid\mathcal H_{i-}]$. | This is an integral of inverse powers of every remaining projected density. The global tilt is unchanged. The crude site price in the exponent is $O(tnR^5)$, which even the $e^{-cR^4}$ large-cube estimate cannot pay by this bound. For a cap at $R$, failure costs at most $e^{tR}P_0(\mathrm{failure})$. |
| Interpolated score | $\partial_s p_i(s)=\operatorname{Cov}_s(B_i,S\mid\mathcal H_{i-})$ by differentiation of the normalized posterior. The total predictable bracket of the posterior martingale has expected remainder equal to the conditional variance of the final projected score. | This requires changing measure with $s$. The full source variance or a fixed-order inverse moment of the entire observed likelihood can cost more than the goal. The endpoint version in §7 bypasses the interpolation for the likelihood part. The B62FC9 provisional large-source integrated variance price $O((nd/a)(aR)^{-1/40})$ on $[a,2a]$ still grows at fixed $a$. |
| Fixed-height 604324 | Under its hypothesis the site and lower-density tests on all first spheres give a common good event for the tuple by separation and $P e^S\le\prod_i M_{u_i}$. Nesting and Jensen transfer them to the radius average. | In reverse, an order-one expected KL, overlap or exponential tail does not force a fixed height with exceptional probability $e^{-\gamma R}$. For example the sufficient squared-range budgets of 604324 lines 289–300 are $O(R^{-11})$ for the unscaled site and $O(R^{-1})$ for the log. They require a separate **all-row** outer price. (4) addresses only uniform decay with reading count. |

For clarity on the first-failure inequality in the manual note, with increments $Y_i$ and predictable $G_i$, decompose at the first bad past $E_i$. The exact contribution is $E_0[1_{E_i}e^{\sum_{j<i}Y_j}\mathcal H_i]$, where $\mathcal H_i$ here denotes the future exponential just described. Hölder with $p,q>1$, $1/p+1/q\le1$ gives the factor $P_0(E_i)^{1-1/p-1/q}(E_0[1_{E_i}\mathcal H_i^q])^{1/q}$ times the $L^p$ prefix bound. Enlarge the indicator only inside that prefix moment to the earlier good set. Backward conditioning then needs the $p$ bounds only at good pasts. With global one-step bounds $e^{b_j}$ at 1 the future factor can instead be replaced by $e^{\sum_{j\ge i} b_j}$ and the probability power by $1-1/p$. For a retained exponential the all-good product can be bounded without pricing the discarded future exponential. The site and normalized logs in the display are required with their true initial values.

### Scalar check kept separate

With a fixed unit $q$, two independent unprojected, fresh, four-coordinate blocks for $q,\bar q$, one sign per coordinate of mean $q_a/2$ before conjugation and each estimate twice that sign, the real product is a sum of four independent terms with means $q_a^2$ and second moments 16. Its conditional mean squared error around 1 is $64-\sum_a q_a^4$. This gives 63 on an axis, 63.75 at four equal components in magnitude, 63.5 after Haar averaging ($E q_a^4=1/8$). Counts, conditioning and independence are essential. Neither a stopped completion event nor reuse of noise nor an arbitrary retained joint law inherits the formula. It is unused in §§3–9.

## 11. S · Source and obligation ledger

Paths in the table are under `LEAN/aperanton/Aperanton/`. All displayed source references are to the opening pin. These are readings of declarations and hypotheses, with no new kernel or axiom verification.

| File | Lines and role |
|---|---|
| `LatticeGaugeModel4D.lean` | 334–342, 469–472, 499–503, 566–576, 604–611, 654. Fundamental trace, links, oriented word, gauge action, positive log weight and Haar law. |
| `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` | 162–178, 456–464, 4696–4708. `icnrCurvQuadCovDerivRem`, closed-loop combination and `canonicalReflWiredPUV`. |
| `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` and `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` | First 329–335, 369–381, 714–757. Second 913–919, 1743–1758. `wiredExponent`, `idcRawField_loopChannel`, mixing and late powers. |
| `TwoLoopRescaledSchedule4D.lean` and `SignedWilsonIntervals4D.lean` | First 144–153, 246–264, 439–442. Second 125–128, `ColdSchedule`. |
| `UVCompositeOperatorLocalization4D.lean` | 369–374, 501–508, 522–527, 925–944, 2424–2444. `ballLinkPred`, normalized `ballCondExpect`, positivity, `annulusCondCentred` and radius. |
| `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` | 61, 75–79, 109, 146–160, 440–444. `joint_moment` applies before the conditional comparisons, with twice doubled sides and coupling at most the side. |
| `MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean` | 342–352, 367–375. `coreSum`, `coreOsc` and `card_mul_annulusCondCentred`. |
| `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` | 124–137, 476–482, 704–716, 766–794, 807–840. `sourceSum`, `jointExcessVar`, `coreBoxAt`, `boxTilt`, `JointExcessVarianceHyp` and `jointMomentClause_of_jointExcessVariance`. Fixed constants before $n,\alpha,\delta$, exceptional coefficient then eventually every placement. One field event must cover all radii, signs, and $s\in[0,1]$ with pointwise excess $\ge-n C_v$, an exponential integral of the absolute core oscillations $\le D^n$ and exceptional mass $\le C_{\rm lf}e^{-\gamma R}$. |
| `MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D.lean` | 339–349. `torusTiltMean_jointExcessVar` assumes continuity, plaquette containment, disjointness and localization. Its mean identity does not give the pointwise bound. |
| `EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean` | 1610–1615, 1644–1667. `su2_complete_of_cold_schedule_on_scalar_loop_rows` takes the cold and tower premises. The binary choices precede the two towers and the implication with the wired input. |

**Prior material checked as paper.** The local [59B7CE handoff](SKYDIVE_CLAUDE_HANDOFF_AXIAL_WILSON_AUDIT_20261227_59B7CE.md) §§2–6 contains the axial forest, occupancy, reading and scalar conventions. The 14 source blobs from it matched at this opening. The 12 module paths in the table also matched the working copies when rechecked with HEAD at `a70d150717b64d7cfdb4d991653ffe0c0cd0356b`. All citations use the opening snapshot. [604324](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md) §§2–6 supplies the geometry and adverse comparator. [05D1FF](SKYDIVE_WILSON_DYADIC_SIGNED_MOMENTS_AND_SWAP_COST_20261227_05D1FF.md) §§2–5,8 supplies the conventions and exchange calculation. [6A12E4](SKYDIVE_WILSON_OBSERVED_SCORE_AND_HELD_TILTS_20261227_6A12E4.md) §§3–7,12 treats stopped records and transport. [C76E8D](SKYDIVE_WILSON_PROJECTED_VARIANCE_AND_READABLE_FLOORS_20261227_C76E8D.md) §§4,7–9 gives the fixed-offset and earlier suffix comparisons. [B62FC9](SKYDIVE_WILSON_HIDDEN_VARIANCE_AND_EARLY_READINGS_20261227_B62FC9.md) §§4–7 remains provisional. No PDF or executable checks from the external axial manuscript are certified here.

The two manual files reread were [predictable bad boundaries](DOCS/SKYDIVE_PREDICTABLE_BAD_BOUNDARY_TRANSFER_20261227.txt), SHA-256 `2CD769F82861C7EE32CB8A3A49E11F176F3775E9651E6DBFCF0ACE06AB8C340D`, and [posterior energy](DOCS/SKYDIVE_POSTERIOR_ENERGY_REDUCTION_20261227.txt), SHA-256 `16D80B7CD7385F89323262E56CC617CCFB8DDDC9AC8F988951163150F7574CCD`. The KL, triangular, balanced-history and deterministic-screen refinements were supplied separately in conversation.

[Dependency status](DOCS/STATUS_OF_THE_DEPENDENCY_CHAIN_2026-12-26.md) lines 65–79 and 107–116 and [the central-field desk page](DOCS/THE_CENTRAL_FIELD_OF_THE_TWO_ELECTRIC_MAGNETIC_HEADS_2026-12-26.md) lines 14–46, 58–76, 90–94 flag possible dimension-four mixing. The latter explicitly lacks a uniform remainder at physical radius. The one-loop table is a reason to test the power, not a refutation on this evidence. A proved divergence of $R^{10}\operatorname{Var}(\text{ordinary annulus projection})$ along the actual sequence would contradict a fixed exponential budget plus exponentially rare exceptions by boundedness. Neither the nonzero finite-volume change nor the nearby lower bound here proves that divergence. No exponent or tower was changed.

**Next decision for master.** Try the integrated $\Pi_{01}$ quantile and a signed contact calculation in (16) at empty and early histories of a fixed tuple, starting with one slot. Compare with the necessary variance test above. Do not extrapolate backward from (7)–(8), pay for a hidden swap by its absolute action alone, or infer a common continuum limit from a finite posterior calculation. A proof for all labels, the independent cold and tower inputs, OS reconstruction, nontriviality and a physical gap are outside the proved results. Preserve current owner inputs and coordinate any later integration through Edwin and the shared Lean slot. This handoff is local only.
