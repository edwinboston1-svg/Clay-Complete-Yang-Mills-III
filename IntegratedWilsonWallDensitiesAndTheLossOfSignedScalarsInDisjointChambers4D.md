# Integrated Wilson wall densities and the loss of signed scalars in disjoint chambers

27 December 2026, Integrated Ring. Paper arguments based on `9ed15958d9d40254a8b9311b4bf5a7206e15e362`, with comparisons to `531b28e74a` and `268e92bdc5` in §7. The clean signed $O(n)$ bound is open.

**Two results.** On a range of slowly growing wall separations, the optimized multiplier (28) of the [previous paper](ScalarPredictionsAfterRemovingTangentialPatchesInTheWilsonRing4D.md#L387) is exponentially expensive in a power of the area whenever the actual transmitted score still has appreciable variance. This is **after integrating all intervening links**, for the actual score-squared weights. It does not lower bound the response. A different estimate on the same law pays simultaneously for every nonempty conditional support in a partition into chambers. In §7 a five-bond extension of the four-bond Wilson estimate gives an exponential scale $e^{10(1-\cos(\pi/5))\beta}$ up to polynomial factors. The empty component obeys a separate signed identity. On the resulting collar law, (25)–(26) show that uncertainty in matching consecutive internal walls contributes less than any inverse power. The disagreement of the signed predictions after matching remains open.

## 1. Source and experiment

Write P for [the previous paper §§1–2](ScalarPredictionsAfterRemovingTangentialPatchesInTheWilsonRing4D.md#L7), J for [the original predictive formula](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L66). All raw measures have probability Haar as reference. Use the full Wilson plaquette weight $\exp(2\beta\operatorname{Re}U_p)$, with $\operatorname{Re}$ the real quaternion component. Use the periodic four-cube, $4\mid N$, $N>8R+8$, $\beta\ge1$. For the fixed ordered finite list, repetitions allowed, take $h_i=(1,k,l)$ with $(k,l)=(1,2)$ or $(2,3)$ and arbitrary $\epsilon_i=\pm1$. Put
$$
 E_h(v)=8\,\operatorname{Im}U_{01}(v)\cdot
 \operatorname{Im}\!\left[U_0(v) U_{kl}(v+\hat0) U_0(v)^{-1}-U_{kl}(v)\right],
 \qquad S_i=\frac{32R\epsilon_i}{c_{h_i}}
 \sum_{v\in z_i+[0,\lfloor R/2\rfloor]^4}
 (E_{h_i}(v)-\mathsf W E_{h_i}(0)).
$$
Here $\mathsf W$ is ordinary periodic probability and $c_{h_i}>0$. See [raw_eq](Aperanton/ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D.lean#L59), [the transported difference](Aperanton/IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean#L162), [coreBox](Aperanton/MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean#L507), [coreBoxAt](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L477) and [boxTilt](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L704) at exponent five.

Take $R=\lfloor\delta/(16a_m)\rfloor$ and $a_m d_\infty(z_i,z_j)\ge\delta/3$ at distinct slots. Use the schedule of P with bounded remainder,
$$
 \beta=c_1(\log R+(51/121)\log\log R)+O_\delta(1),\quad c_1=\frac{11}{6\pi^2}.
$$
See [the radius](Aperanton/UVCompositeOperatorLocalization4D.lean#L2426), [schedule](Aperanton/TwoLoopRescaledSchedule4D.lean#L249) and [slope](Aperanton/AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D.lean#L1105). Fix constants and head normalizations before the tuple and physical separation, then take a common late onset for those data. Positions, sign choices, $t\in[0,1]$, volumes and fixed exteriors are uniform at this onset. Only finite-volume identities and inequalities are integrated in $t$.

Let $a=\lfloor3R/5\rfloor$, $b=\lfloor4R/5\rfloor$. Write $dP_t=e^{B_t}dP_{\rm ref}/E_{\rm ref}e^{B_t}$ and $X=\dot B_t-E_t\dot B_t$. Use either of the following.

* On the torus $P_{\rm ref}=\mathsf W$, $B_t=t\sum_i S_i$ with one common denominator.
* At each fixed exterior $y_i$ of the ball through $b$, let $y_{*i}$ maximize the ordinary filling expectation of $e^{S_i}$ separately for this head and sign. Take the product of the ordinary fillings at $y_{*i}$, and $B_t=\sum[(1-t)S_i+t\Delta_i]$ with $\Delta_i$ the exterior crossing exponent at $y_i$ minus that at $y_{*i}$. Thus $t=1$ gives ordinary $y_i$. The score keeps the two terms $\Delta_i-S_i$ together.

Use $B=1024/\min c_h+10^6$ as in P (1). Then $|X|\le BnR^5$ and $\int_0^1 E_t X^2\,dt\le BnR^5$ by oscillation and differentiation of the normalized mean. These bounds require no control of the contact. All unadorned expectations below are at the given $t$.

For fixed $j=0,\ldots,5$ use the links based at sup radii $a\pm jD$ of J (one layer for zero), and the fixed buffer $D$ of J. At a preceding prefix let $v_e$ be the sum of the six unit detours, $G_e=\{|v_e|>s_0\}$, $s_0=1/10$ or $1/4$, and
$$
 k_e(q)=e^{2\beta q\cdot v_e}/\int e^{2\beta u\cdot v_e}du,\quad p_e=E_-k_e,\quad
 L_e(q)=\frac{E_-[X1_{G_e}k_e(q)]}{p_e(q)}-E_-[X1_{G_e}],\qquad
 D_j^2(t)=E\sum_{\rm visited}\int p_e L_e^2 .                             \tag{1}
$$
The signed test here is globally centered before flagging. The law of the prefix and its full denominator are unchanged. This covers a deterministic order or a predictable order without replacement on these raw links, with independent coins and stopping decided from the observations so far. Rules are measurable also in $t$. A change of frame must preserve the conditional observation and density. A different trial law or a retrospective selection does not enter. No common event is imposed on the fillings.

Use both tangential walls $Y(i)$ at $a\pm i$ (both ends at the level) at every origin together, with $R/14\le i<i+w\le R/12$. Set
$$
 q=Y(i),\quad y=Y(i+w),\quad f=E[X\mid q],\quad h=E[X\mid y],\quad
 I_i=E f^2,\quad I_{i+w}=E h^2,\quad d=I_{i+w}-I_i=E(h-f)^2.
                                                                         \tag{2}
$$
The letter $y$ here denotes tangents, not the prescribed outer boundary. A face has radial span at most one, giving $E[h\mid q]=f$ by separation. These walls are clear of all changed interaction terms by a distance of order $R$. By P (4), $D_j^2(t)\le4 I_i$. Indeed the unflagged differences cost at most $I_i$. For the other differences replace $X$ by $f$ by screening, then sum $E[f^2 1_{G_e^c}]$ once per link since the possible visit times are disjoint and predictable. The [free-star comparison of J](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L47) given the buffering walls costs at most $n\eta I_i$ with
$\eta=640R^3 C_{.01}\exp[-\beta(1089/50-2s_0-26s_0^2/25-.01)]\to0$.
Use the triangle inequality. These are estimates of the original **averaged** stopped experiment. They are not uniform conditional estimates given every prefix. The wall calculations are made before conditioning on visits, so no posterior or survival density enters the free patches.

## 2. What the integrated multiplier tests

Disintegrate the full probability in (2). With $q$ **all** nearer tangents, write $p_y(q)$ for their normalized conditional density given the farther ones, and $\mu(dy)$ for the latter marginal. Thus the numerator of $p_y$ integrates the full Wilson weight times $e^{B_t}$ at $y,q$, and its denominator integrates that numerator in $q$. In the numerator one uses the appropriate reference in §1, counting its Wilson exponent once. All intervening links, the other sides and the normalizers are integrated. For $I=I_{i+w}>0$ put $d\pi=h^2d\mu/I$. The optimized coefficient in P (28), **divided by $I$**, is
$$
 C_*=\left[\int\left(\int p_y(q)^{-1}d\pi(y)\right)^{-1}dq\right]^{-1}-1 .
                                                                         \tag{3}
$$
Indeed minimize $\int d\pi(y)\int r(q)^2/p_y(q)\,dq-1$ over probability densities $r$ by Cauchy. This is a sufficient price in $I_i^2\le d\,I\,C_*$, using $E h=0$ for the subtraction of the reference. All densities are strictly positive at finite parameters. A conditional expectation at fixed links always means the positive-kernel version.

Power means and Fubini give a useful **lower** test on this cost:
$$
 \frac{1}{1+C_*}\le \iint\rho(p_y,p_{y'})\,d\pi(y)d\pi(y'),\qquad
 \rho(p,p')=\int\sqrt{pp'} .
                                                                         \tag{4}
$$
Pointwise the harmonic mean is at most the square of the mean square root, by Jensen for $x\mapsto x^{-2}$. This tests two independent farther walls under the actual score weighting. No independence is assumed between coordinates of either wall. I next bound the right hand side **from above** on these Wilson experiments.

## 3. A gauge-invariant reading through a free strip

Use coordinates $(z,s)\in\mathbb Z^3\times\mathbb Z$ on a flat part of a farther wall. The nearer wall is at $s=w$ toward contact. Reflect coordinates and invert reversed raw links as necessary. Use one positive tangential edge $e$ from the origin along direction 1 on $s=0$, and the parallel 12 square at $(0,w)$ as test. Work at fixed integer $w\ge1$, then with the explicit growth rule below. Fix a unit imaginary quaternion $J_0$ and set
$$
 \kappa=10^{-4}(w+1)^{-5},\qquad
 L=\left\lceil10^4(w+1)/\kappa\right\rceil,\qquad
 \tau=10^{-12}\kappa/L^3,\qquad \eta_0=\tau^4 .
                                                                         \tag{5}
$$
The two plane templates fix every plane edge at one, except $e$ at $\exp(\sigma\tau J_0)$, $\sigma=0,1$. These templates are local probes of the channel, independent of the head signs. Let $A$ be the test event that the chord of the read square exceeds $\tau\kappa/2$. This chord is gauge invariant.

### Uniform local energy

The required filling input is the intermediate mesh estimate in [root 2911](Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean#L2602) and the half-prism construction in [P §3](ScalarPredictionsAfterRemovingTangentialPatchesInTheWilsonRing4D.md#L75). The pullback is a paper result. Denote the once-counted energy in the four-box of half side $r$ by $a_r=\sum |1-U_p|^2$. At dyadic $r$ larger than the fixed starting bound in P, put $D_r=a_{8r}-a_r$ and $m(u)=\min(u,u^{4/5})$. The construction replaces the center with the plane flat, changing only links strictly off the outer boundary, covering the small box and paying at most $C' m(D_r)$ on the replaced region. To recall why this applies, extend each half by identity on the other side, keeping the single exceptional edge. This changes no squares of the opposite enlarged shell. In each half use the smaller shifted mesh prism from the proof of `exists_filling_of_box_small` (its `hEle` estimate), whose *entire* new energy is bounded by a constant times $m(D_r)$. The boundary is carried to the original upper sides and the identity plane by the bounded-distortion simplicial map, rounded paths and bounded face multiplicity in P. The two replacements agree on the plane, which contains the exceptional edge strictly inside both footprints. Restore that edge last. On an incident face a chord $z$ increases to at most $z+\tau$, hence its square to at most $2z^2+2\tau^2$. All six incident faces are in the replaced region. Thus an $\eta_0$-near minimizer (in energy, with plane and box boundary fixed) satisfies
$$
       a_r\le 2 C' m(D_r)+12\tau^2+\eta_0 .                               \tag{6}
$$
The minimization varies all other free links of the box. No prescribed exterior is required to be flat. Without plane pins use the corresponding full-box bound directly from root 2911.

For precision there are absolute constants $C_0,A_0<\infty$ such that one can take a dyadic half side $P\le C_0(L/\tau)^{A_0}$ to ensure $a_{2L}\le64\tau^2$ in every such near minimizer. Here and below a half side denoted by $P$ in a formula is an integer, distinct from the paper P. Start with a dyadic $r_0\ge2L$ above the fixed mesh threshold, taking the least such size. If $a_{2L}>64\tau^2$, then $a_r\le C m(D_r)$ with $C=\max(1,4C')$ for each available $r=8^j r_0$. Thus $a_{8r}\ge(1+1/C)a_r$ and $a_{8r}\ge(a_r/C)^{5/4}$. After at most
$$
 1+\left\lceil\frac{[\log(2C^5/(64\tau^2))]_+}{\log(1+1/C)}\right\rceil
$$
steps (positive part of the logarithm) the energy exceeds $2C^5$. Thereafter $\log(a_r/C^5)$ grows at least by $5/4$ each step. Stop the first time the resulting lower bound exceeds $\log(24(2r+1)^4/C^5)$, impossible for a box of this size. This takes at most $O_C(1+\log r_0+\log(1/\tau))$ total steps since exponential growth beats the linear bound in the step index plus $4\log r_0$. The next available half side is enough. This proves the polynomial assertion and gives a rule using only the mesh constants. Likewise for a free minimizer the side needed for $a_r\le g$, $0<g<1$, is bounded by a polynomial in $r/g$.

### Transmission of the small impulse

In the upper half put the vertical links equal to one by a vertex gauge fixed at the bottom. This calculation is on the given configuration. A one-link variation in the transformed interior corresponds to an allowed variation in the original field, even if the transformed outer boundary looks different. For tangential edges in the box of half side $2L$ the column of vertical squares telescopes from the template. Cauchy and (6) give
$$
                 |U_e-1|\le\tau+\sqrt{2L}\,8\tau\le13\sqrt L\,\tau .
$$
Write $u$ for the $J_0$ component of each link's imaginary part in this gauge, with sign on reversed edges, $F=du$ for its real oriented square sums. Each cyclic ordering of the true word has imaginary component within $6(13\sqrt L\,\tau)^2$ of this sum, with sign on reversal. Indeed subtract one factor at a time and bound the chord of each preceding unit product by the sum of its chords. The same bound holds for the full imaginary vector with vector-valued $u$. In particular $|F|\le9\tau$.

At an interior tangential edge of positive height near the test region, vary by left multiplication with $\exp(vJ_0)$. The absolute second derivative of the energy along the variation is at most 12. An $\eta_0$-near minimizer has derivative of absolute value at most $\sqrt{24\eta_0}$ by minimizing its quadratic upper bound. Half the derivative is the signed sum of the imaginary components of six cyclic words, by differentiating the real parts. Thus
$$
                  |(d^*F)_e|\le7000 L\tau^2 .
$$
The incidence signs are those of the curl adjoint. At 12 squares with base $|z|_\infty<L$, $0<s<L$, all four tangent edges admit these variations. Since $dF=0$, $dd^*F$ on this component is eight times the value minus the sum of its eight translates by positive and negative unit steps. This follows by expanding the forward differences in $d$ and their backward adjoints, canceling the cross terms in $dd^*+d^*d$. The 12 component differs from the average of its neighbors by at most $3500L\tau^2$.

For bottom datum $1_{\{0\}}-1_{\{-\hat2\}}$ on $\mathbb Z^3$ the bounded discrete harmonic extension takes the value
$$
 P_w=\int_{[-\pi,\pi]^3}\!(1-\cos k_2)e^{-w\lambda(k)}
             \frac{dk}{(2\pi)^3},
 \qquad \cosh\lambda(k)=1+\sum_{j=1}^3(1-\cos k_j)                         \tag{7}
$$
at $(0,w)$. Indeed a horizontal Fourier mode times $e^{-s\lambda}$ satisfies the neighbor equation and gives the prescribed difference by inversion. Its harmonic extension is bounded by one by optional stopping at the first bottom hit, since the height is a lazy symmetric walk which hits zero almost surely. Equivalently stop first at zero or height $H$ and use the exit probability $w/H$ at the upper end. On $[-1/(w+1),1/(w+1)]^3$ use $\lambda\le |k|$ and $1-\cos k_2\ge2 k_2^2/\pi^2$. This gives
$P_w\ge 2 e^{-\sqrt3}(w+1)^{-5}/(3\pi^5)>\kappa$.

Stop the four-dimensional nearest-neighbor walk from $(0,w)$ at the bottom, height $L$ or the lateral boundary $|z|_\infty=L$. Its mean exit time is at most $4Lw$, using the height martingale and second moment increment $1/4$ with stopped height in $[0,L]$. The probability of a nonbottom exit is at most $4w/L$ by the height mean and the three horizontal second moments, each at most $Lw$. These formulas follow first for a truncated time and then by passage to the limit. The 12 datum at the bottom is exactly $\sigma\sin\tau$ times the stated difference in the $J_0$ component. Using the neighbor error and the bound on other exit values gives
$$
 |F(0,w)-\sigma\sin(\tau)P_w|
        \le 14000 L^3\tau^2+40\tau w/L .                                \tag{8}
$$
The same estimate holds for the other two orthogonal imaginary components with zero template value. Each right side is less than $.005\tau\kappa$ by (5). For the null template the imaginary length of the actual test word is thus at most $.01\tau\kappa$ including the product error. Its real part is positive by the chord bound from (6), so its chord is at most twice that length. For the nonzero template its chord is at least the absolute $J_0$ component, exceeding $.9\tau\kappa$ including the product error. This proves deterministic separation with slack at a **finite** box size for every prescribed outer boundary.

### Turning this into conditional probabilities

Let $m_P=4(2P+1)^4$ and $\zeta=\eta_0/(200m_P)$. Plane data on the footprint within chord $\zeta$ per edge of the indicated template suffice. Indeed replacing those pins changes the energy by at most $12m_P\zeta$ at every free assignment. The minimum changes by the same bound. A configuration within $\eta_0/4$ of the minimum at the perturbed pins gives an $\eta_0$-near minimizer for the template after resetting the plane. At the intersection with the outer boundary take the updated boundary values as well, since the estimate is uniform over them. The read square at $w\ge1$ is unchanged.

At a fixed complement of the free variables and fixed plane data, all active factors are ordinary Wilson ones. The wrong answer at the read square therefore has probability bounded by
$$
 b(\eta_0/(192m_P))^{-m_P}\exp(-\beta\eta_0/8),
 \quad b(v)=\frac{\phi-\sin\phi\cos\phi}{\pi},\qquad \phi=2\arcsin(v/2).    \tag{9}
$$
Use probability Haar caps of the indicated chord radius about the free minimizer in the denominator. The energy increase there is at most $\eta_0/16$ since each link changes at most six faces. This proves (9) including the original normalization, with slack in the exponent. Require (9) at most $1/64$.

## 4. A lower bound on the fully integrated multiplier

### Paying for the signals in the actual farther wall

Use a larger free box of half side $Q>2P+4$ around the same point. Choose it large enough that every free minimizer has $a_{P+2}\le g$ with
$$
 g=\left(\frac{\zeta}{8[2(2P+5)^4+1]^2}\right)^2 .
$$
The bound after (6) applies without pins, so $Q$ can be polynomial in $w+1$. A gauge supported inside the free box makes all edges of the footprint of half side $P$ within $\zeta/8$ of one. Indeed use a spanning tree in the box of half side $P+2$. Every tree loop has length at most $2(2P+5)^4+1$. Sorting its signed steps by coordinate, then canceling inverses, costs at most the square of this length times $\sqrt g$. Swaps lie in the box by rectangularity. This gauge leaves the prescribed outer links untouched. It is applied at the free minimizer, before holding a wall.

For template 1 change the single center edge to $\exp(\tau J_0)$, at energy cost at most $12(\tau+\zeta/8)$. For template 0 no change is needed. Put $m_Q=4(2Q+1)^4$, $v=\min(\zeta/4,\tau/(24 m_Q))$. Product caps of radius $v$ for the free links of the larger box now stay within the required plane neighborhoods at additional energy cost at most $\tau/2$. Given any exterior of this box, either required set of **raw** plane values therefore has probability at least
$$
                  b(v)^{m_Q}e^{-14\beta\tau}\ge e^{-16\beta\tau}
                     =:p_0.                                             \tag{10}
$$
For the last inequality require $m_Q\log(1/b(v))\le2\beta\tau$. Using raw data is sufficient even though gauge copies give further possibilities. All estimates are under $P_t$, including the source and normalization outside, not an ordinary rarity estimate transported to a tilted history.

The two requirements in (9) and (10) are compatible at all sufficiently large $\beta$ for every $1\le w\le\beta^\epsilon$ for some absolute $\epsilon>0$. Indeed $L,\tau^{-1},P,\zeta^{-1},Q,v^{-1}$ are polynomially bounded in $w+1$ by the steps above. For $0<x\le1$, $b(x)\ge 8x^3/(3\pi^3)$ by integrating $\sin^2$ through angle $x$. Take any polynomial $C(w+1)^A$, $C,A\ge1$, majorizing
$$
 \max\{Q,\,8\eta_0^{-1}[\log64+m_P\log(1/b(\eta_0/(192m_P)))],
                 (2\tau)^{-1}m_Q\log(1/b(v))\}.
$$
For example choose $\epsilon=1/(4A)$, absorbing the fixed $C$ at late onset. This is an existence range from the mesh constants. No particular practical onset or validity for the whole interval $w\le\beta^{1/8}$ is asserted. Our previous paper's arbitrarily slow diagonal can be slowed further to respect this range. The following proof can also use its own radial grid independently.

### Many opposite readings

Use one outer facet at radius $a+i+w$ of the first box, with tangential center coordinates in $[-\lfloor R/4\rfloor,\lfloor R/4\rfloor]^3$ on a grid of spacing $4(Q+2)$. Use $s$ increasing inward. There are $J\ge cR^3/(Q+2)^3$ positions for absolute $c>0$ eventually. Each signal footprint lies in the farther wall, and each read square is on the nearer wall. All larger boxes are mutually separated, in free flat regions, with no link of another box, source, boundary term or contact test. This uses $Q$ polylogarithmic, the stated radii and $16R/3$ minimum center separation.

First draw two independent full fields under $P_t$ and keep their farther walls $y,y'$. Given the exteriors of the larger boxes in both fields, the free systems factor. Each position has probability at least $p_0^2$ to meet template 0 in the first and 1 in the second by (10). Put $M=Jp_0^2$. The probability that fewer than $M/2$ positions do so is at most $e^{-M/8}$, by applying Markov to two to the negative count, using $E[2^{-\#}]\le e^{-M/2}$. This is a statement about $\mu\otimes\mu$. We have not conditioned either replica on its score yet.

At fixed $y,y'$ with $m\ge M/2$ such positions, compare the two laws $p_y,p_{y'}$ on the nearer wall by majority vote on the corresponding $m$ read squares. Under either law, hold the complement of the smaller free boxes in addition to the wall already fixed. The remaining variables factor by the separation of the boxes and (9) gives error probability at most $1/64$ in each. The probability of at least half wrong is at most $2^m(1/64)^{m/2}=4^{-m}$, also after integrating out the complement. The test need only be chosen for this pair of walls. Applying Cauchy on the two decision sets bounds $\rho(p_y,p_{y'})$ by $2^{1-m}$. This justifies a small affinity for the **whole joint** nearer-wall densities. No conditional independence of read squares under the integrated laws was postulated.

Change the law of the farther pair to $\pi\otimes\pi$. Its density relative to the original pair is bounded by $(B^2 n^2R^{10}/I)^2$ by §1. The result of (4) is
$$
 \boxed{\displaystyle
  (1+C_*)^{-1}\le
        2^{1-M/2}+\left(\frac{B^2n^2 R^{10}}{I}\right)^2e^{-M/8}.}          \tag{11}
$$
If $I=0$ the response at every closer layer vanishes and no ratio is needed. Otherwise (11) is uniform in $t$ and applies separately at each step. The two replicas are auxiliary and do not define a new deletion event on physical histories.

In particular, if $I\ge e^{-M/64}$ then $C_*\ge e^{M/32}-1$ eventually. Indeed $M\ge cR^3 e^{-32\beta\tau}/(Q+2)^3\ge R^{2.9}$ eventually, since $\beta\le\log R$ and $\tau$ in (5) is uniformly tiny. In the other case (2) already gives $D_j^2\le4 e^{-M/64}$. If $w\to\infty$ in this range then $M=R^{3-o(1)}$. Thus the proposed sufficient estimate on P (28) for the **whole** wall fails whenever an appreciable response remains at these spacings. The proof is a dichotomy. It does not assert that the nonnegligible branch occurs. For instance any $D_j^2\ge R^{-10}$ forces that branch. A larger spacing, a signed test or a retained subset changes the question.

## 5. Repair by a signed product contraction at fixed separating data

The obstruction above concerns paying for independent *entire wall* draws by a common reference. The following bound instead uses the actual paired score and all simultaneous supports of a conditional product. It has no product of inverse probabilities.

On flat facets of both nearer walls in all boxes select centers on grids of spacing 12, away from seams, using for instance the middle half of each facet. Locally orient height $s$ from the nearer wall at zero toward the farther one at $w$. Take disjoint chambers $[-4,4]^3\times[-w-3,w+3]$ about these centers. Use all links contained in each chamber except those lying in a boundary facet as the candidate free links. Of its tangent links at $s=0$ free only one, the edge from zero in the first tangent direction. Write $q_b$ for this edge in chamber $b$. Hold all other nearer tangents. Write $\mathcal B$ for the held field, comprising these tangents and all links not candidate-free. Facets near seams and all regions not so covered remain held. Observation coins can be included. Use the same orientation after reflecting the coordinates on the opposite walls. The scale interval in (2) and the separation give room for these choices. In particular the two sets of chambers on opposite sides of the contact are disjoint for all late sizes.

At fixed $\mathcal B$ free variables in different chambers are independent. All faces meeting a free edge are contained in its chamber. All the large source terms, crossing exponent and stopped records miss these regions. The **conditional joint probability** in a chamber, after integrating the negative side, is of the form
$$
 dP_b(q_b,z_b\mid\mathcal B)
 =\frac{k_b(q_b,z_b)\,\omega_b(dq_b)\nu_b(dz_b)}
        {\iint k_b\,d\omega_b d\nu_b},\qquad
 k_b=e^{2\beta q_b\cdot u_b(z_b)},\quad |u_b|=1.                            \tag{12}
$$
Here $z_b$ is the positive-side free data, including the free part of the farther tangent wall. The four coplanar staples and the result of integrating the negative side enter $\omega_b$. The one positive crossing plaquette is the only joint factor, since all other tangents at zero are fixed. $\nu_b$ includes every positive-side factor after deleting that face. Normalize both factors to probability before using (12). This is an identity of disintegrations. It is unnecessary that $\omega_b$ be a bare row. The same geometry underlies [the other trial's one-face calculation](SignedShellLossAndCollectiveWilsonScalars4D.md#L45) at `e4faa2a5db`. Here there is no half-sum of two child laws and the separation into independent chambers is an additional conditioning.

Let $\rho=\tanh(2\beta)$ and $p=1-\rho^2=\cosh^{-2}(2\beta)$. The conditional expectation map from centered functions of $z_b$ to those of $q_b$ has norm at most $\rho$. To prove this, put $Z_b(q)=\int k_b(q,z)d\nu_b(z)$. At fixed $q$ the variable $Z_b/k_b$ has mean one and second moment $Z_b\int k_b^{-1}d\nu_b\le\cosh^2(2\beta)$. The inequality follows from $k_b+1/k_b\le2\cosh(2\beta)$ and arithmetic-geometric mean. The change of measure gives
$$
 |E[g(z_b)\mid q_b]-\nu_b g|^2
       \le \sinh^2(2\beta)\operatorname{Var}(g(z_b)\mid q_b).
$$
Integrate over the true $q_b$ marginal. Subtracting its best constant on the left only decreases it. Total variance gives the asserted bound. By taking the adjoint it holds also in the opposite direction. Thus no regularity, polynomial truncation, star test or sign assumption is needed for this step.

### Every conditional support

At fixed $\mathcal B$, the actual $f$ reads the list of $q_b$ and the retained nearer tangents, and $h$ reads the $z_b$ and retained farther tangents. These are the globally centered predictions in (2), not new predictions under (12). In particular one can write
$$
 f(q)=\frac{E_{\rm ref}[\dot B_t e^{B_t}\mid q]}{E_{\rm ref}[e^{B_t}\mid q]}
       - E_t\dot B_t ,
$$
and similarly for $h$. All dependence of the conditional coefficients on the held data is allowed.

In the product of the actual $q_b$ marginals, decompose $f=\sum_S f_S$ by centering in every coordinate of $S$ and integrating each coordinate off $S$. Decompose $h=\sum_S h_S$ using the product of the actual $z_b$ marginals. Include $\varnothing$, with means $m_f=E[f\mid\mathcal B]$ and $m_h=E[h\mid\mathcal B]$. At fixed $\mathcal B$ cross pairings between different supports vanish by a coordinate in the symmetric difference. On each common support the conditional expectation is the tensor product of the centered maps. Its norm is at most $\rho^{|S|}$ by applying the one-coordinate bound in turn on an orthonormal basis of the remaining factors, first on finite sums then by density. Thus, with conditional norms in the sum,
$$
 \begin{split}
 d&= E|m_h-m_f|^2+\sum_{S\ne\varnothing}E\|h_S-f_S\|^2,\\
 \|h_S-f_S\|^2&\ge
 (1-\rho^{2|S|})\|f_S\|^2+
       (\|h_S\|-\rho^{|S|}\|f_S\|)^2 .                                   \tag{13}
 \end{split}
$$
One may exchange $h_S,f_S$ in the inequality. Use the sum **once**. A monomial or a nonlocal function involving multiple overlapping sets of coordinates enters by its exact projected components. The conditional support is not a count of original summands or repeated occurrences of a link. In particular even the full order has a loss at least $p$, without a factor like P (22). Conditional centering in this orthogonal expansion does not replace the global center in (1).

There is also a version with many links per chamber. Enlarge the transverse radii and end clearances to contain a full comparison box of [P §§3–4](ScalarPredictionsAfterRemovingTangentialPatchesInTheWilsonRing4D.md#L75). Require $w>L_0+2$ for the chosen hole, disjoint interiors and flat placement. Hold the remaining tangents as before. In an eligible hole (P's pinned-plane test) the distribution of the hole given all links outside its comparison box and the other plane pins dominates $p_{\rm cap}r_b$ for $p_{\rm cap}=e^{-\beta/\ell}$ at P's onset, with reference depending only on the pins. Hence it still dominates this measure conditional on the farther tangents of its chamber and the held field. A channel with this minorization can be sampled by an independent coin of probability $p_{\rm cap}$ giving an output independent of the input on success. Jensen with the coin also revealed bounds the squared norm of prediction of a centered input by $1-p_{\rm cap}$ times its variance. Use the same product argument with the product of the individual contraction factors. Retain failed holes in $\mathcal B$ by decisions based on their pins alone. This variant can take sizes arbitrarily slowly increasing while meeting its own restrictions. The single-link result (12)–(13) does not need that extra input.

### Radial budget and the exact remaining scalar

Take $i_0=\lceil R/14\rceil$, $i_k=i_0+kw$, $K=\lfloor(\lfloor R/12\rfloor-i_0)/w\rfloor$, so $K\sim R/(84w)$. Put $I^{(k)}=I_{i_k}$ and $A_k=E m_f^2$ for the chosen chambers at that step. From (13)
$$
 I^{(k+1)}-I^{(k)}\ge p(I^{(k)}-A_k),\qquad
 I^{(k)}\le(1-\lambda) I^{(k+1)}+\lambda A_k,\quad
 \lambda=\frac{8\log R}{K}.                                                \tag{14}
$$
Indeed rearrangement gives the second inequality first at $p/(1+p)$, and $A_k\le I^{(k+1)}$. On the schedule $p\ge e^{-4\beta}$, $4c_1=22/(3\pi^2)<.744$, so $\lambda\le p/(1+p)$ for $w\le\beta^\epsilon$ eventually. This step also works for any $w$ with the geometry and that inequality. No rare-event term enters. Taking the minimum of $A_k$ over any fixed finite collection of permissible grids at the same $t$ is valid, since (14) holds for each. Adding the losses from those grids would be unjustified.

For $w_k=\lambda(1-\lambda)^k$ one obtains
$$
 \boxed{\displaystyle
 \int_0^1 D_j(t)^2 dt\le 4BnR^{-3}
               +4\sum_{k<K}w_k\int_0^1 A_k(t)dt.}                          \tag{15}
$$
This uses (2), $\sum w_k\le1$ and $(1-\lambda)^K\le R^{-8}$. The two orientations of (13), the previous paper's omissions and the starred-row error are not additional radial gains. The actual energy differences telescope even though choices of conditioning data for adjacent comparisons can overlap. All conditional integrations are finite-volume normalized measurable kernels. This bound is uniform over the stopped rules of (1) without a separate optimization of the order inside a conditional kernel.

Let $V$ be just the retained nearer tangents. Towering through $q$ gives
$$
 A_k=\|E[X\mid V]\|^2+
      \|E[f\mid\mathcal B]-E[X\mid V]\|^2 .                               \tag{16}
$$
The second term retains every correlation from the side and end data that made the product law possible. $m_f$ is generally different from $E[X\mid\mathcal B]$. In fact the latter can be $X$ itself. Conditioning on the comparison boundaries cannot simply be undone after tensorization. Formula (15) would close the target for a bound $C n$ on its last weighted sum, with the constant preceding the tuple. Formula (16) displays both pieces that must be paid by that route.

## 6. Testing the empty support after integrating the held links

There is a way to test the *transmission* of the empty support, even when its own norm in (16) is large. Let $U=m_f$, $U^\star=E[U\mid y]$. Orient (13) on the $h$ side. Orthogonality at fixed $\mathcal B$ gives
$$
 d\ge \|m_h-U\|^2+p\|h-m_h\|^2\ge p\|h-U\|^2 .
$$
Consequently
$$
 d\ge p E\operatorname{Var}(U\mid y)=p(A_k-\|U^\star\|^2),\qquad
 d\ge p(I^{(k)}-A_k).                                                    \tag{17}
$$
These are alternative charges. Average the two to obtain $d\ge(p/2)(I^{(k)}-\|U^\star\|^2)$. This permits replacing $A_k$ in (15) by the smaller $\|U^\star\|^2$, since $\lambda\le p/(2+p)$ eventually. The conditioning in $U^\star$ integrates the chamber pins, normal links, unselected tangents and all the other held data given the actual farther wall. It preserves all correlations. It is not the map that keeps $\mathcal B$ frozen when evaluating the next shell.

### Signed mixtures instead of a common density for each input

Here is an exact version of (17) that uses no inverse likelihoods. For any bounded centered real scalar $Z$ on the original field and observation $Y$ with its **own** marginal $\mu_Y$, put
$$
 dM^\pm_u=(E[(Z-u)_\pm\mid Y])\,d\mu_Y,\qquad
 O_u=\int\min(dM_u^+,dM_u^-),\qquad
 b_u=\min\{E(Z-u)_+,E(Z-u)_-\}.
$$
Use $x_-=\max(-x,0)$. For $|Z|\le H$ one has
$$
 E\operatorname{Var}(Z\mid Y)=2\int_{-H}^H O_u\,du,\qquad
 E Z^2=2\int_{-H}^H b_u\,du.                                              \tag{18}
$$
Indeed $2O_u=E|Z-u|-E|E[Z\mid Y]-u|$ by subtracting the two subdensities **before** taking the absolute value. Integrate using $\int_{-H}^H |x-u|du=H^2+x^2$ on that interval. The second identity uses a trivial observation. No density lower bound for individual fields or tail outside these thresholds occurs. For each nonzero pair of masses the smaller mass times the overlap of the normalized mixtures is a lower bound for $O_u$.

Take $Z=U$, $Y=y$, $H=BnR^5$. For example the numerator density of $M^+_u$ integrates $(U-u)_+ e^{B_t}$ against the full reference at fixed $y$ and divides by the **global** partition. $U$ itself integrates the original signed predictor with the normalizers of (12). This covers retained-data-dependent coefficients, with no locality assumption on this function of $\mathcal B$. Alternatively taking $Z=h$ and $Y=q$ gives exactly $d=2\int O_u\,du$, including every support. This latter test is an identity, not independent evidence that $d$ is large.

On the empty scalar define $r_k=E\operatorname{Var}(U\mid y)/A_k$ when $A_k>0$, and set $r_k=1$ otherwise. It is the ratio of the two threshold integrals in (18) when defined. From (17), by minimizing $\max(I^{(k)}-A_k,r_kA_k)$ over $0\le A_k\le I^{(k)}$,
$$
                d\ge\frac{p r_k}{1+r_k} I^{(k)}.                          \tag{19}
$$
Thus a sufficient signed calculation, for example, would be $r_k\ge 36\log R/(Kp)$ throughout at the relevant energies. The right side is $R^{-1+4c_1+o(1)}$ for the slowly growing grids. Indeed with $x=p r_k/(1+r_k)\le1$ the factor is $1/(1+x)$ and $\log(1+x)\ge x/2\ge p r_k/4$. More generally $\sum_{k<K}p r_k\ge32\log R$ suffices whenever $I^{(0)}>0$ to give $I^{(0)}\le R^{-8} I^{(K)}$. This calculation uses the sum of the **one** loss per radial step, without adding (14) to (19). The full interval remains required, or a separate integrated budget for any times left out.

Why (11) does not refute this repair can be seen directly in the formula for the mixtures. For $Z=h$ and $Y=q$, the two masses integrate $(h(y)-u)_\pm p_y(q)d\mu(y)$. Conditional on $q$ the common part is the smaller **after** mixing. For any coupling of the separately normalized input weights, the integral of the pairwise minima is a lower bound on the overlap of these two normalized mixtures by concavity of minimum. A small lower bound cannot give the needed upper obstruction. Also the input weights here involve first powers and thresholds, whereas (11) used $h^2/I$. No common component of the original raw wall laws is required by (18).

### A non-cancellation that matters

The field $U$ still contains the first term of (16). One cannot prove the required bound for $r_k$ by varying only the free links of the chambers at this grid. At fixed $\mathcal B$, $U$ is a constant. In (18) conditional on those same pins the smaller signed mass for $U$ is exactly zero at every threshold. Increasing the number of independent chambers does not change this statement. A new ingredient has to average over the pins, for instance by estimating the overlap in (18) given $y$ alone. Nor is nonzero conditional variance sufficient without its rate in (19).

## 7. Removing all nonempty column supports through the entire transfer

Here is a second grid, chosen **instead of** the thin grid of (11). It gives an absolute error for the original signed input. It also permits integrating the body of each band after the nonempty terms are removed.

Use $d=4$ or $5$ and the corresponding $F=F_d\ge1$ defined below. Set
$$
 s=d(1+\lceil 16 F\log R\rceil),\qquad w=4s,\qquad
 i_k=\lceil R/14\rceil+kw
$$
through the last $i_K\le\lfloor R/12\rfloor$. Write $\Delta_4=5/2$, $\Delta_5=10(1-\cos(\pi/5))$. By the cap bound following (10), $F=R^{\Delta_d c_1+o(1)}$, so $s=R^{\Delta_d c_1+o(1)}=o(R)$ and $K=R^{1-\Delta_d c_1+o(1)}$. In particular $K\ge1$ eventually. Use measured tangents at $Y(i_k)$ and $Y(i_{k+1})$ as the two endpoints. Use grids in flat facets as above with pairwise sup distance at least four in the tangent coordinates. At each center free a whole column of tangent edges parallel to the selected direction, one at each height $r=0,\ldots,w$. Hold the complement $\mathcal Z$ of the columns. No plaquette visits two columns, and a plaquette visits at most two edges of a column, then at consecutive heights. All held normal transports enter the joint density, with no gauge rotation of the conditioning.

For a column with free links $x_r$, conditioned on $\mathcal Z$ its joint probability with respect to product Haar has density
$$
 \frac1{C(\mathcal Z)}\prod_{r=0}^w e^{2\beta a_r\cdot x_r}
       \prod_{r=0}^{w-1}e^{2\beta x_r\cdot O_r x_{r+1}} .                \tag{20}
$$
$O_r$ is the orthogonal map from the two normals, with inversion if required. The other terms are the remaining staples, at most four at internal sites and five at ends. $C$ is the integral of the whole product. Distinct columns have independent conditional laws. The distribution of $\mathcal Z$ still includes every factor $C$ together with the untouched weight. This geometry specializes at width one to the pair in [the concurrent paper §2](PairwiseAngularCancellationInTheSignedWilsonShellTransfer4D.md#L46) at `531b28e74a`. Its §§4–5 also use centered products at fixed complement. The multi-step argument compares kernels with **both** messages retained. A bare five-staple pair after deleting the rest of a column would have different marginals.

At any pair of consecutive heights integrate the past and future of (20). They give separate positive factors on $x_r,x_{r+1}$ multiplied by their one joint face. Equation (12)'s proof applies with arbitrary factors and gives the centered norm $\le\rho$ at each step. Conditional on the held field this is an inhomogeneous Markov chain. Compose in its true successive marginal norms, in either direction. The centered norm over $m$ steps is at most
$$
 \rho^m\le \exp(-m e^{-4\beta}),\qquad
 1-\tanh(2\beta)=2/(1+e^{4\beta})\ge e^{-4\beta}.
$$

### Existing four-bond result and the input it takes

Two existing roots apply to this conditional problem. I checked the files, import entries and **recorded** build and probe results at the commits below. There is no new build in this paper.

* [Root 1762](Aperanton.lean#L1762), `e875d49e9c63435fff927099d51991bd307bbfa9`, imports `SU2StapledNormalizer4D`. Its [spin_pair](Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean#L72) and [value](Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean#L268) use **twice** the real dot product. In [wilson_cross_ratio](Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean#L504), for all $t_{\rm Lean}\ge0$, $d:\mathrm{Fin}\,4\to G\times G$, $s:\mathrm{Fin}\,3\to\mathrm{Fin}\,4\to G$, $x,y,z,w\in G=\mathrm{SU}(2)$, the conclusion is
$$
 m_*^2 W_4(x,z)W_4(y,w)\le e^{5t_{\rm Lean}}W_4(x,w)W_4(y,z).
$$
Here $W_4$ is [lineKernel](Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean#L485), $m_*$ the integral of [bump](Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean#L339) in **three** independent Haar variables, $0<m_*\le1$. In particular $m_*\ge b(1/2400)^3/2$ by restricting all three chords. There are **four faces joining five column sites**, with three interior links. The [linear-field version](Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean#L399) requires the three field norms at most four for the integrated estimate. The [pointwise exchange](Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean#L278) allows arbitrary linear fields. Its $24/5$ in full-trace units gains two costs of $1/10$ from [kernel_lower](Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean#L381). The input-dependent choice in [normal_pair](Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean#L205) compares values. The integral uses left Haar translates of a bump about fixed triples, with the two masses explicitly charged.
* [Root 1763](Aperanton.lean#L1763), `505f5403b9f039de6ace831bbcfa86513b755adb`, imports the first and `ReplicaExchangeAlongAnInteriorSequenceOfWilsonBonds4D`. Its [Piece and line_bound](Aperanton/LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D.lean#L216) allow an arbitrary continuous strictly positive factor at each left endpoint. For $F_4=e^{5\beta/2}/m_*$ the bound is
$$
             \operatorname{Cross}(1+F_4^2 e^{-l/F_4})
$$
on a product of **$l+1$** such kernels. See [Cross](Aperanton/LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D.lean#L105), [productKernel, excess and product_bound](Aperanton/LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D.lean#L176). The last theorem works for any positive continuous kernels with four-point bound $F^2$, $F\ge1$. A finite list extends by repeating the last piece. The separate [interval_bound](Aperanton/LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D.lean#L277) and [spaced](Aperanton/LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D.lean#L335) have their own band and count. I use neither here.

The tracked verdicts at these commits in `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/` are `build_set1220tcr.verdict.txt` and `build_set1220lds.verdict.txt`. They report module and aggregate success, 71 and 32 public probes respectively with only propext, Classical.choice and Quot.sound. The new mapping and estimates below are paper work.

**Map to (20).** Work at fixed $\mathcal Z$, on a single column. Use consistent orientation of its links along the tangent. For successive positive tangent links $x,p$ with oriented normals $l,r$ leading from the start and end of $x$ to those of $p$, the face trace is $\chi(x r p^{-1}l^{-1})=\chi(l^{-1}x r p^{-1})$. This is [line](Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean#L462) with frame $(l^{-1},r^{-1})$ and action $(a,b)x=axb^{-1}$. Normals along a reversed traversal are inverted. Within a four-bond piece the four other faces at each interior site each read $\chi(s_{ik}p_i^{-1})$ for the held detour with matching endpoints, by inversion and cyclicity. This supplies precisely the twelve entries and no source term. Equivalently use a fixed orthogonal change at each site to align all bonds, transporting the four unit side vectors as well. It preserves surface Haar, including if one has inverted a raw variable. The fixed two-sided group version is [haar_align and line_kernel](Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean#L488). The Lean argument is $t_{\rm Lean}=\beta$, **independent** of the interpolation variable $t$.

At joins charge the leftover one-site field once to the piece starting there. At a pinned end, the fixed field and all integrated past or future messages are one-end factors. These are strictly positive continuous functions by finite compact integration. With $W$ denoting the interior kernel and $l_0,r_0$ the two end factors, the normalized joint density is $l_0(x) W(x,z) r_0(z)/\iint l_0 W r_0$. Its forward row is $W(x,z)r_0(z)/\int W(x,u)r_0(u)du$ and the reverse row has the other message and its own denominator. Their four-point ratios equal that of $W$. The same endpoints can be arbitrary **values** in this comparison. Any new constraint on an interior variable could change $W$. The argument compares rows at the same $\mathcal Z$. Neither sign, tilt nor prefix introduces such a constraint in §1, where the wall comparison precedes stopping. Ratios for different held fields are not inferred.

### Check on the Haar-pair exchange for three bonds

The [parallel chain paper §§2–4](ParallelChainsAndTheRemainingWilsonLoopPrediction4D.md#L43) at `268e92bdc5` uses a mixture of separately normalized children at one trial. Its conditional free column has the same form as (20) when its recorded data miss it. Its trial density and mixture are different from (1). Here is the independent three-bond check, including a sharpened cap price. It will also distinguish the measure argument from the longer exchange below.

Align the three bonds at fixed held field. For endpoints fixed, write $\Phi$ for the sum of the three consecutive dot products and the two interior field products, so $W_3=\int e^{2\beta\Phi}$ in the two interior links. In the product of two such integrals the four internal links have independent Haar **reference** law. Write the two paths as $x_i,\tilde x_i$, $m_i=(x_i+\tilde x_i)/2$, $d_i=(x_i-\tilde x_i)/2$, $0\le i\le3$. On the two interior pairs condition on $m_1,m_2$. Each $d_i$ has length $\sqrt{1-|m_i|^2}$ and the uniform direction in $m_i^\perp$, independently. Indeed at fixed pair dot product the two normalized axes are an invariant orthonormal frame by transitivity of the orthogonal action, and the dot product determines the two lengths. This disintegrates **the reference**. The two Wilson exponentials still weight these directions jointly.

For $0<|m_i|<1$ take a measurable frame in $m_i^\perp$ by projecting the coordinate basis in order and skipping dependent vectors. Any fixed pair of rotations in those two frames, chosen using only the sums and held data, preserves the joint conditional reference. Averaging them independently over Haar $\mathrm{SO}(3)$ resamples both directions uniformly for every input. Reconstruct the two links by $m_i\pm d_i^{\rm new}$. If the evaluated weight uses $-d_3$ at the endpoint, its integral over this randomization and the original reference is exactly the exchanged product $W_3(x_0,\tilde x_3)W_3(\tilde x_0,x_3)$. The end variables are parameters throughout. At $|m_i|=1$ the difference is zero and remains fixed. At $m_i=0$ one can use Haar $\mathrm{SO}(4)$ on the full sphere. Both exceptional **interior** cases are null in the product integrals and under the positive finite weights, for every choice of end pins. No two-sphere cap probability is asserted on the three-sphere fiber. Coincident or antipodal **endpoints** require no exclusion.

Choose $b_1,b_2$ with
$$
 |b_i|=|d_i|,\qquad b_i\perp m_i,d_i,\qquad b_1\cdot b_2\ge d_1\cdot d_2 .
$$
Indeed when both differences are nonzero take a unit vector $e_1$ perpendicular to $m_1,d_1,m_2$ in $\mathbb R^4$. Its projection on $\{m_2,d_2\}^\perp$ has length $\sqrt{1-(e_1\cdot\widehat d_2)^2}\ge|\widehat d_1\cdot\widehat d_2|$ since $m_2\perp d_2$ and $e_1\perp\widehat d_1$. Hats indicate unit vectors. Take $e_2$ along that projection, arbitrary in the subspace when it vanishes, and $b_i=|d_i|e_i$. A zero difference permits $b_i=0$ there and any admissible choice for the other.

Keep every $m_r$ and replace the four differences by
$$
 d_0,\qquad d_1/2+\sigma\sqrt3\, b_1/2,\qquad
 -d_2/2+\sigma\sqrt3\, b_2/2,\qquad -d_3
$$
with a common fair $\sigma=\pm1$. The paired paths $m_r\pm d_r^{\rm new}$ are unit and have exchanged final endpoints. Both interior field contributions cancel **exactly in the sum of path values**, for either choice of $\sigma$. On a bond the pair sum is $2(m_r\cdot m_{r+1}+d_r\cdot d_{r+1})$. The expected old minus new difference is $d_0\cdot d_1$ on the first bond, $d_2\cdot d_3$ on the last, and
$$
 \tfrac52 d_1\cdot d_2-\tfrac32 b_1\cdot b_2\le d_1\cdot d_2
$$
on the middle one. The total is at most three.

The preferred choice itself **does not preserve** the reference. It gives $d_1^{\rm new}\cdot m_2=d_1\cdot m_2/2$ for either sign, hence divides the conditional second moment of this projection by four when the sums are nonparallel and both interior differences nonzero. This is why no such change of variables is made. The preferred directions only specify moving caps inside the independent Haar average. Use the choice prescribed above also when $d_1\cdot d_2\le0$, taking $b_1$ perpendicular to $m_2$ throughout.

At each interior site take the cap of probability $a=1/(4\beta)$ about its preferred unit direction on the two-sphere. Its normalized mean is $(1-a)$ times that direction, by the uniform axial coordinate on $[-1,1]$. For each sign, restrict to the two caps, pay $a^2$, then average the two lower bounds with equal weights. Over both the caps and the sign, the old minus new pair action in $\Phi$ units is at most
$$
 (1+a)(d_0\cdot d_1+d_2\cdot d_3)
          +(2-(1-a)^2)d_1\cdot d_2\le3+4a-a^2.
$$
Here the expected middle difference product is at least $(1-a)^2 d_1\cdot d_2/2$ by the common sign. Jensen gives $\operatorname{Cross}((4\beta)^2 e^{6\beta+2})$ after integrating, since the swapped integral dominates the incoming one times $a^2 e^{-2\beta(3+4a-a^2)}$. The bound compares **partition functions**. For normalized rows use the cancellation at the end of the four-bond audit. It would be invalid to average as if the physical conditional law itself were invariant under the rotations.

### A five-bond improvement using unequal weights

There is an extra degree of freedom in root 1762's geometric comparison. One can take the two lifts with unequal probabilities. This permits **four** internal links and **five** bonds. The following argument is on paper. It does not require changing either Gibbs path by a Haar-preserving alignment chosen from the paths.

Use $W_5(x_0,x_5)=\int e^{2\beta\Phi}dx_1\cdots dx_4$ where $\Phi=\sum_{i=0}^4 x_i\cdot x_{i+1}+\sum_{i=1}^4 a_i\cdot x_i$, $|a_i|\le4$, after fixed frame changes. Write $M(x_0,x_5)$ for the maximum of $\Phi$. Take two maximizing paths and use $m_i,d_i$ as above. Put $\alpha=\pi/5$, $c_i=\cos(i\alpha)$, $s_i=\sin(i\alpha)$ and $r_i=s_i|d_i|$, with $r_0=r_5=0$ exactly. For each of the two crossed paths separately set $z_i^\pm=m_i\pm c_i d_i$. Thus $|z_i^\pm|^2=1-r_i^2$. The endpoints already match the desired crossed pins.

Fix one of these choices and suppress its superscript. On indices with $r_i>0$, find a unit $u$ and a real $a$ with
$$
                         u\cdot(z_i/r_i)=a .
$$
There are at most four points in $\mathbb R^4$. The differences from the first span at most three dimensions, so a common unit normal to those differences suffices. If there are no such points just use the given path. Take the two real roots $\lambda_-<0<\lambda_+$ of $\lambda^2+2a\lambda-1=0$, with probability $-\lambda_-/(\lambda_+-\lambda_-)$ on the positive root. Then $E\lambda=0$ and $E\lambda^2=1$. For the entire path use the **same** draw, setting
$$
                         x_i^*=z_i+r_i\lambda u .
$$
All lengths are one by the quadratic, including the unchanged sites with $r_i=0$. No lower bound on $r_i$, angle of independence, or upper bound on the root sizes is needed. The two crossed paths may use different normals and probabilities.

Each new spin has expectation $z_i$. Its dot product with the next has expectation $z_i\cdot z_{i+1}+r_i r_{i+1}$. Hence all linear field terms in the sum of the two actions agree **in expectation**, and on each bond the old sum minus the expected crossed sum is
$$
  2[(1-c_i c_{i+1})d_i\cdot d_{i+1}-s_i s_{i+1}|d_i||d_{i+1}|]
      \le 2(1-\cos\alpha).
$$
The inequality uses $1-c_i c_{i+1}\ge0$ and $c_i c_{i+1}+s_i s_{i+1}=\cos\alpha$. Taking the two maxima at the crossed pins only increases those expected values. Thus
$$
 M(x,z)+M(y,w)-M(x,w)-M(y,z)\le d_5=10(1-\cos(\pi/5))<1.910 .
$$
Using fair signs when $a\ne0$ would give mean $-a$, losing the field cancellation. A common perpendicular to the four vectors themselves need not exist. The proof concerns expectations used to compare extrema, without asserting that $x_i^*$ has the integration law.

Two exact checks on this step use legal unit links and fields within the staple bound.

* For independent roots at successive sites take constant opposite paths $e_1,-e_1$ and zero fields. The paired expected crossed value becomes $2\sum_{i=0}^4 c_i c_{i+1}=5\cos\alpha$, since the terms with angles $(2i+1)\alpha$ sum to zero. The loss from ten exceeds $d_5$. The common draw recovers the missing $\sum 2s_i s_{i+1}$ exactly.
* For fair probabilities take orthogonal unit vectors $e_0,e_1$, put $d_i=e_1/\sqrt{1+s_i^2}$ and $m_i=r_i e_0$ at all sites, and set the four fields equal to $4e_0$. The paths $m_i\pm d_i$ are unit. For each crossed path $u=e_0$ is admissible with $a=1$. Fair weighting erases the expected $e_0$ component. The crossed pair has expected value at most ten, while the incoming field terms alone give $8\sum_{i=1}^4 r_i>16$ since $s_i>1/\sqrt3$ there, and all incoming bond terms are nonnegative. These are checks on the pointwise comparison, without assertions that those paths are Gibbs maximizers.

Here is the full price for the integral. Move each of the four internal links from a fixed maximizer through a chord of length at most $\xi=(30\beta)^{-1/2}$. The ambient first-order coefficient at each site is its field plus the two neighbors. At a maximum this is a nonnegative multiple of that link, of norm at most six, including zero. Since the dot product of a unit link with its displacement is minus half the squared chord, these four terms together lose at most $12\xi^2$. The three quadratic products of neighboring displacements lose at most $3\xi^2$. There are no higher terms. The product of the four translated Haar caps has probability $b(\xi)^4$, giving
$$
 e^{-1} b(\xi)^4 e^{2\beta M}\le W_5\le e^{2\beta M},\qquad
 \operatorname{Cross}(F_5^2),\quad
 F_5=e^{d_5\beta+1} b(\xi)^{-4}.
$$
Both lower estimates at the crossed endpoints are paid, including when input paths coincide or are antipodal. This argument uses compactness only to choose maxima for a fixed comparison. No optimization over fields inside the Gibbs integral, implicit Jacobian, or uniform positive probability of selecting one of the two algebraic roots is needed.

### Normalized transmission and column count

Use $(d,F)=(4,F_4)$ for the existing theorem, or $(5,F_5)$ for the improved paper result. For $m$ consecutive bonds let $l+1=\lfloor m/d\rfloor\ge1$. On the first $d(l+1)$ bonds root 1763's finite product inequality gives cross ratio at most $1+\omega(m)$ where
$$
                   \omega(m)= F^2 e^{-l/F}.
$$
In the five-bond case use the generic product bound, since $W_5$ with its positive left factor is continuous by compact integration and satisfies the displayed cross bound. A trailing kernel preserves this inequality by integrating the two endpoint arguments against their respective positive factors in the four-point inequality. The same works at the start and for reversal. No cumulative factor of $F^2$ per block occurs.

For a conditional output row, the ratio at two different input pins has maximum divided by minimum at most $1+\omega(m)$, with mean one under the denominator row. Therefore it lies in $[(1+\omega(m))^{-1},1+\omega(m)]$ at **all** outputs. The same holds for the ratio to the output marginal by mixing. For any centered unit input function in its true marginal, the conditional prediction therefore has absolute value at most $\omega(m)$ by Cauchy applied to the reverse density minus one. Define $\alpha(m)=\min(1,\omega(m))$ as the resulting centered norm bound, using one for $m<d$.

For all columns together each nonempty support $S$ has norm at most $\alpha(m)^{|S|}$. Thus if $u$ and $v$ are any two square-integrable endpoint functions, with all other endpoint coordinates and all angular degrees allowed, writing $u_0=E[u\mid\mathcal Z]$, $v_0=E[v\mid\mathcal Z]$,
$$
 \left| E[uv]-E[u_0v_0]\right|
 \le \alpha(w)\|u-u_0\|_2\|v-v_0\|_2.                                      \tag{21}
$$
This uses orthogonality of the complete conditional support expansion, then Cauchy over the observed complement. It applies to the actual signed scalar and its dual tests. The bound is for the sum over nonempty supports. A sum of separate operator norm bounds would introduce an unwanted count.

### Localizing the held means

Let $\mathcal A$ hold the unselected near tangents, and just the held raw links used by the fields $a_0,\ldots,a_{s-1}$ and transports $O_0,\ldots,O_{s-1}$ on the columns. Define $\mathcal A'$ in reverse at the far end. These sigma fields have disjoint coordinate sets for large $R$; they need not be independent. They do not specify the column values at the cut heights. Write $\mathbf x_s$ for the vector of these values on the near side. Under (20),
$$
 E[u\mid\mathcal Z,\mathbf x_s]=E[u\mid\mathcal A,\mathbf x_s].
$$
Indeed the fixed-end conditional integral uses exactly the first $s$ sites, their internal interactions and the last edge into the cut, normalized by that integral without $u$. The field at the cut cancels. By the column contraction conditional on $\mathcal Z$,
$$
 \|E[u\mid\mathcal Z,\mathbf x_s]-u_0\|_2\le\alpha(s)\|u-u_0\|_2 .
$$
For the next step one must take care with the sigma fields. The last display **alone** bounds an approximation using the extra values $\mathbf x_s$. To remove them, fix the near data $\mathcal A$ and compare two possible boundary vectors at $s$. The near-end law in a column given its cut is the reverse row of the $s$-bond product, with a free-end field. This includes the unselected links in $\mathcal A$ and uses no field at the cut. Therefore the ratio of the output densities for any pair of pins at $s$ is between $(1+\omega(s))^{-1}$ and $1+\omega(s)$. At fixed pins the conditional near links in the separate columns are independent. This follows first at $\mathcal Z$ and then at $\mathcal A$ since the conditional product depends only on $\mathcal A$ and the pins.

For $J_c$ columns the ratio at the initial vector is thus at most $1+\varepsilon$, with
$$
 \varepsilon=(1+\omega(s))^{J_c}-1\le\exp\{J_c F^2 R^{-16}\}-1 .
$$
The same bound holds against their mixture given $\mathcal A$, with the actual generally dependent cut distribution. Here $J_c=O(nR^3)$ with an absolute geometric constant, $F^2\le R$ eventually for either choice since $5c_1<1$, and $(s/d)-1\ge16F\log R$. Hence $\varepsilon\le R^{-10}$ at fixed-tuple onset. Conditional Cauchy, then integration, gives
$$
 \|E[u\mid\mathcal A,\mathbf x_s]-E[u\mid\mathcal A]\|_2
            \le\varepsilon\|u\|_2.
$$
Taking the projection onto $\mathcal Z$ of this difference gives $\|u_0-E[u\mid\mathcal A]\|\le\varepsilon\|u\|$. The tower here uses $\mathcal A\subset\mathcal Z\subset(\mathcal Z,\mathbf x_s)$ and the fixed-end identity. The reverse result holds for $v$. This extra comparison avoids inferring conditional independence of the cut values after integrating the other links.

### Whole product and original stopped test

Let $T_k$ predict a function at $Y(i_{k+1})$ on $Y(i_k)$. Define $H_k$ by the bilinear form
$$
             \langle u,H_k v\rangle=E[E[u\mid\mathcal A]E[v\mid\mathcal A']].
$$
It is a contraction, preserves constants and means, and keeps the joint marginal of the two collars, **including** everything produced by integrating the intervening links. By (21) and the two localization bounds,
$$
 \|T_k-H_k\|\le\alpha(w)+2\varepsilon\le3R^{-10},\qquad
 \|T_0\cdots T_{K-1}-H_0\cdots H_{K-1}\|\le3KR^{-10}.                     \tag{22}
$$
The second estimate is the ordered single-difference telescope with the untouched factors on one side and replaced ones on the other. It covers every number of replacements and all overlaps of choices across stages. No commutation of successive conditional operators is used. The bounds are uniform in the chamber choices described here. The endpoint functions of the successive replacements are just square-integrable functions in the actual endpoint spaces.

For a function $v$ of $Y(i_0)$ let $\mathcal L v$ be the direct-sum vector of true visited prefix differences of $v1_{G_e}$. Its norm as a linear operator is at most two by the argument following (2), which needs only that $v$ is wall measurable. With $F_K=E[X\mid Y(i_K)]$,
$$
 D_j(t)=\|\mathcal L T_0\cdots T_{K-1}F_K\|,\qquad
 D_{\rm held}(t)=\|\mathcal L H_0\cdots H_{K-1}F_K\|.
$$
All the conditional densities, policies and indicators in $\mathcal L$ are the original ones. In particular this definition does not replace a denominator by a held-mean density. Screening one wall at a time gives the first equality. Equations (22) and (1) of P give
$$
 \boxed{\displaystyle
 \left|\int_0^1 D_j^2-\int_0^1D_{\rm held}^2\right|
 \le 24 K R^{-10} BnR^5\le24 BnR^{-4}.}                                 \tag{23}
$$
Indeed the norm difference is at most $6KR^{-10}\|F_K\|$ and the sum of the norms at most $4\|F_K\|$. This accounts for the signed cross term at the square and the full radial multiplicity. On this grid it remains necessary and sufficient, up to the shown error, to control the indicated **held** scalar on the actual projected input. A small bound on (21) does not imply that its empty term is small. In particular the two retained collars can carry correlated loop observables.

## 8. What is required of the localized scalar

There is an exact signed accounting even after the replacements. Define $g_K=F_K$ and $g_k=H_k g_{k+1}$. At step $k$ write
$$
 v_k=E[g_{k+1}\mid\mathcal A'],\qquad
 u_k=E[v_k\mid\mathcal A],\qquad g_k=E[u_k\mid Y(i_k)] .
$$
The last equality follows by duality from the bilinear definition of $H_k$. All projections use the common original finite-volume law, with the indicated retained coordinates integrated each time. Define $E_k=\|g_k\|^2$. Orthogonal projection gives
$$
 E_{k+1}-E_k=
 \|g_{k+1}-v_k\|^2+
 \|v_k-u_k\|^2+
 \|u_k-g_k\|^2 .                                                          \tag{24}
$$
This telescopes the *modified* sequence and is never added to the unmodified losses in (14). The middle term is the integrated smaller signed mass (18), with $Z=v_k$, $Y=\mathcal A$. These signed densities are formed by integrating over the actual joint measure of the two collars. Even a function constant in all the free column variables can have a nonzero middle loss. A test at fixed $\mathcal Z$ cannot detect it.

For example, put
$$
 r'_k=\frac{\int O_u(v_k,\mathcal A)\,du}{\int b_u(v_k)\,du}
$$
with value one for zero denominator. Then $0\le r'_k\le1$ and $E_k\le(1-r'_k) E_{k+1}$. A lower bound of $8\log R$ over $K$ bands would pay the remaining energy at that $t$. This would require only an average of $8\log R/K=R^{-1+\Delta_d c_1+o(1)}$. The five-bond exponent $1-\Delta_5 c_1$ is approximately $.645239$, compared with $.535611$ from the exact finite four-bond result and $.256978$ using only the one-face estimate. The improvement concerns the number of available bands. One may restrict this test, for example, to the times with $E_0>R^{-2}$ and bound the other times by $4R^{-2}$ directly. By (23), (24) and §1, such a result would imply the desired integrated bound. In this last sufficient test the terminal input is the actual projected source on the specified path. No estimate on arbitrary unit vectors is necessary. I have not shown the required sum. Simply using the area-based lower bound from deleting all crossing factors at each step gives at best a guaranteed factor of the form $\exp(-C\beta n R^3)$, which misses the stated scale. The physical cost in (11) concerns another grid and another multiplier, so it does not exclude this test either.

### What whole-wall exchanges actually lose on this retained scalar

A more direct test of the middle term in (24) separates two mechanisms. One of them is provably too small, even **after weighting by the actual scalar**. Fix $k,t$ and abbreviate $v=v_k$, $u=u_k$, $H=BnR^5$. Both have modulus at most $H$, since the successive operators are conditional integrations. Take the ordered list of data
$$
 \mathcal A,\quad Y(i_k+s+3),\quad Y(i_k+s+4),\ldots,
             Y(i_k+3s-3),\quad \mathcal A'.
$$
The collar entries mean the corresponding coordinate vectors. They only meet their respective sides of the intervening walls. By screening as in (2) the list has a Markov law with strictly positive marginal and transition densities. Its **internal** transitions use the original joint wall law, integrating out the normals, all unobserved links and both sides. In particular the correlations between boxes in the torus enter the transitions. There is no conditioning on either collar value when defining an internal transition. A conditional law of the later items given the past depends only on the latest separator, so this factorization also holds after discarding links in the two end regions.

Take two independent samples of the list at this $t$. At each position retain the unordered pair of values and label its entries 1 and 2 in some fixed Borel order. Write $\delta z$ for the value of an endpoint scalar on entry 1 minus its value on entry 2, divided by $\sqrt2$. For an edge of the list with conditional density $P$ put
$$
 D=P(b_1\mid a_1)P(b_2\mid a_2),\qquad
 S=P(b_2\mid a_1)P(b_1\mid a_2),\qquad
 c=\frac{D-S}{D+S}.
$$
Here $a_1,a_2$ and $b_1,b_2$ are the ordered entries at its ends. Use any labels for coincident values, which have probability zero. One can use either orientation by Bayes, since all one-end factors cancel. Conditional on all the unordered pairs, the first labeling relative to the actual copies is fair and the successive relative signs are independent with means $c$. Indeed each labeling has weight given by the same initial product times a product of factors $D$ or $S$ according to whether each label was kept or exchanged. The change from vertex labels to first label and edge signs is bijective. This uses only permutations of two copies of the same data space at each node.

Let $C$ be the product of the $c$'s. Then $E(\delta u)^2=\|u\|^2$, $E(\delta v)^2=\|v\|^2$, and $E[C\,\delta u\,\delta v]=E[uv]=\|u\|^2$ by the two-copy covariance identity and the actual projection defining $u$. Consequently
$$
 \|v-u\|^2=E(\delta u-C\delta v)^2+E[(1-C^2)(\delta v)^2].
                                                                         \tag{25}
$$
The two summands together are **one** term in (24). Orienting any unordered pair differently does not change the result.

For each edge joining consecutive full walls, the mean of $1-|c|$ is the overlap of their two-copy law and its exchange at one end. To see this use the original ordered density $D$ times the two starting marginals and symmetrize in the final labels. The factor $2\min(D,S)/(D+S)$ then integrates to the overlap. Its affinity upper bound is
$$
                    \iint \rho(p_y,p_{y'})^2\,d\mu(y)d\mu(y'),
$$
where $y,y'$ are the farther tangents at this edge. This follows by integrating the geometric mean separately over the two nearer tangents, reversing the transition by Bayes if needed. Section 4 **before** the change to $\pi$ applies at width one, for every such pair of consecutive radii in (2). In particular the last display is at most $2^{1-R^{2.9}/2}+e^{-R^{2.9}/8}$ eventually, since $\rho^2\le\rho$. For the two *end* edges of the list this need not hold. Keep their signs and magnitudes exact.

Write $C_\partial$ for the product of the two end coefficients and $\sigma$ for the sign of the product on the internal edges (choose either sign at zero). Then
$$
 E|C-C_\partial\sigma|\le
 w\left(2^{1-R^{2.9}/2}+e^{-R^{2.9}/8}\right)=:\epsilon_{\rm ex}.
$$
Indeed $1-\prod |c|\le\sum(1-|c|)$ internally. Using $(\delta v)^2\le2H^2$, the part of the second term of (25) from internal loss of squared magnitude is at most $4H^2\epsilon_{\rm ex}$. After integrating over $t$ and adding over the $K$ bands this is $o(nR^{-A})$ at fixed-tuple onset for **every fixed** $A>0$, since $Kw\le R$. Thus a proof relying on ambiguity of these internal whole-wall labels alone cannot pay a fixed or polynomial loss on a scalar of appreciable energy.

For a version with no end edges left over, enlarge the near observation to the first intervening full wall $Y_-$ and project $v$ to $u_-=E[v\mid Y_-]$. Set $v_+=E[v\mid Y_+]$ at the last such wall. The separator property gives $u_-=E[v_+\mid Y_-]$, $u=E[u_-\mid\mathcal A]$. It follows in squared norms that
$$
 \|v-u\|^2=\|v-v_+\|^2+\|v_+-u_-\|^2+\|u_--u\|^2.
$$
Apply (25) to the intervening walls only and use $|\delta u_-|,|\delta v_+|\le\sqrt2 H$. Equivalently use $\|v_+-u_-\|^2=E[(\delta u_-)^2+(\delta v_+)^2-2C_{\rm int}\delta u_-\delta v_+]$, with $C_{\rm int}$ the internal product. This proves
$$
 \begin{split}
 \big|\|v_+-u_-\|^2-Q_k\big|&\le 4H^2\epsilon_{\rm ex},\\
 Q_k&=E(|\delta u_-|-|\delta v_+|)^2\\
    &\quad+4 E\!\left[|\delta u_-\delta v_+|
             1_{\{\sigma\,\delta u_-\,\delta v_+<0\}}\right].
 \end{split}                                                              \tag{26}
$$
The sign in (26) is the actual preferred matching through the integrated Wilson edges. The two resulting costs are disagreement of the magnitudes and disagreement of the order of the two predictions. They need not be small just because the labels can be matched. The edge calculation does not replace this sign by an independent coin or by a prescribed orientation.

One sufficient route is now $\sum_{k<K} Q_k/E_{k+1}\ge 9\log R$ whenever $E_0>R^{-2}$. Indeed $E_{k+1}\ge E_0$, so the accumulated normalized errors are at most $4 K R^2 H^2\epsilon_{\rm ex}=o(1)$. The nonnegative losses in (24) then give the preceding $8\log R$ contraction using $1-x\le e^{-x}$, including the two end losses only once. I have no such lower bound for the actual signed magnitudes or order discrepancies. Equations (25)–(26) rule out charging a polynomial fraction to internal sign uncertainty at these spacings. They place no upper obstruction on the signed disagreements or on the end losses.

## 9. Relation to the common event and status

[JointExcessVarianceHyp](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L766) fixes the schedule, channel data and constants before $n\ge1$, the ordered channel map and $0<\delta\le r_{\rm UV}$. It asks for a finite nonnegative prefactor and an eventual cutoff for those data, then all separated placements. At each such placement **one** measurable $E$ serves every $W\in E$, every $0\le j'<R$, every real tuple $a_i$ of the prescribed absolute magnitudes and every $r\in[0,1]$. Its [signed quantity](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L134) is
$$
 \sum_i a_i^2\operatorname{Var}_{P_i,W,r a_i}(H_i)
             -\operatorname{Var}_{\rm torus,r}\!\left(\sum_i a_i H_i\right)
 \ \ge -n C_v ,
$$
where $H_i$ is the core sum and $P_i$ uses radius $R+j'$. It also requires the $D^n$ exponential oscillation test on $E$ and ordinary exceptional mass at most $C_{\rm lf}e^{-\gamma_{\rm lf}R}$. The implication [jointMomentClause_of_jointExcessVariance](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L807) has further continuity, translation, locality, schedule and positivity hypotheses. The [annulus mean](Aperanton/UVCompositeOperatorLocalization4D.lean#L925) averages the $R$ centered ordinary conditional values at $R+j'$ with weight $1/R$. The [checked annulus_head](Aperanton/ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D.lean#L267) uses $\beta/384$, not the full physical strength for the two exponent-five representatives.

The auxiliary count in (11) is for a pair of draws of a different law. It is not an allowed exceptional set for that Lean hypothesis. The contact grid near $3R/5$ is an internal comparison, not the outer sequence $R+j'$. Equation (23) uses no event deletion and holds in expectation with the actual stopped prefixes in §1. It does not provide a uniform statement under incomparable records, a child mixture inserted at each interpolation time, a moving observational mask, or charges that modify the free strips. A uniform-in-$t$ statement on a single common event cannot be deduced by integrating the clean energy. None of these changes of quantifiers is used in the paper.

The thin-grid conditions (15)–(19) remain sufficient. On the wide grid the unresolved quantity is the original stopped operator applied to $g_0$ in (23)–(24). The equivalence there concerns integrated energy at the stated error. No new Lean root, all-channel result or continuum mass gap is claimed.
