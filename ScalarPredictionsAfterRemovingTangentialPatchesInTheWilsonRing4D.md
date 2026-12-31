# Scalar predictions after removing tangential patches in the Wilson ring

27 December 2026, Integrated Ring, paper proof. Source cut `6d3c1b3cbc760eaaa18aa49b46efe7e2df3f74d8`. No new Lean claim. The full clean energy bound is open.

I obtain a simultaneous omission estimate for the actual signed scalar, including unbounded angular degree. On a surface of order $R^3$ it allows $R^{3/2-o(1)}$ whole patches at a time. It acts on the part of the prediction orthogonal to **actual conditional expectation** on the remaining links. A second estimate tests additive scalar modes directly. The two tests have different limitations. Equations (13)–(28) give the integrated prices and the precise part still needed.

## 1. Law, signs and scope of the prefix

Use the following papers in this directory.

* [J §§1–3](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L5) at `dddda8d65a`, especially (4)–(6).
* [H §1](HiddenVarianceAndPropagationOfTheCleanWilsonContactScore4D.md#L5) at `c25e824cb3`, [G §§1–3](InformationAcrossGaussianSectionsOfTheWilsonContactRing4D.md#L5) at `430571dc15` and [V (3)](WeightedRemovalOfNearlyAlignedPlaquettesInTwoWilsonSpectra4D.md#L100) at `021162df22`.
* Compare [L §6](SimultaneousLayerFluctuationsInThePinnedWilsonReturns4D.md#L217) at `c3d716b689` and [the same-trial calculation](LocalAngularLossInTheInvariantWilsonTransfer4D.md#L5) at `2f341d46bc`, especially its (12)–(14). It uses the half-sum of two separately normalized child laws after holding a trial. I use its tangential geometry and prove the comparison in the law below. I do not identify the trials, weights or conditional centers.

Use probability Haar on each positive link in the periodic four-cube, $4\mid N$, $N>8R+8$, plaquette exponent $2\beta\operatorname{Re}U_p$ on unit quaternions. The deficit is $|1-U_p|^2$. Write $\mathsf W$ for the normalized ordinary Wilson law. Set $M=\lfloor R/2\rfloor+1$, $a=\lfloor3R/5\rfloor$, $b=\lfloor4R/5\rfloor$. For $h=(1,k,l)$ equal to F112 or F123 and either sign in each slot, use
$$
 E_h(v)=8\operatorname{Im} U_{01}(v)\cdot\operatorname{Im}
  (U_0(v)U_{kl}(v+\hat0)U_0(v)^{-1}-U_{kl}(v)),\qquad
 S_i=\frac{32R\epsilon_i}{c_{h_i}}\sum_{v\in z_i+[0,M-1]^4}
     (E_{h_i}(v)-\mathsf W E_{h_i}(0)).
$$
Here $c_h>0$ are fixed. See [raw and raw_eq](Aperanton/ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D.lean#L46), [the transported difference](Aperanton/IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean#L162) and [boxTilt](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L704) with $p=5$. The set is the translated [coreBox](Aperanton/MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean#L507) as in [coreBoxAt](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L477). The stencils have $|E_h|\le16$. Take the physical schedule of H, $R=\lfloor\delta/(16a_m)\rfloor$, $\beta\ge1$,
$$
 \beta=c_1(\log R+(51/121)\log\log R)+O_\delta(1),\qquad c_1=11/(6\pi^2)
$$
([schedule form](Aperanton/TwoLoopRescaledSchedule4D.lean#L249), [slope evaluation](Aperanton/AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D.lean#L1105)). Bounds are uniform in positions with $a_m d_\infty\ge\delta/3$, exteriors, $t\in[0,1]$, heads and signs. Fix constants before the finite tuple of length $n\ge1$ and physical separation, then take the common late onset for those data. In particular $\beta\le\log R$ eventually. No volume limit is taken inside a conditional expectation.

Use either experiment with density $e^{B_t}/E_{\rm ref}e^{B_t}$ relative to its reference. Put $X=\dot B_t-E_t\dot B_t$ with this **global** center.

1. For a ball through $b$, let $\nu_y$ be the normalized ordinary filling at exterior $y$, $y_*$ a maximizer of $\nu_y(e^{S_i})$ for this head and sign, $\Delta_i$ the crossing exponent at $y$ minus that at $y_*$. Use the product of $\nu_{y_*}$ at the separated balls, $B_t=\sum_i[(1-t)S_i+t\Delta_i]$. The endpoints are the source-tilted maximizing fillings and the ordinary $y$ fillings. The score retains $\Delta_i-S_i$ together.
2. On the torus the reference is $\mathsf W$, $B_t=t\sum_i S_i$. Use a single partition function.

In either case, writing $c_*=\min_h c_h$, one may take $B=1024/c_*+10^6$ and
$$
 |X|\le B n R^5,\qquad \int_0^1 E_t X^2\,dt\le B n R^5.                  \tag{1}
$$
Indeed each stencil sum contributes oscillation at most $1024R^5/c_*$. Crossing faces meet a last-layer link and there are at most six faces per link, with at most $320R^3$ links there and oscillation at most $8\beta$ per difference. The integral is the endpoint change of the mean of $\dot B_t$ by finite-volume differentiation. Constants from the ordinary center cancel in this derivative.

Take $0\le j\le5$ fixed, using J's sufficiently large fixed buffer $D$. The contact $C_j$ contains all positive links with base radii $a\pm jD$ in all boxes, with a single layer at $j=0$. At an actual prefix let $E_-$ be the conditional expectation, $v_e$ the six staple sum and $G_e=\{|v_e|>s_0\}$ with $s_0=1/10$ or $1/4$. For the next link use
$$
 k_e(q)=\frac{e^{2\beta q\cdot v_e}}{\int e^{2\beta q'\cdot v_e}dq'},
 \quad p_e=E_- k_e,\quad
 L_e(q)=\frac{E_-[X1_{G_e}k_e(q)]}{p_e(q)}-E_-[X1_{G_e}],
 \quad D_j^2(t)=E_t\sum_{\rm visited}\int p_e L_e^2.                     \tag{2}
$$
This is J (5) with its original denominator even on a dirty environment. The bare row follows by holding all other links, since $X,G_e$ and the prefix ignore the next value at that stage. A known isometry of the trial coordinate just transports this density. The proof includes deterministic orders and predictable choices of distinct raw links with stopping based on data so far and independent coins, with rules jointly measurable in the data and $t$. A coordinate solve needs to give the same sigma fields and transported densities to be covered. No selection on future survival, pin through the free boxes or internal charge factor is inserted.

## 2. A scalar across tangential layers

Let $Y(i)$ be the tangential links (both ends on the indicated shell) at the two radii $a\pm i$ in each box. A face spans at most two consecutive vertex levels. No face uses an edge going strictly to the lower side of a level and one going strictly to its higher side. Thus its tangent links separate the two sides after the other links, including the normal links, are integrated with their Wilson weights. All arguments below concern the union of the two walls at each index. Take indices in
$$
 i_{\min}=(j+1)D+4\ \le i\le\lfloor R/12\rfloor.
$$
Both source supports and the outer exponent are strictly beyond the two walls with order-$R$ clearance at the extreme index. There are no overlapping boxes of different origins. Set $F_i=E_t[X\mid Y(i)]$, $I_i=E_t F_i^2$. For $i<i'$ in this interval the sides factor at $Y(i')$ and
$$
 F_i=E_t[F_{i'}\mid Y(i)],\qquad d(i,i')=E_t(F_i-F_{i'})^2=I_{i'}-I_i.
                                                                         \tag{3}
$$
These are separated sigma fields. Towering here requires the stated screening. The same projection $F_i$ can replace $X$ in every increment (2), with the original flags. In particular
$$
 D_j^2(t)\le(1+\sqrt{n\eta})^2 I_i\le4 I_i,\quad
 \eta=640R^3 C_{.01}\exp[-(1089/50-2s_0-26s_0^2/25-.01)\beta].            \tag{4}
$$
For the unflagged part this is orthogonality of prefix differences. For the omitted increments, Jensen on each conditional variance gives a total cost at most $E_t[F_i^2\sum_{e\in C_j}1_{G_e^c}]$. Indeed visitation of a fixed link is decided at the preceding prefix at each possible time and these visits are disjoint. Apply [J (3)–(4)](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L34) in the free star boxes given $Y(i)$, and the triangle inequality. $n\eta\to0$ since even at $1/4$ the slope times the indicated exponent exceeds 3. The estimate is averaged under the original stopped experiment. It asserts no uniform small price conditional on an arbitrarily prescribed rare prefix.

Only invariant data are tested by the signed conditional expectation before disclosure. Simultaneous gauges free on intermediate vertices preserve the score and the coordinate sigma fields of the walls. Averaging rotations of unframed normals does not remove a scalar tangent loop. At fixed neighboring tangents the continuous symmetry of their relative rotation can fail as in L §6. The scalar kept after omitting $A\subset Y(i)$ here is exactly
$$
 m(V)=E_t[X\mid V]=
 \frac{\int \dot B_t e^{B_t} dP_{\rm ref}(\cdot\mid V)}
      {\int e^{B_t} dP_{\rm ref}(\cdot\mid V)}
       -E_t\dot B_t,\qquad V=Y(i)\setminus A .                           \tag{5}
$$
The same formula uses the realized retained coordinates for a predictable omission rule whose selection probabilities cancel at those coordinates. A condition of constant Haar average in $A$ does not imply (5) vanishes. All projections below integrate with the indicated physical densities.

## 3. Filling with a plane of tangent pins

Here is the geometric step for a whole missing patch. The use of a smaller box inside the graded-mesh proof matters. Fix an integer $\ell\ge 3$. In a flat facet identify its plane with $s=0$ and center a four-dimensional box there. In the three-dimensional cube $[-\ell,\ell]^3$ of that plane let $A$ be all its edges having an endpoint strictly inside. All other tangent edges in the larger three-dimensional plane section are pinned. Use the standard lattice orientation, inverting on reversal. A pin on a boundary graph fixes a raw link. A free link of a four-box is an edge in the box contained in no boundary facet. Every face meeting a free link is contained in the box.

**Claim.** Given $g>0$, at a sufficiently large fixed dyadic half side $L_0=L_0(\ell,g)$, if all the plane pins are one, every energy minimizer with arbitrary compatible outer boundary has energy below $g$ in the inner four-box of half side $2\ell$. The energy is the sum of deficits, once per contained square. The statement includes exact pins through the annulus outside the hole. It concerns minimization in the free links subject to those pins.

Here are the details of a half-box construction. Use [the graded mesh file](Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean#L2602) at `a249012fa0` (root 2911). For $L=2^k\ge 8$ write $\mathcal E_r$ for energy at half side $r$, $D_L=\mathcal E_{8L}-\mathcal E_L$, and $m(x)=\min(x,x^{4/5})$. Its proof of `exists_filling_of_box_small` lines 2602–2641 constructs a shifted mesh box with **total** filled energy $\le C_0 m(D_L)$. Indeed `hEle` has $C_0=4194304 C_1^2 C_2$ in the notation there. It counts both plane orders, so also bounds the once-counted energy. Use `exists_mesh` (1274), `active_link` (963), `InBox` (878,918), `energyIn` (1420), `mem_places` (1858) and the shift at 2642ff. The coordinate intervals are
$$
 [v_i+2-2L,v_i+10L-2],\qquad -4L\le v_i<-3L .
$$
They contain $[-L,L]$, lie in $[-8L,8L]$ and have both endpoint distances from zero comparable to $L$. The filling agrees on all boundary edges. This stronger intermediate estimate cannot be replaced here by the final upper bound $D_L+C_0m(D_L)$ on the large box.

Take $L\ge 4\ell$. Extend the given upper half field below its plane by unit links. In the lower half the only extra nonzero squares can touch $A$ in the first step off the plane, hence are inside the small box. The shell price is at most $D_L$. Apply the preceding construction. Denote its box by $P\times[-b_-,b_+]$ and its filling by $W$. We need a field on $P\times[0,b_+]$ with unchanged top and vertical sides and **unit** bottom. Use the following bounded-distortion map from this half prism onto the filled prism.

* Keep the top and lateral boundary fixed. On the bottom send the central copy of $P$ scaled by $1/2$ about its center onto the full bottom at $-b_-$. Map the rim onto the sides from $-b_-$ up to zero, keeping the outer rim fixed. For a piecewise affine implementation triangulate the boundary of $P$ compatibly by ordering its vertices. The frustum between each boundary triangle of the three-dimensional base and its half copy has the usual ordered prism triangulation. Map corresponding vertices to the same outer vertices at heights zero and $-b_-$. Triangulate the inner copy by coning its boundary and use the dilation there. Triangulate the unchanged sides compatibly.
* Cone both boundary subdivisions to the center of the respective prism. This is a piecewise linear homeomorphism. More explicitly each frustum uses the simplices with first vertices on the smaller copy through an index and remaining vertices on the larger copy starting at that index, with the index repeated on the two levels. The parallel homothetic faces give nondegenerate simplices, as do the vertical target prisms. After scaling by $L$ the sizes range over compact positive intervals with finitely many simplex types. The map and its inverse thus have a common finite Lipschitz bound $K\ge 1$ independent of $L$ and position, in sup norm.
* Round mapped vertices to nearest lattice points in the box, with consistent ties. Join adjacent images by coordinate paths, keeping the identity edges on top and sides. For an edge of the bottom use a path in the lower boundary (bottom and lower sides). Indeed the rounded endpoints are on that boundary since at least one extreme coordinate is integral and is preserved, and their heights are nonpositive. At common facets use a shortest coordinate path. At different facets first reach their intersection by moving the second extreme coordinate, then use the second facet. Opposite parallel facets are excluded for $L>2K+4$, which we impose on the starting scale. Each path has length at most $P_0=\lceil 4(K+2)\rceil$. At a side-bottom seam use the identity. All lower boundary edges there are unit, including the equatorial rim since it misses $A$.
* Assign each half-prism link the $W$ product on its path, using the reversed word for the inverse. Each face becomes a closed walk of length $\le4P_0$. Sorting its signed steps by coordinate and canceling backtracks uses at most $(4P_0)^2$ elementary swaps of different axes. These walks stay inside the rectangular box, since a square spanned by two consecutive perpendicular steps fits whenever the three vertices do. Every swap costs at most the corresponding chord defect by bi-invariance. Cauchy bounds the squared defect by the number of swaps times the sum of their squared defects. All charged squares lie within $4P_0+2$ of the image of a starting vertex. Inverse Lipschitz continuity bounds the number of such starting vertices per square by $(2\lceil K(4P_0+4)\rceil+3)^4$. Thus one may multiply the energy by $C_P=6(4P_0)^4(2\lceil K(4P_0+4)\rceil+3)^4$.

Apply this separately on the reflected lower half. The two mesh boxes can differ. Their plane values agree everywhere because both set the entire hole to one and agree with the pins elsewhere. Top and side boundary values are preserved, including edges shared with unaffected faces. Every changed square is in one of the two half prisms and every square of the inner box is covered. Comparing to the old field gives a saving at least
$$
 \mathcal E_L-C_2' m(D_L),\qquad C_2'=2 C_P C_0.                           \tag{6}
$$
There is no multiplicative charge on the untouched part of the old shell. This is the reason for using the intermediate mesh box.

For a minimizer $\mathcal E_L\le C_2' m(D_L)$. Starting from $\mathcal E_L\ge g$, at successive scales $L\mapsto 8L$ the energies therefore grow at least geometrically by factor $1+1/C_2'$ and also satisfy $\mathcal E_{8L}\ge(\mathcal E_L/C_2')^{5/4}$. Once $\mathcal E_L>2\max(1,C_2')^5$ the logarithm of the ratio to $\max(1,C_2')^5$ grows at least by factor $5/4$. This contradicts $\mathcal E_L\le24(2L+1)^4$ after a fixed finite number of steps. This gives $L_0$, increasing it to leave strict clearance. The same argument with no pins follows from root 2911 directly. The pullback and pin assertions are paper arguments.

## 4. A normalized common component for the entire scalar patch

For each fixed $\ell$ take $m_\ell=|A|$, $u_\ell=1/(1000m_\ell\ell)$. Here and below a box centered at a selected facet point is entirely in the flat part at its intersection with the wall, and misses all other walls and all non-Wilson factors. The graph of pinned plane edges connects all vertices outside the open hole within the plane box. Fix a spanning tree there, with fixed root frame, so the tree edges become one. Call $V$ good locally if every pinned plane edge in this frame is within $\zeta_\ell$ of one. These pins depend only on unselected tangents.

Choose $g$ in (6) sufficiently small that when pins are exactly one, the minimizing $A$ links can be made within $u_\ell/2$ of one by gauges at the open hole vertices. In detail, choose paths in the small cube from one boundary vertex to every interior vertex and paths on its boundary to all other boundary vertices. Gauge the interior vertices by the path products. The products on the boundary paths are one. A tested edge then gives a loop of length at most $2(2\ell+1)^3+1=:b_\ell$ for simple paths. The same sorting estimate gives defect at most $b_\ell^2\sqrt g$. Take $g=(u_\ell/(4b_\ell^2))^2$. The gauges preserve the pins and all exterior links.

With $L_0$ now fixed, for some $\zeta_\ell>0$ the same conclusion within $u_\ell$ holds at every good $V$. Otherwise pass to a convergent subsequence of boundary data, pinned values in tree frame and minimizers with pin errors tending to zero. The free variables range over a fixed compact product. Comparing with any fixed free assignment passes minimality to the limit. A limiting interior gauge then works along the subsequence, a contradiction. The tree frame on the other vertices is fixed once the pins are specified. This argument applies without gauge transforming any fixed external history in the comparison of probabilities.

At fixed exterior and $V$ let $p_A$ be the **normalized** conditional marginal density of the links of $A$, with the free off-plane links integrated. Write $r_A$ for product probability Haar restricted and normalized on the $u_\ell$ caps at one in that frame, using a fixed frame on the open hole vertices. If $V$ is good,
$$
                         p_A\ge p\, r_A,\qquad p=e^{-\beta/\ell}              \tag{7}
$$
for sufficiently large $\beta$ depending only on $\ell$. To prove it use a minimizer placed by the preceding interior gauge. If $d_0$ is the number of other free links in the four-box, integrate them on caps of radius $v_\ell=1/(1000\ell\max(1,d_0))$ around that minimizer. Varying one link by chord $z$ changes the energy by at most $12z$ since there are six incident squares. On the indicated product the increase is at most $12(2m_\ell u_\ell+d_0v_\ell)\le .036/\ell$. The whole partition is bounded above by the maximum weight with probability Haar reference. Thus a common mass is at least
$$
 b(u_\ell)^{m_\ell} b(v_\ell)^{d_0} e^{-.036\beta/\ell},
 \qquad b(u)=(\phi-\sin\phi\cos\phi)/\pi,\quad \phi=2\arcsin(u/2).
$$
This proves (7) with its original normalization, even for hostile outer fields. The reference has no dependence on the off-plane exterior beyond $V$.

To check how often (7) applies, choose an enlarged half side $L_1$ around the same center. With all inner links in that larger box free, conditional on any outer links the probability that the test on $V$ fails is at most $C_\ell e^{-c_\ell\beta}$, for constants $C_\ell<\infty,c_\ell>0$. Indeed the entire plane graph in the $L_0$ box is flat to the required tree tolerance if all face defects there are $\le\zeta_\ell/[2(2L_0+1)^3+1]^2$, by sorting the tree loops in the full plane, including missing edges. Apply the unpinned minimizer argument to make its total energy less than half the square of that tolerance for the face defects. Here the initial scale covers the whole $L_0$ box. A uniform energy separation from the minimum now holds on failure. Product caps in all free links at the minimizer using $12$ per link as above retain at least half that separation at a fixed positive Haar volume. This proves the conditional estimate **before** observing the pins. It is not a claim about all pinned histories.

Take $\ell$ increasing by a diagonal convention. For integer $\ell\ge3$ fix the above radii and constants first. Choose increasing thresholds for $\beta$ such that (7) holds, $C_\ell e^{-c_\ell\beta}\le e^{-\sqrt\beta}$ and $W=10(L_1+2)\le\beta^{1/8}$, with $L_1>L_0+2>\ell+2$. Require also $\beta\ge\ell^8$. Take the largest eligible level. This gives $\ell\to\infty$, $W=R^{o(1)}$ and $p=R^{-o(1)}$. No effective small onset is implied. All choices are independent of field, interpolation, volume and tuple.

## 5. Simultaneous omissions and first order terms

Take $i'=i+W$ in (3). Place $J$ patches on the flat parts of $Y(i)$ with center distances at least $4(L_1+2)$ from each other and at least that far from the facet seams. Stay farther than $2W$ from contact and its row stars. Use a fixed grid of spacing $4(L_1+2)$ on the middle half of each facet, so $J\asymp nR^3/W^3$. A facet at radius $r$ has three coordinates ranging, for example, over $[-\lfloor r/2\rfloor,\lfloor r/2\rfloor]$. The two radii and the different origins give disjoint rooms once $i\ge 4W+(j+1)D+8$. The preceding estimates are also valid for subcollections. No disjointness across **different** radial comparisons is needed.

Let $V$ be all the tangents except these $J$ holes. Let $\mathcal H$ hold $V$, all links outside the free variables in the $L_0$ boxes, and independent observation coins. Include their boundary links. In particular it holds $X$, $h=F_{i'}$, contact, all its flags and the entire original stopped experiment, with its original functions of the prefix. Denote $f=F_i$. At fixed $\mathcal H$ the remaining systems factor because every face touching an inner link is contained in one such box, the boxes share no face and neither exponent insertion reads them. After integrating out the off-plane variables, the conditional law of the holes is
$$
 \prod_{a'=1}^J p_{a'}(dq_{a'}\mid\mathcal H),
 \qquad
 p_{a'}(q)=
 \frac{\int e^{-\beta\mathcal E_{a'}(q,u)}du}
      {\int e^{-\beta\mathcal E_{a'}(z,u)}du\,dz}.                          \tag{8}
$$
Here $a'$ numbers patches and $u$ denotes just the remaining free links of one box. The common exterior can correlate every factor. No claim of independence under $V$ alone is used. All local tests for good pins read $V$. The enlarged boxes for the free estimate are used only to bound frequencies. They do not replace (8). At least $J/2$ are good except with probability $\le 2^J e^{-\sqrt\beta J/2}$ even given $Y(i')$. Indeed condition on the exteriors of the enlarged disjoint $L_1$ boxes **without** fixing their internal pins, apply the preceding free bound and sum over subsets. This also bounds the orthogonally weighted cost with $h^2$ by that probability times $I_{i'}$.

For good patches choose probabilities $\gamma_{a'}$ depending on $V$ only, and take zero on the others. Use
$$
 r=64\log R,\qquad 0\le\gamma_{a'}\le p/(4r),\qquad
 \sum_{a'}\gamma_{a'}^2\le p/(8r).                                         \tag{9}
$$
Using independent coins given $V$, mark each patch for omission at this probability. The **actual** partial record $\mathcal R$ has $V$, the marks and the original unmarked patches. Put $m=E[X\mid\mathcal R]=E[h\mid\mathcal R]$, $J_i=E m^2$, using expectation at this $t$ including these fresh coins. This $m$ is (5) on the retained coordinates. The mark probabilities are known from $V$ and cancel in the conditional law. In particular $J_i\le I_i$. Taking a common $\gamma=\sqrt{p/(8rJ)}$ on the good patches meets both restrictions eventually. Except for the bad-count event and a conditional probability at most $e^{-\gamma J/16}$, at least $\gamma J/4=R^{3/2-o(1)}$ complete patches are omitted. The latter follows by applying Markov to $2^{-\#\mathrm{omitted}}$, with conditional expectation at most $e^{-\gamma J/4}$. These counts describe the size of the experiment. No conditioning on their success enters its risk. Supply omission coins separately from the observation coins in $\mathcal H$.

**Comparison.** Given $\mathcal R$ simulate the missing patches independently from $r_{a'}$ of (7). Evaluate the original function $f$ on this completed wall, with no fitting of a new predictor or change of global center. The artificial completions are independent of $h$ given $\mathcal R$. Thus their squared prediction loss for $h$ is at least $I_{i'}-J_i$. At fixed $\mathcal H$, averaging the marks and integrating the completed wall instead gives the original product (8) times
$$
 R_{a'}=r_{a'}/p_{a'},\qquad
 u_{a'}=\gamma_{a'}(R_{a'}-1),\qquad
 T=\sum u_{a'},\qquad Z=\prod(1+u_{a'}).                                  \tag{10}
$$
Use $R_{a'}=1$ on ineligible patches. The following are exact consequences of (8):
$$
 E[R_{a'}\mid\mathcal H]=1,\qquad E[R_{a'}^2\mid\mathcal H]\le1/p,\qquad
 E[T\mid\mathcal H]=0,\quad E[Z\mid\mathcal H]=1.
$$
The first uses $\int p_{a'}(r_{a'}/p_{a'})=\int r_{a'}=1$. Independence alone would not give it. The last equality uses conditional independence as well.

**Signed tests.** For any integrable contact weight $W_c$ using the stopped data, the true flags and actual prefix functions, $X W_c$ is $\mathcal H$-measurable. Both $E[XW_c T]$ and $E[XW_c(Z-1)]$ are exactly zero. To interpret the product identity on full fields, use the density $Z$ on the actual law, retaining the original conditional distribution of the off-plane free links given $\mathcal H$ and the completed hole values. Only observables of $\mathcal H$ and the completed holes are needed. This includes the dual test $\sum_{\rm visited}1_{G_e}L_e(U_e)$ in (2), since
$$
 E\big[X\sum_{\rm visited}1_{G_e}L_e(U_e)\big]=D_j^2(t).
$$
For each visit condition at the two prefixes. Its $L_e$ is the difference of the two predictions of $X1_{G_e}$ and has preceding conditional mean zero. No patch is allowed to meet the test. The same cancellation for a retained-record weight holds at fixed marks for replacements on the missing coordinates only, by integrating those coordinates conditionally on $\mathcal H$ and the surviving coordinates.

The intermediate test $f$ **does** read the changed patches. For $B'=T$ or $Z-1$ one has
$$
 E[(2X f-f^2)B']=-E[(h-f)^2 B'].                                          \tag{11}
$$
Indeed let $\mathcal C$ consist of $Y(i')$ and all links on its contact side, including the contact strip, and independent coins. The ratios in (8) use only the hole values, local pins and box boundary links. Thus $f,T,Z,h$ are $\mathcal C$-measurable. The global score $X$ reads the far sides and $E[X\mid\mathcal C]=h$ by factorization at $Y(i')$. This proves $E[(X-h)fB']=0$ by conditioning on $\mathcal C$. Separately $X,h$ are $\mathcal H$-measurable but $f,T,Z$ need not be. Conditioning there gives $E[h^2 B']=0$. Subtracting this zero gives (11), without any assertion that $E[fB']=0$. Equivalently the linear contributions to the two terms at $Z(z)=\prod(1+z u_{a'})$, $z=0$, have combined derivative $-E[(h-f)^2T]$. For the pairing alone the linear term is $E[h(f-h)T]$ with absolute bound $\sqrt{I_{i'}d(i,i')/(8r)}$ by (9) and conditional independence. That estimate need not meet a constant total budget. Equation (11) keeps the prediction square with the signed pairing.

Here is an explicit charge for the correlated linear term and all higher orders. Since $|r u_{a'}|\le 1/4$, $e^x\le1+x+x^2$ there yields
$$
 E[e^{\pm rT}\mid\mathcal H]\le\exp(r^2\sum\gamma_{a'}^2/p)\le e^{r/8},
 \qquad 0\le Z\le e^T .
$$
For $r\ge 2$, $x\le e^x$ on $x\ge0$, so
$$
 E[|T|1_{|T|>1/2}]\le2 e^{-(r-1)/2+r/8}\le 4R^{-24},\qquad
 E[Z1_{Z>2}]\le 2^{1-r} e^{r/8}\le2R^{-35}.
$$
As $|h-f|\le2BnR^5$, it follows that
$$
 \begin{split}
 |E[(2Xf-f^2)T]|&\le \tfrac12 d(i,i')+16 B^2 n^2 R^{-14},\\
 I_{i'}-J_i&\le E[(h-f)^2Z]\le 2d(i,i')+8 B^2 n^2 R^{-25}.                 \tag{12}
 \end{split}
$$
The $d$ price is absorbed below as a fraction of the actual radial difference. It is not summed as an absolute order-one allowance at each step. No joint likelihood tail for unrelated prefixes or for different $t$ is needed.

## 6. Radial cost for the whole interpolation

Take $i_0=\lfloor R/14\rfloor+(j+1)D+8+4W$, $i_k=i_0+kW$ through the last $i_K\le\lfloor R/12\rfloor$. Then $K\sim R/(84 W)$. This choice also screens every split section of G (7) from $X$, including the independent Gaussian randomness. By conditional contraction the squared norm of each such section prediction is at most $I_{i_0}$. The returned low component restricted to the good event of V (3) has at most this energy, since the return and the spectral projection are contractions before imposing the indicator. Thus the scalar estimates here address that entire term, including aligned or unaligned axes. One may use (4) directly without paying G's split as well.

Write $d_k=I_{i_{k+1}}-I_{i_k}$ and use the equal omission rate of §5. Let $A_k$ be the record event that at least half of the patches qualified and at least $\gamma J/4$ omissions occurred. Set $J_k^+=E[1_{A_k}m^2]$ for this comparison. Domains outside flat facet interiors, including all seams and corners, were always retained. Within the grid all patches failing the pin test stay in the record. By conditional Jensen at the record, since $A_k$ is record measurable,
$$
 J_{i_k}-J_k^+\le E[1_{A_k^c}h^2]\le
 (2^J e^{-\sqrt\beta J/2}+e^{-\gamma J/16}) I_{i_{k+1}}
 \le R^{-40} I_{i_{k+1}}.
$$
The middle inequality conditions on the farther walls, with the second probability estimated using the independent marks after observing $V$. There is no deletion of a bad physical event from (2). Omitting further links on a nonqualifying patch would need a different inequality.

Let $\lambda=8\log R/K\le1/2$ eventually. From (12), $I_{i_{k+1}}-J_{i_k}\le2d_k+\delta_R$, $\delta_R=8B^2n^2R^{-25}$. Therefore
$$
 I_{i_k}\le (1-\lambda) I_{i_{k+1}}+
       \lambda[J_k^++R^{-40} I_{i_{k+1}}+\delta_R].                     \tag{13}
$$
In detail, subtract $d_k$ once and use $2\lambda\le1$. The linear estimate in (12) checks the separate first derivative. It is **not added** to the product estimate. The intervals $[i_k,i_{k+1}]$ telescope exactly. Even if two geometric constructions read some of the same remote links the estimates use no independence between radial stages. No sum over alternate starting points or over all possible patch grids is made.

With $w_k=\lambda(1-\lambda)^k$, (1), (4), $(1-\lambda)^K\le R^{-8}$ and $\sum w_k\le1$ give
$$
 \boxed{\displaystyle
 \int_0^1 D_j(t)^2\,dt\le
 4 Bn(R^{-3}+R^{-35})+32B^2 n^2 R^{-25}
       +4\sum_{k<K}w_k\int_0^1 J_k^+(t)\,dt .}                          \tag{14}
$$
All $t$ are included at the original measure for that $t$. This holds per contact choice $0\le j\le5$, both paths, both signs, and the stopped rules specified at (2). The same proof with any rates (9) uses the full $J_{i_k}$ in place of $J_k^+$ and needs no count error. The constants preceding $n$ do not change with the labels. The $n^2 R^{-25}$ term is absorbable at the fixed-tuple onset.

For example a test for a nonnegligible response follows directly from (12). At $t$ with $D_j(t)^2\ge R^{-p_0}$ and $0\le p_0\le 10$ fixed, $I_{i_0}\ge R^{-p_0}/4$. Using $1-x\le-\log x$ and the pointwise cap in (1),
$$
 \sum_{k<K} \frac{I_{i_k}-J_{i_k}}{I_{i_{k+1}}}
 \ \le\ \log(4B^2 n^2 R^{10+p_0})+4K R^{p_0}\delta_R .                    \tag{15}
$$
The left side is the sum of actual losses to simultaneous omissions divided by the next energies. At most $O(\log R/\alpha)$ passages can lose a fraction $\alpha$ this way. This is a necessary property of a surviving signed scalar, not an estimate of its overall size.

## 7. Testing the retained scalar on the interacting measure

Here is a limit on a universal use of (15), and a second test that avoids the small omission rate. Use tangential elementary squares in the middle of one facet with centers on a grid of spacing five, say, and let $M_0\asymp R^3$ be their number. Write $P_p=\operatorname{Re} U_p$. Work at the actual $t$ and allow either path. For the centered sum $G=\sum_p(P_p-E_tP_p)$,
$$
 \operatorname{Var}_t G\ge c M_0/(1+12\beta)^2                              \tag{16}
$$
with a numerical $c>0$. In fact hold all but one pivot of each square. The pivots share no face and have product conditional rows proportional to $e^{b\cdot q}$, $|b|\le12\beta$. In each pivot $P_p$ is a linear functional with unit coefficient.

For clarity a uniform row proof uses $a_0=(1+|b|)^{-1/2}$. Relative to the direction of $b$ (arbitrary at zero) the polar density is proportional to $\sin^2\theta\, e^{-|b|(1-\cos\theta)}$. Its integral is at most $100 a_0^3$, by $\sin\theta\le\theta$, $1-\cos\theta\ge2\theta^2/\pi^2$ and integrating the Gaussian for $|b|\ge1$, or by $\pi$ otherwise. Each of $[a_0/4,a_0/2]$, $[a_0,5a_0/4]$ has probability at least $c_0= e^{-1}/(1600\pi^2)$ by $\sin\theta\ge2\theta/\pi$ and $|b|(1-\cos\theta)\le25/32$. The two cosine intervals are separated by at least $3a_0^2/(4\pi)$ by integrating the sine. The axial variance is at least $c_0^2(3/(4\pi))^2 a_0^4$ using independent copies. A transverse component has variance at least $4c_0 a_0^2/(3\pi^2)$ by the uniform polar directions, and mixed terms are zero by symmetry. Take $c$ the smaller coefficient. This proves (16) even for aligned surrounding staples and gives the same bound with $\sum a_p^2$ for real trace coefficients $a_p$.

The following stress test uses the actual Wilson field, including correlations between surfaces. Group the centered summands read by each potential hole into $G_b$, with the other terms known at $V$. No square meets two holes. Each group has absolute size at most $C\ell^3$. On the actual record use the sum of the known terms and, for each retained group, $G_b/(1-\gamma_b)$. Given the *whole* field this estimator is unbiased with mean-square error $\sum \gamma_bG_b^2/(1-\gamma_b)$. Thus for **any** rates in (9), even chosen from $V$,
$$
 \frac{E\operatorname{Var}(G\mid\mathcal R)}{\operatorname{Var}G}
 \le \frac{C'\ell^6(1+12\beta)^2\sqrt{Jp/(8r)}}{M_0}
 \le R^{-3/2+o(1)} .                                                      \tag{17}
$$
This uses Cauchy on the rates. A fixed scalar accessible from most of a wall can evade a universal lower bound of order $\log R/K$ based solely on these omissions. Even summing the upper estimate (17) over $K$ walls tends to zero. This does **not** construct a transported copy of $G$ across the walls, let alone identify it with the signed score.

A direct scalar estimate tests the other possibility. Take any deterministic coefficients at the given parameters and let $g_i=\sum a_p(P_p-E_tP_p)$ on a spaced family at $Y(i)$. Since the farther prediction $h$ is fixed when the pivots are varied, the proof of (16) gives
$$
 \frac{\sqrt c}{1+12\beta}\left(\sum a_p^2\right)^{1/2}
 \le \|g_i-h\|_2\le \sqrt{d(i,i')}+\|F_i-g_i\|_2.                          \tag{18}
$$
This pays for coherent signed combinations without a cardinality factor on the right. It also explains why a large spatial susceptibility would matter. For example write $\chi=\|g_i\|^2/\sum a_p^2$ for a nonzero such combination. With
$\rho=\sqrt c/((1+12\beta)\sqrt\chi)\le1$, an approximation error $\|F_i-g_i\|\le\rho\sqrt{I_i}/4$ forces $d(i,i')\ge\rho^2 I_i/4$. Thus moderate $\chi$ and a sufficiently accurate approximation on many walls would exclude this type of survival. No low-degree assumption about the actual ratio of partitions follows from the row proof.

There is also a version with **all** elementary tangential squares, without spacing. Color the tangent edges so that no two of one color share a plaquette. At most 19 colors suffice by degree. For each color hold the other links. In a pivot $e$ the coefficient is $\sum_{p\ni e}a_p u_{p,e}$ with $u_{p,e}$ the corresponding unit detour in its row frame. For a fixed $e$ the at most six detours have private links. Choose one in the detour of a largest $|a_p|$ and condition on everything else. Its orthogonal quaternion transport and the same row variance bound give
$$
 E\left|\sum_{p\ni e}a_pu_{p,e}\right|^2\ge
 \frac{c}{6(1+12\beta)^2}\sum_{p\ni e} a_p^2.
$$
Indeed even one fixed unit component of that private link after transport gives this lower bound. The private-link conditioning is a separate estimate of the **unconditional** second moment, after integrating the pivot inequality. No two residuals sharing support were declared orthogonal. Sum the 19 bounds for $\|g_i-h\|^2$ and count four pivot edges per face. This proves (18) for the full family with its left coefficient replaced by $2c/(\sqrt{114}(1+12\beta)^2)$. All pivotal and private links lie off the source, the exterior interpolation and the observation prefix.

## 8. Combining the two scalar tests without spending the same loss twice

All forms in this section are on the centered $L^2$ of the actual $Y(i_k)$ marginal at $t$. Let $Q$ and $O$ be the positive contractions specified by
$$
 \langle u,Qu\rangle=\frac1{19}\sum_{c'=1}^{19}
        E\operatorname{Var}(u\mid\text{all raw links except color }c'),
 \qquad
 \langle u,Ou\rangle=E\operatorname{Var}(u\mid\mathcal R).
$$
Use the coloring of all tangent edges above with empty classes permitted. These are compressions to tangent functions of complements of orthogonal projections, extending to the independent marks for $O$. The first conditioning retains all off-wall links. Replacing it by the other tangents alone would increase the form. The two tests have no assumed commutation. In particular one cannot count 19 losses and the omissions as independent radial gains.

For the **actual** $f=F_{i_k}$ one has $\langle f,Qf\rangle\le d_k$ since $h$ reads none of the varied links, and $\langle f,Of\rangle=I_{i_k}-J_{i_k}\le d_k+\delta_R$ by (12). Take
$$
 A=(Q+O)/2,\quad \alpha=16\log R/K,\quad P_k=1_{[0,\alpha)}(A).
$$
Then
$$
 \alpha(I_{i_k}-\|P_k f\|^2)\le\langle f,Af\rangle\le d_k+\delta_R/2.
$$
The spectral projection depends on the physical marginal, including both sides of the wall. Its norm on the score is measurable in $t$. For example work on fixed Haar coordinates by conjugating by the square root of each strictly positive marginal density. Conditional integrals defining $Q,O$ have measurable kernels with the known mark probabilities. This gives measurable matrix elements and, by separability and the uniform operator bounds, strong measurability on fixed vectors. Bounded continuous approximation of the interval indicator followed by pointwise spectral convergence suffices. One can extend the forms by zero on constants before conjugating.

With $\theta=\alpha/(1+\alpha)$, rearrangement gives
$I_{i_k}\le(1-\theta)I_{i_{k+1}}+\theta\|P_k f\|^2+\delta_R/(2(1+\alpha))$.
Since $\log(1+\alpha)\ge\alpha/2$ eventually, one obtains the separate bound
$$
 \int_0^1 D_j^2\,dt
 \le 4 Bn R^{-3}+2 K\delta_R+
 4\sum_{k<K}\theta(1-\theta)^k
      \int_0^1\|P_k F_{i_k}\|^2\,dt .                                    \tag{19}
$$
This estimate uses the full record risk and requires no good-count conditioning. Use (19) or (14) separately. In particular $O(n)$ for the last weighted sum in **either** suffices. A slow vector $u=P_k u$ is recoverable from the partial record with squared error at most $2\alpha\|u\|^2$ and from the complement of each whole color with squared error at most $38\alpha\|u\|^2$. These are tests on the same scalar.

Here is a dimension restriction on the part still left by (19). For $g$ an arbitrary centered linear combination of the $m$ distinct tangent plaquette half-traces, with coefficient vector $v$, the proof of (18) actually gives
$$
 \langle g,Ag\rangle\ge b_\beta\|v\|^2,\qquad
 b_\beta=\frac{2c^2}{114(1+12\beta)^4}.                                    \tag{20}
$$
Indeed it bounded the average conditional variance defining $Q$ from below. The physical covariance matrix $\Sigma$ of these traces is positive definite by this inequality and has trace at most $m$. A subspace of trace combinations **contained** in $\operatorname{ran}P_k$ therefore has dimension at most $m\alpha/b_\beta$. To see this choose Euclidean orthonormal coefficient vectors there. Each has $v^\top\Sigma v\ge b_\beta/\alpha$, and their sum is bounded by the trace. This is at most $nR^{2+o(1)}$ directions as $m=O(nR^3)$. More generally the trace-combination subspace with covariance eigenvalues at most $b_\beta/(4\alpha)$ has distance at least $\sqrt\alpha\|g\|$ from $\operatorname{ran}P_k$ for each vector $g$ in it. Apply the triangle inequality to $A^{1/2}g$ and use $\|A^{1/2}P_kg\|\le\sqrt\alpha\|g\|$. This is **not** a bound on the rank of the projection of all trace combinations onto that range, nor does it assert that the low vector is a trace combination.

One cannot use [energy_variance_cluster_cube](Aperanton/PlaquetteEnergySumsClusterInTheVarianceFormOnEveryLargeTorus4D.lean#L290) here without additional work. It assumes a cold defect at most $1/80$, a size relation and a reflected-window test on the ordinary periodic law. Similarly [half](Aperanton/ClusteringOfTheActionVarianceOnTheWilsonHalfBox4D.lean#L324) needs a quantified exponential defect bound and estimates a half-box action. Neither statement supplies an upper bound for $\Sigma$ of this mixed signed tangent prediction across the interpolation.

## 9. Exact expansion of the signed prediction and the price of simultaneous support

The following calculation keeps all support sizes, including the empty one. Work at a given comparison in (12). Having read $V$, retain the dirty patches too. Write $V'$ for these data, and $M'$ for the number of good patches under test. A $V$-chosen subcollection can instead be used, adding the rest to $V'$. Condition on $\mathcal H'$ obtained by adding the extra retained patches to $\mathcal H$. Given it, the $M'$ patch variables $q$ still have product law $\pi=\bigotimes_b p_b$. The subscript $b$ here numbers the chosen patches. Put $r^\circ=\bigotimes_b r_b$ with (7). These conditional probabilities may change together with the exterior.

The actual input is
$$
 f(V',q)=
 \frac{\int \dot B_t e^{B_t}dP_{\rm ref}(\cdot\mid V',q)}
      {\int e^{B_t}dP_{\rm ref}(\cdot\mid V',q)}-E_t\dot B_t.
$$
Do not expand just its numerator. For $P_b$ integration in $q_b$ under $p_b$ at fixed $\mathcal H'$, set
$$
 f_S=\prod_{b\in S}(1-P_b)\prod_{b\notin S}P_b f,\qquad
 \kappa_b=\int (r_b/p_b-1)^2\,dp_b .
$$
Here $S$ ranges over all subsets of the chosen patches. At fixed $\mathcal H'$ the projections commute by (8). Their products as displayed are orthogonal, sum to the identity and give
$$
 d_k=E[(h-f_\varnothing)^2]+\sum_{S\ne\varnothing} E\|f_S\|_\pi^2,\qquad
 \bar f(V'):=\int f(V',q)\,dr^\circ(q)=f_\varnothing+\sum_{S\ne\varnothing}a_S,
 \quad a_S=\int f_S\prod_{b\in S}(r_b/p_b-1)\,d\pi .                     \tag{21}
$$
Sums with random index sets are inside the outer expectation, or use zero for absent indices. Each product term follows by integrating one missing centered factor at a time. All the off-plane and far dependence of the coefficients is retained. In particular $f_\varnothing=E[f\mid\mathcal H']$ is generally different from $\bar f(V')$. The latter is not generally constant or equal to $E[X\mid V']$.

For any family $\mathcal F$ of nonempty supports, pointwise conditional Cauchy gives
$$
 \left|\sum_{S\in\mathcal F}a_S\right|^2
 \le \left(\sum_{S\in\mathcal F}\prod_{b\in S}\kappa_b\right)
            \sum_{S\in\mathcal F}\|f_S\|_\pi^2,\qquad 0\le\kappa_b\le p^{-1}-1 .
                                                                         \tag{22}
$$
Repeated use of a patch in a term counts once, with arbitrary angular dependence there. Overlapping supports are resolved by the orthogonal products before squaring, not by treating the original summands as independent. Even a term supported on one patch can have an arbitrary coefficient on $V'$. A coefficient reading another *chosen* patch must include it in the support. For a polynomial in patch subsets (a sum of arbitrary functions of at most $d$ patches with coefficients on $V'$) higher products vanish. The full multiplier, including the empty component, is bounded by
$$
 C(M',d)=\sum_{s=0}^{\min(d,M')}{M'\choose s}(p^{-1}-1)^s.
$$
For a deterministic upper bound $M_*$ on $M'$ and $C=C(M_*,d)$, the **exact** score satisfies
$$
 \begin{split}
 I_{i_k}
 &\le \|E[X\mid V']\|^2+2C d_k+2E\left|\sum_{|S|>d}a_S\right|^2 .        \tag{23}
 \end{split}
$$
Indeed the difference of the first two energies $I_{i_k}-\|E[X\mid V']\|^2$ is at most $E(f-\bar f)^2$. At fixed $\mathcal H'$ that last conditional expectation is $\sum_{S\ne\varnothing}\|f_S\|_\pi^2+|\sum a_S|^2$ by (21). Split at $d$, apply (22) only below the split and absorb the first sum using $C\ge1$. This gives (23), even though the scalar $\bar f$ is not the optimal conditional predictor.

For (13) with the same $\lambda$ it suffices that $(1+2C)\lambda\le1$, and the replacement for its bracket is exactly
$$
 \|E[X\mid V']\|^2+2E\left|\sum_{|S|>d}a_S\right|^2 .                     \tag{24}
$$
Use $I_{i_{k+1}}=I_{i_k}+d_k$ once. Thus it is the **weighted sum of integrals** of (24) that must be $O(n)$ by this route. No factor $K$ is charged to each coefficient. At full support $C=p^{-M_*}$, so $M_*\le\ell$ works eventually, since $e^\beta=R^{c_1+o(1)}$. At fixed $d\ge1$ one can take $M_*\le R^{(1-\epsilon)/d}$ for fixed $0<\epsilon<1$. The exact formula governs varying $d$. At $d=0$ the reference sum over nonempty supports is entirely unpaid. Even for an order-one function of each chosen patch, its conditional mean can still encode the full exterior.

For comparison, if using **only** separated local functions with no unselected coefficients except constants, one can omit all the plane pins in the comparison boxes. Choose disjoint free boxes with the same clearances, enlarging the fixed $L_0,L_1$ before the diagonal choice if needed. The free minimizer estimate and a spanning-tree gauge in the central cube give (7) without a good-pin condition for the selected tangent interiors. The boxes now also integrate the other tangents inside them. Thus this variant requires the tested function to ignore those other tangents. For a centered sum $g$ of order at most $d$ on these patches, its reference integral is constant. The conditional calculation yields
$$
 \|g\|^2\le E(g-\bar g)^2\le C E\operatorname{Var}(g\mid\text{outside boxes})
      \le C\|g-h\|^2.
$$
Consequently $I_{i_k}\le 2C d_k+8C\|F_{i_k}-g\|^2$ by the triangle inequality. This illustrates the difference between scalar local probes and actual retained-link coefficients. The separation required is between the comparison boxes at each wall. It does not follow from separation of the source centers alone for arbitrary overlapping material inside one wall.

### A physical obstruction to a support count using just the conditional norms

The true $\kappa_b$ in (22) might seem free to be arbitrarily small after improving the reference. In fact even the sum of the singleton multipliers generally costs surface order up to a subpower in this comparison. This holds with high probability for **any** prechosen references reading $V$ alone, also after using just a gauge-invariant test of a hole. It concerns the conditionally independent-box method with $\mathcal H$ specified above. The reference need not be (7). A singular reference with infinite second moment does not make (22) cheaper.

Here are details, including how to choose the auxiliary fixed sizes. Keep $L_0$ and $\ell$ of §4. For a chosen elementary square strictly inside $A$, take its chord defect $Z_0$. On the box of half side $L_0$ with all plane pins and boundary edges one, the normalized conditional law (8) concentrates near $Z_0=0$ as $\beta\to\infty$. There is another boundary, differing by an arbitrarily small change of one top tangent, at which **all** minimizers have $Z_0$ bounded away from zero. The following finite-dimensional argument proves this for the stated geometry.

Linearize in just one imaginary direction. For real edge cochains write $d$ for the oriented square sum, $j$ for the signed edge circulation of the chosen square (so $j\cdot z$ reads that curl). In the subspace of variations vanishing on the pins and the boundary, solve
$$
                 \langle dz,dv\rangle=j\cdot v\quad\text{for all such }v .
$$
This is a finite positive semidefinite system. Its kernel consists of curl-free variations, annihilated by $j$. The functional is nonzero by a private edge of the square. Thus $j\cdot z=\|dz\|^2>0$. If $w$ minimizes the quadratic energy with one top tangential edge prescribed to be 1, all remaining pins and boundary edges zero, then $j\cdot w=-\langle dz,de\rangle$ where $e$ is that unit assignment. Indeed $w-e$ is a variation and $\langle dw,dz\rangle=0$.

If every such response were zero, the curl adjoint $d^*dz$ would vanish at all top tangents, and also on free tangents at positive heights by the system for $z$. Add a gradient to $z$ making all vertical links in the upper half zero, using zero vertex potential on top. Side vertical boundary links were zero, so the sides stay zero. There is no requirement to preserve bottom pins under this calculation of the curl. The uppermost tangents are zero. At each top tangent away from the sides the horizontal faces give zero and only the face just below can contribute. Its vanishing makes the corresponding tangent one level down zero. Repeat at positive heights. At each stage the side tangents are already zero and the upper vertical face also vanishes. This forces every tangent on the plane to vanish in the new gauge, contradicting $j\cdot z>0$. Thus some single top edge gives a nonzero response.

Quantitatively take $c_{\rm top}$ the largest absolute top response. Testing with a unit variation in a free edge of the square gives $1\le\sqrt6\,\|dz\|$. In the same vertical gauge let $A_s$ be the largest absolute tangential value at height $s$. Then $A_{L_0}=0$, $A_{L_0-1}\le c_{\rm top}$, and $A_{s-1}\le18A_s+A_{s+1}$ for $1\le s<L_0$. Indeed the four horizontal faces cost at most $16 A_s$ and the two vertical differences give the other terms. Hence $1/6\le j\cdot z\le4A_0\le 4\cdot19^{L_0-1}c_{\rm top}$. Choose a maximizing edge, giving $|j\cdot w|\ge(24\cdot19^{L_0-1})^{-1}$. The lower bound depends on the fixed box. It is not uniform as its width goes to infinity.

Prescribe $\exp(\tau I)$ on that edge for a fixed unit imaginary quaternion $I$. For small real $\tau$, using identity elsewhere gives an energy upper bound $O_{L_0}(\tau^2)$. Gauge a minimizing configuration using a spanning tree of the connected pinned and boundary graph extended to all vertices, with gauges one on that graph. This sets the added tree edges to one. Each other link is $1+O_{L_0}(|\tau|)$ by sorting its tree loop, since every face has chord $O_{L_0}(|\tau|)$ and the pinned tree words are this close to one. Divide imaginary parts by $\tau$ along any sequence tending to zero and take a subsequential limit. The deficit divided by $\tau^2$ tends to the squared curl in the three real components. Exponentiating any fixed competitor times $\tau$ exactly respects the prescribed values, so the limit minimizes the linearized problem. Curl is unique by strict convexity in the curl. The chosen circulation therefore has norm $|j\cdot w|>0$ in every limit. This proves the claim for all sufficiently small nonzero $\tau$ by contradiction, with $Z_0\ge|\tau||j\cdot w|/2$ at all those minimizers.

Fix such a $\tau$ with $12|\tau|\le1/(16\ell)$. Use the event $B_0=\{Z_0>|\tau||j\cdot w|/4\}$. By compactness there are neighborhoods of both sets of boundary and pinned data on which all minimizers stay strictly on the corresponding side of the threshold, with a uniform gap in energy to the wrong closed side. Use product caps around a minimizer as in §4. At sufficiently large $\beta$, (8) gives probability below $1/8$ on the first neighborhood and above $7/8$ on the second. A simultaneous gauge change of the pinned data allows the same test on the square because its chord is invariant.

It remains to price these neighborhoods, since arbitrary prescribed data are not the law. Insert a fixed half side $L_b>L_0+3$ between $L_0$ and $L_1$, increasing $L_1$ and the diagonal thresholds before use. Call the pins strongly good if the pins inside $L_b$ are sufficiently close to identity in a pinned spanning-tree frame extending the earlier tree. Take the tolerance to imply the §4 test. By (6) applied with starting radius covering $L_0+2$ and with sufficiently small requested energy, minimizers in $L_b$ with exactly flat pins can be placed, by free gauges, as close to identity as prescribed on all links of the $L_0$ boundary. To see this, connect vertices to a pinned root by paths in the $L_0+2$ box, using pinned paths for vertices on the pinned graph. The tree-loop estimate works for each boundary link. Use compactness as in §4 to pass to strongly good pins. Thus for any compatible exterior of $L_b$ some minimizer has $L_0$ boundary strictly in the first neighborhood with room to spare. Change just the specified top edge to the tilted value, choosing the initial accuracy small enough that the energy increase is at most $1/(8\ell)$ and the second neighborhood has room as well. This edge is free in the larger box and lies off the pinned plane.

Caps on the free variables of the larger box give both neighborhoods conditional probability at least $p=e^{-\beta/\ell}$ eventually, by using cap radii so small that the additional cost is at most $1/(8\ell)$ and then absorbing their fixed Haar volume. This is conditioning on $V$ and the larger box exterior, **before** observing the $L_0$ boundary. Each neighborhood tests only $V$ and this boundary. The free argument of §4 for $L_1$ applies to strong goodness as well, so the earlier count bound holds for it. The choices in order are $\ell,L_0,\tau$, the two neighborhoods, $L_b$ and its pin tolerance, $L_1$, then the threshold for $\beta$. The simultaneous conditions $W\le\beta^{1/8}$ and $p=R^{-o(1)}$ still hold.

For any given $V$ and any reference $r_b(V)$, if its probability of $B_0$ is at least $1/2$ use the first neighborhood, otherwise the second. The discrepancy is at least $3/8$. Testing the density ratio against $1_{B_0}$ in conditional Cauchy gives $\kappa_b\ge9/64$ there. Conditional on $V$ and the joint exteriors of the disjoint $L_b$ boxes the favorable choices are fixed and the events are independent with probabilities at least $p$ at each strongly good position. This is true also holding the farther walls. With probability at least
$$
                1-2^J e^{-\sqrt\beta J/2}-e^{-pJ/16}
$$
at least $pJ/4$ patches give that lower bound, by the same count estimate as before. In particular the exact first-order multiplier in (22) for all qualifying singleton supports is at least $9pJ/256=R^{3-o(1)}$ on that event. This exceeds the order $K/\log R$ budget. The bound holds for every specified reference rule, with the favorable event allowed to depend on the rule, not for a rule chosen in hindsight after seeing $\mathcal H$. It would not apply to a new kernel obtained by integrating the $L_0$ boundaries before testing their contrast.

This is an obstruction for the **norm multiplier**, not a lower bound for $\left|\sum a_S\right|$ or for $D_j^2$. In (22) the multiplier is sharp on the conditional product space by taking products of the centered ratios with the same signs. Those tests can depend on the hidden boundary, whereas the actual $f$ depends only on the tangent observations. Nothing here permits replacing $f$ by the extremizer.

## 10. Integrating the intermediate boundaries in the signed sum

There is a cancellation specific to testing the coefficients against the actual far score. Set $m'=E[X\mid V']$, $\xi=h-m'$, $L=I_{i_k}-\|m'\|^2$. Since $E[h\mid Y(i_k)]=f$ and $E[\xi\mid V']=0$,
$$
 L=E[\xi(f-\bar f)]=-E\left[\xi\sum_{S\ne\varnothing}a_S\right].
                                                                         \tag{25}
$$
This equality uses all supports and the physical centers. In particular the $V'$-dependent reference term drops in **this pairing**, while $\|m'\|^2$ still contributes to $I_{i_k}$. For any $M_*,d$ above, the contribution of the supports through $d$ is at most
$\sqrt{(C-1)d_k(I_{i_{k+1}}-\|m'\|^2)}$ by (21)–(22). For the rest the signed expectation in (25) can be used instead of an absolute sum.

Enlarge the disjoint $L_0$ boxes to $L_b$ as in §9, keeping $V'$ fixed and integrating the newly interior links. The new held field $\mathcal H''$ includes $Y(i_{k+1})$, $V'$ and the new exterior. With $p_b''=E[p_b\mid\mathcal H'']$ (densities), one has **for each support**
$$
 E[a_S\mid\mathcal H'']
   =\int f\,\prod_{b\in S}(r_b-p_b'')\prod_{b\notin S}p_b''\,dq.          \tag{26}
$$
Expand (21) as this product using the original $p_b$, since all components except $f_S$ integrate to zero. Then condition on $\mathcal H''$. The physical kernels in different enlarged boxes are conditionally independent by disjoint free interiors, and $f(V',q)$ as a function of the dummy $q$ reads none of the integrated links. The selection of the tested subset and reference must use $V'$ only, which is fixed. Thus replacing all $a_S$ in (25) by (26) is exact because $\xi$ is $\mathcal H''$-measurable. For each $S$ the conditional fluctuation of $a_S$ around (26) has **zero** pairing with $\xi$. A lower bound on the cost of the unintegrated boxes cannot rule out good cancellation here.

For overlapping enlargement regions one must use their joint marginal. In particular hold only $V'$ and $y=Y(i_{k+1})$, let $p_y(q)$ be the normalized joint conditional density of the chosen tangents at these data and use $\mathbb E_y$ for expectation over $y$ conditional on $V'$. For any reference probability density $r(q\mid V')$,
$$
 L=E\left[\xi\int(f-h)(p_y-r)dq\right],
 \qquad
 L^2\le d_k E\left[\xi^2\left(\int r^2/p_y\,dq-1\right)\right].             \tag{27}
$$
There is no product approximation to $p_y$. Its numerator integrates $e^{B_t}dP_{\rm ref}$ with the retained coordinates, $y$ and $q$ fixed, and its denominator integrates the same numerator over $q$. The first identity follows by subtracting a $V'$-function in the pairing and using $\int(p_y-r)=0$. The second uses conditional Cauchy and $E\int|f-h|^2p_y=d_k$. The optimal joint reference in this inequality is explicit. Put $a(q)=\mathbb E_y[\xi^2/p_y(q)]$. Where $\mathbb E_y\xi^2>0$, take $r=a^{-1}/\int a^{-1}$ by Cauchy. The optimal multiplier conditional on $V'$ is
$$
                   (\int a^{-1}\,dq)^{-1}-\mathbb E_y\xi^2 .               \tag{28}
$$
On the zero set take any bounded reference and cost zero. All original finite-volume densities have positive lower and finite upper bounds at fixed parameters. Measurable choices thus require no limit of a singular conditional density. If a subset is chosen from $V$, split by its finitely many possibilities, with selection probabilities canceling at the retained coordinates.

For example, if the mean of (28) were at most $C_R(I_{i_{k+1}}-\|m'\|^2)=C_R(L+d_k)$, then (27) gives $L\le(C_R+1)d_k$ by the quadratic inequality, also when $d_k=0$. One can take the **whole tangent wall** as the chosen set in (27) with no pins $V'$, so that $m'=0$ by global centering. In that case $C_R+2\le K/(8\log R)$ at all steps suffices by (13), using zero bracket. This choice does not have the product structure needed for (26). At the other extreme, a small chosen subset leaves the retained energy in (24). The crude physical bound across a whole wall allows ratios exponential in $\beta$ times its area, because changing a wall of $m$ links changes the Wilson log weight by at most $24\beta m$. Normalizing this crude comparison with Haar still gives no such rate. I have no adequate bound on (28) at that whole-wall scale.

## 11. What is still needed

Equation (14) would suffice for the requested clean $O(n)$ energy if the weighted sum of retained-record squared predictions were bounded by $C n$ with $C$ before the fixed tuple and separation. There is another sufficient estimate that uses no retention hypothesis. For each $t$ with $D_j^2\ge R^{-2}$ it would suffice to prove
$$
 \sum_{k<K}\log(1+d_k/I_{i_k})\ge 14\log R .
$$
This contradicts the pointwise bound from (1) and (4) for every fixed tuple eventually. Equation (18) provides actual local lower terms but no approximation of the collective scalar at the displayed accuracy or uniform upper bound for $\chi$. In particular the polynomial correction of the other trial, which enforces a Haar average by placing compensating weight on rare configurations, does not control (5). The measurement in (17) demonstrates a specific limitation of trying to finish with thinning alone. No universal lower test on all scalar functions is implied.

I have not proved the required bound for the retained signed scalar or the all-support cost for the actual two heads. There is no conclusion here about the required contact angle at arbitrary exteriors, the separate site response, the common exceptional event in the full annulus, or [JointExcessVarianceHyp](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L766) with its other channels and quantifiers. No mass-gap implication or root registration is claimed.
