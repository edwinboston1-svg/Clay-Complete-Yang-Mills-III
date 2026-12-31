# Two Wilson fields with a common contact plane

## A power saving for the signed contact force

27 December 2026. Continuation of *Derive Roughness Bound*, for review with Integrated Ring. This is a paper argument. It uses the cube extension in Lean root 2907 and the paper estimates specified in §1. The force estimate is (M1). Section 6 gives the near-one spectral estimates (M15) and (M18) separately for the original path and the balanced label. There is no Lean claim for these results.

**Claim under the stated inputs.** In the uncut experiment of *The signed Wilson band at the physical contact* (SB, SHA-256 prefix 9a6fb1e012a2adb3), there are constants $\eta>0$ and $C_\delta$ such that, eventually,

$$
 {\cal S}_2(y)=\frac12\int_0^1\frac{dt}{1-t^2}
    {\bf E}_{T\sim{\rm Ber}(t)^C}\int \sum_{e\notin T}|G_e(y,z)|^2\,d\rho_{y,T}(z)
 \le C_\delta J\beta^{1-\eta}.                                      \tag{M1}
$$

This improves the $O(\beta J)$ paper bound by a power of the coupling. It still has the surface factor $J$. On the physical schedule it does **not** give the requested $O_\delta(\beta^2\ell^2)$ or SB (9). The exponent here is existential and can be very small. No numerical onset is claimed.

Two points matter. First, one must obtain small curvature under a *normalized midpoint lift*. A small probability under an ordinary filling can be lost on division by the contact affinity. A local square of the contact integral gives a pair of fields with a shared plane. Its energy can be reduced while preserving that plane as a common variable. Second, the normal plaquette forces are treated by the equation for a **difference of conditional means**. A separate estimate on the absolute force of each completion would retain the leading thermal term.

## 1. Experiment and inputs

Use unit quaternions, probability Haar and $D_p=|1-U_{\partial p}|^2=2-\mathrm{ReTr}\,U_{\partial p}$ once per increasing plane and base. The ordinary periodic law is $\mathsf W\propto e^{-\beta\sum D_p}$ on positive links, $4\mid N$, $N>8R+8$. Put $\ell=1+\log\beta$, $R=\lfloor\delta/(16a_j)\rfloor$ on the physical schedule, so $\beta=(11/(6\pi^2))\log R+O_\delta(\log\log R)$. The contact consists of all positive links based at sup radius $a=\lfloor3R/5\rfloor$. In particular $J=4[(2a+1)^4-(2a-1)^4]=256a^3+64a$. Hold the exterior beyond $b=\lfloor4R/5\rfloor$. Use the two endpoints

$$
 P=\nu_y,\qquad Q=e^S\nu_{y_*}/\nu_{y_*}(e^S).
$$

Here $\nu$ is the ordinary normalized filling. For each of F112 and F123 and each sign separately, $S$ is the original signed source and $y_*$ its own uncut maximizing exterior. The only source property needed is that it reads bases through $H+1$, $H=\lfloor R/2\rfloor$, as in [the endpoint definitions](ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md) and SB §1. The bounds are uniform in both held exteriors. They survive restricting the outer averaging set, including the permitted deletion.

Each $e\notin T$ is exact. At each $e\in T$, observe $n\asymp\beta^2\ell^2$ independent signs per quaternion coordinate with plus probability $1/2+x_i/4$, conditionally independent given that **one** latent link. Keep all other evidence. For the normalized record densities $p,q$ put $A=\int\sqrt{pq}$, $\rho=\sqrt{pq}/A$ relative to Haar and counting measure, $R^P=\rho(dz)P(dU\mid z)$ and likewise $R^Q$. At an exact link $e$ the left derivative is

$$
 G_e=\nabla_e\log(p/q)=E_P[F_e\mid z]-E_Q[F_e\mid z],\qquad
 F_e=2\beta\sum_{i=1}^6\operatorname{Im}(a_i x^{-1})
$$

where each incident real face term is $\operatorname{Re}(x a_i^{-1})$. This follows by differentiation inside compact integrals. $|G_e|\le24\beta$. This is the fully projected difference, including both endpoint denominators. In particular it equals the integral of the conditional covariance along the normalized interpolation with log tilt $D_y-S$, where $D_y$ is the change of the crossing action. We do not square individual interpolation or martingale terms.

The inputs used below are the following.

* [Root 2907, exists_filling](Aperanton/AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.lean#L1789) extends a prescribed cube rim, in dimensions two through four. For side $l$ the new chords are at most $C(U)u/l^2$ if the rim chords are at most $u/l^2$, $u\le U$. In dimension two the input is perimeter chord at most $u$. Root 2911 treats one field. The common-plane variant is proved below.
* [Integrated Ring §8, (13)](ContactEntropiesFromWilsonStripsInAnAnnulus4D.md) gives log cross ratio at most $B=C_\delta J\ell^2$ on ordinary rings of macroscopic width at least $R/16$ in the stated range. Its size requirement $2\lfloor R/2000\rfloor\ge\beta^{20}$ holds eventually. SB Appendix A's stronger $O(J)$ is unnecessary here.
* [Narrow rectangles §7.1, (16)](WilsonElectricMagneticSiteAndNarrowRectangles4D.md) gives the simultaneous periodic estimate used in §4. All of these inputs refer to the actual Wilson normalization. The power saving does not require a spectral gap, the clean-chart induction, or a claim about propagation through an arbitrary blocking ladder.

## 2. Refilling a pair with prescribed agreement

Take two fields on a four-box agreeing on its tangential links at height zero. Count their energies with multiplicity, including two copies of every common face. Write $E_t$ for their energy in the box of half side $t$ centered on the plane, counting faces contained in the box. For dyadic $T\ge1$ and $D=E_{8T}-E_T$, there is a change of the interior links of the large box, retaining agreement but free to change the common links, with

$$
 E'_{8T}\le D+C\min(D,D^{3/4}).                                       \tag{M2}
$$

Here is the construction, including how the fixed plane affects sampling. Choose $M=T$ if $D\le1$. Otherwise take the largest dyadic $M\le T D^{-1/4}$, with fallback $M=1$. Choose a common translation $z$ only in the three tangential directions, uniform independently over $T$ consecutive integers of absolute value at most $T/2$. Set $z_4=0$ in coordinates where the fourth axis is normal. Independently choose $h$ uniformly among multiples of $2M$ in $[0,T]$. Use cubes centered at $z$ with half sides

$$
 r_l=6T+h-2l,\qquad l=1,2,4,\ldots,M .
$$

These walls are aligned on the nested meshes $z+l\mathbb Z^4$. Keep the exterior and rim of the largest cube. Between $r_l$ and $r_{2l}$ use cells of side $l$, keeping the original field on their mesh edges. On an interface use the finer subdivision. In each layer fill mesh squares, three-faces and four-cells, filling shared faces once. More explicitly, fill the interface squares and three-faces first from original mesh edges. Faces incident to an interface respect those prescribed subdivisions on their boundaries. Coarse mesh edges there are unions of preserved finer edges. Fill the pieces in the plane once for both fields. Each four-cell lies in one closed half-space. For an ordinary mesh square $Q$ write $w_Q$ for its original perimeter chord in the relevant copy.

By the cube extension, a mesh square gets chords $\le C w_Q/l^2$. A three-face then a four-cell get chords $\le C l^{-2}\max w_Q$ over the squares of their boundary construction, including subdivisions. The side changes at most by two across an interface. Prescribed interface faces use original edge data, so constants pass through boundedly many dimensions, never through the entire list of scales. A four-cell has $O(l^4)$ faces at unit scale. Its energy costs at most a constant times the sum of these $w_Q^2$, and each square is used boundedly often.

If $D\le1$, the remaining core has half side $4T$ since $h=0$. First fill the common three-cube on the plane from its rim. Fill each of the four resulting half-boxes with these data. Their side lengths are $8T,8T,8T,4T$. To use the cube lemma, stretch the short coordinate by two, pulling back the boundary by integer floor division, with collapsed links equal to the identity. The new boundary plaquettes are old ones or flat. After filling, keep the even slices and compose the two short-axis links. A resulting face costs at most the sum of two chords, and the rim is exactly restored. The ratio to the last mesh side is bounded, so the core costs $C\sum w_Q^2$ as well. Include the unit rim when $T=1$.

If $D>1$, cap between $r_M$ and $r_M-M$ with side-$M$ cells. Put the field equal to one inside, including that inner rim. Use the prescribed outer rim, set unused mesh edges to one and fill as before, always using common plane faces. Each cell costs a constant by the perimeter bound two and the rim bound $C/M^2$. This costs $C(T/M)^3\le C D^{3/4}$, also with the fallback. In both cases the unchanged exterior costs at most $D$.

**The averaging step.** A direct count on a plane-parallel square would lose a factor $l$. Instead slide its perimeter in the normal direction by a uniformly chosen integer from $0$ to $l$, towards zero if off the plane and into the positive half if on it. Bound its chord by the sum of the chords on the translated square and the four side strips. This is the lattice telescoping inequality, obtained by moving one edge at a time and using invariance of chord under left and right multiplication. A square containing the normal direction needs no slide. The squared chord is at most $5l^2$ times the sum of the elementary deficits in this comparison. Every face used lies in the shell of energy $D$. Indeed the original squares have radii between $6T+h-4l$ and $6T+h-2l$ relative to $z$, the shift is at most $l$, and the tangential shift is at most $T/2$. When $l=T$ the only such rim in the small case has radius $4T$.

For a fixed elementary face, consider one scale $l$ and one orientation of the original square.

1. For a normal square the two transverse tangential residues must match the mesh. For a side strip the two tangential coordinates perpendicular to its edge must match. In each case the cost in probability is $l^{-2}$. For fixed translation the number of candidates through a face is bounded, since each side strip has height at most $l$.
2. For a translated parallel square one tangential residue must match and the chosen normal shift must hit the face. There are at most a constant number of original heights within $l$, giving again an $O(l^{-2})$ factor.
3. In addition, some absolute coordinate of the elementary face relative to $z$ must have distance from $6T+h$ between $l$ and $5l$, allowing a unit for base conventions. For a tangential coordinate the conditional probability of this window, even with any required residue fixed, is $O(l/T)$ by counting the $T/l$ choices. Sum over dyadic $l\le M$. For the normal coordinate its distance is independent of the tangential translation. For any fixed $h$ only boundedly many dyadic scales fit, and at most a constant number of $2M$-spaced choices of $h$ can fit any scale. Thus the total normal contribution after summing scales and averaging $h$ is $O(M/T)$ as well.

The $l^2$ in Cauchy's inequality cancels the two residue factors. Consequently $E\sum w_Q^2\le C(M/T)D$ for the ordinary squares. If $D>1$ and $M=1$ with no ordinary layers, only the cap is needed. This proves (M2) by choosing a translation and wall with at most the average cost. Slides only estimate existing perimeters and do not prescribe links.

**Polynomial radius.** Suppose some face in either copy within half side $W$ has chord at least $s\in(0,1)$. There is a box centered on the plane, of half side $d\le C((W+2)/s)^C$, in which one can save at least $s^2/2$ with the agreement preserved. Use $T_0$ the first dyadic integer above $W+1$, $T_i=8^i T_0$, and $a_i=E_{T_i}-s^2/2$. Failure to save implies
$$
 s^2/2\le a_0,\quad a_i\le C\min(\Delta_i,\Delta_i^{3/4}),\quad
 \Delta_i=a_{i+1}-a_i,\quad a_i\le C T_0^4\,4096^i .
$$
The first growth factor is $1+1/C$. Above a fixed absolute threshold the second bound forces a growth factor at least $8192$. The first stage lasts $O(1+\log(1/s))$ steps and the second at most $O(1+\log T_0+\log(1/s))$ by the upper bound. Use a common final box for all configurations. All changes are interior to it. The radius may be increased by a fixed factor so that every varied edge and its incident faces are strictly inside the final box. This proof needs no measurable choice of a repair.

## 3. Passing the saving through the observed midpoint

Use a box as in §2 in the middle of a flat facet, remote from its edges and from the two ends. We prove a bound for each of $R^P,R^Q$, for any mask, on the event $B_s$ that some face in the specified smaller box has chord at least $s$. First discard the records of normal contact links in this patch. Each such link has a head incident to no other contact link, and the score event used here is gauge invariant (it concerns plaquette chords only). Independent gauge changes at these heads leave the endpoint actions and the other observations unchanged. Thus the discarded latent links are independent Haar with the same record law in both endpoints, also jointly with the event and the retained records. This argument is used only for the event probability.

Condition on all the remaining records except the $m=O(d^3)$ tangential links of the plane patch. Include every tangential link that could be changed by §2, enlarging the patch by one if necessary. Write $p(x),q(x)$ for the conditional densities if all these links are exact and $p_b(x)$ for the first density with the bad event imposed. The conditional midpoint uses the normalized geometric mean for this local experiment because the two remote factors cancel. With product Haar $dx$, define
$$
 I=\int p q\,dx,\quad I_b=\int p_b q\,dx,\quad A_0=\int\sqrt{pq}\,dx .
$$
The ratio $I_b/I$ is the chance in two copies with the patch links identified. Holding the exterior of the change box in each copy leaves precisely the energy of §2 for the varying links, up to constants. In particular common plaquettes are counted twice. All remaining record likelihoods are constant under the change. The global least paired energy at this fixing is at least $s^2/2$ below every bad energy. A Haar neighborhood of a minimizer, with chord radius $c s^2/(1+d)^4$ on every free link, costs log volume at most $C(1+d)^4\log(C(1+d)/s)$ since a quaternion cap of radius $u\le1$ has mass at least $c u^3$. The energy changes by at most $s^2/4$ there, by the four-link telescoping bound. Thus
$$
 I_b/I\le \exp\{ C(1+d)^4\log(C(1+d)/s)-\beta s^2/4\}.                 \tag{M3}
$$
The inequality is uniform before integrating the two exteriors. Also $I/A_0^2\le\exp(Cm\log(2+\beta))$. Indeed each conditional density has log chord slope $\le12\beta$ per link, by the six staples and a positive integral. Integrate $\sqrt{pq}$ in caps of radius $1/(1+\beta)$ around its maximum and use $I\le\|\sqrt{pq}\|_\infty A_0$.

Here and below the sign-channel estimate for $\hat x(u)$, the nearest unit vector to the four numbers $4\overline{1_+}-2$ (fixed choice at zero), is
$$
 \Pr(|x-\hat x|>v\mid x)\le 8e^{-nv^2/128}.
$$
This follows by the four coordinate Hoeffding inequalities and the factor two for projection. Let $K$ be the channel on the patch with the prescribed mixed exact/noisy mask. Use the output law $H$ of product Haar as reference and write $p',q',p_b'$ for output densities. Then
$$
 R^P(B_s\mid\text{remote record})
 \le \frac{\int\sqrt{p_b'q'}\,dH}{A_0}
 \le \frac{(\int p_b'q'\,dH)^{1/2}}{A_0} .
$$
The first inequality uses $p_b'/p'\le1$, and that the channel increases affinity. For the last integral, draw $x$ Haar, the channel given $x$, then $x'$ from the Haar posterior. It equals $E[p_b(x)q(x')]$. For a single noisy link the kernel from $x$ to $x'$ is symmetric and doubly stochastic. A uniform bound on its conditional exponential moment suffices here. The following elementary, slightly lossy bound avoids assuming homogeneous sign noise on the sphere.

For $u$ a whole sign string, $H(u)\ge c n^{-3}\sup_x K(u\mid x)$ by a radius-$c/n$ cap and the $O(n)$ log slope. Consequently
$$
 \sum_u\frac{K(u\mid x)K(u\mid x')}{H(u)}
 \le Cn^3\sum_u\sqrt{K(u\mid x)K(u\mid x')}
 \le Cn^3 e^{-cn|x-x'|^2}.
$$
The last bound follows by multiplying the Bernoulli affinities and using their squared difference of square roots. Thus $E[e^{12\beta|x-x'|}\mid x]\le C n^3 e^{C\beta^2/n}$. Exact links cost one. Applying this to $q$ alone yields $\int p_b' q'\,dH\le e^{Cm\log(2+\beta)}I_b$. There is no regularity assumption on the hard event. We get
$$
 R^P(B_s)+R^Q(B_s)
 \le 2\exp\{C(1+d)^4\log(C(2+\beta)(1+d)/s)-\beta s^2/8\}.             \tag{M4}
$$
This is local at a flat facet. It is uniform in the retained remote records but averages the patch's own readings. Arbitrary prescribed exact rough readings there would make the assertion false.

Choose once and for all a sufficiently small $\alpha>0$ and put
$$
 s=\beta^{-\alpha},\qquad L=\lfloor\beta^{\alpha/100}\rfloor,\qquad W=L^3 .
$$
Use (M4) with a smaller box of half side $10W$, hence with $d\le C((10W+2)/s)^C$. By decreasing $\alpha$ we have $d\le\beta^{1/10}$ eventually and the right side of (M4) is smaller than every power of $1/\beta$. These choices are independent of $R$, the mask and the exterior.

## 4. Two estimates under the actual lifts

**A fixed starting plane.** For all parallel spatial edges in a facet, let $C_{k,e}$ be the chord of the $1$ by $k$ rectangle from that plane in either normal direction. Use any subset of at most $CJ$ such edges. In the notation of Narrow rectangles (16), integrate the simultaneous exponential against independent Gaussian vectors of covariance $(\beta/k)I_4$. The Gaussian on the right gives $4$ per edge. The closing density factor costs at most $C J(k/N)\log(2+\beta)$. Thus
$$
 \log E_{\mathsf W}\exp\left(\frac{\beta}{2k}\sum_e C_{k,e}^2\right)\le C J,
 \qquad 1\le k\le L .                                                   \tag{M5}
$$
All edges use a common initial plane. Changing the time axis or reversing its orientation preserves this estimate. For tangential plaquettes of a facet take $k=1$ with one tangent axis as time. If starts then have varying time coordinates, use instead the [joint plaquette bound](Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean#L440) at coefficient $\beta/48$ for the whole set.

The marginal of either unobserved endpoint on the slab of radii $[a-20W,a+20W]$ has log density ratio against $\mathsf W$ bounded by $2B$ in absolute value. For the outside use the ring $(a+20W,b]$ and average over the ordinary exterior. For the source use $(H+1,a-20W]$ at fixed outer data. Indeed the log oscillation of the ratio of normalized inner distributions at any two outer values is at most the ring cross ratio, by integrating the pointwise cross inequality. Multiplication inside by a positive source changes its log expectation by at most that oscillation. The final density ratio has mean one. Both rings have width at least $R/16$ eventually. Hence the contact densities, also after the channel, have mutual log ratio bounded by $4B$. In particular $-\log A\le2B$. Relative entropies of the lifts to their own endpoints with the same channel add to $-2\log A$. Data processing to the slab and the marginal comparison bound each lifted slab entropy relative to $\mathsf W$ by $6B$. Applying the entropy inequality to (M5) and to the plane plaquettes gives, at every fixed mask and either lift,
$$
 E\sum_e C_{k,e}^2\le C J k\ell^2/\beta,\qquad
 E\sum_{p\ {\rm tangential\ on\ plane}}D_p\le C J\ell^2/\beta.           \tag{M6}
$$
Bounded overlap of such sets only changes $C$. This is where a fixed-start bound is needed.

**Common auxiliary strings and forcing one bit.** Append to every exact link $x$ an auxiliary string from the same channel, conditioned on
$$
 {\cal A}(x,u)=\{|\nabla_{\mathbb R^4}\log K(u\mid x)|\le4\sqrt n\}.
$$
The probability is at least $11/12$ since the mean of this derivative is zero and its expected square is $\sum_i n/(4-x_i^2)\le4n/3$. This is a postprocessing coin. It changes neither posterior given the exact record nor its midpoint. For each noisy link use its actual string. Compute $\hat x$ from the string alone in both cases.

For each link, in either augmented lift,
$$
 E|x-\hat x|^2\le C/n,\qquad
 \Pr(|x-\hat x|>v)\le C e^{-cn v^2}.                                     \tag{M7}
$$
For exact links this follows from the tail in §3. For a noisy link hold all other records $w$. Let $p(x),q(x)$ be its two conditional densities before that channel. With $E=\{|x-\hat x|>v\}$ write $p'_E(u)=\int p(x)K(u\mid x)1_E\,dx$. As in §3 the midpoint probability times the new affinity is at most $\sum_u\sqrt{p'_E(u)q'(u)}$. In Cauchy's inequality put $r(u)=\sqrt{q(\hat x)/p(\hat x)}$ on the first factor and $1/r(u)$ on the second. Then
$$
 \sum_u p'_E(u)r(u)\le \int\sqrt{pq}\,dx\ \sup_x E_{u\mid x}[1_E e^{12\beta|x-\hat x|}].
$$
The other sum obeys the same bound without $1_E$. The tail in §3 and $\beta/\sqrt n=O(1)$ prove (M7) by Cauchy and affinity monotonicity. This proof conditions on the other original records. Additional exact-link coins there depend only on already pinned values.

Write $\widetilde R_T$ for either augmented lift. For $e\notin T$ and any nonnegative cost $H_e$ of the latent field, the other records and the common strings, **using the same function in both masks** and with no need to know the bit at $e$, one has
$$
 E_{\widetilde R_T}H_e\le C E_{\widetilde R_{T\cup\{e\}}}H_e .             \tag{M8}
$$
In this comparison take $x$ from the completion, also on the noisy side. Here is a proof. Before conditioning the extra coin on ${\cal A}$, the new-to-old density ratio for the $P$ lift, using joint record densities at $(w,x)$ and $(w,u)$, is
$$
 \frac{A}{A'}\sqrt{\frac{p q'}{q p'}} .
$$
For the $Q$ lift invert the square root. The ratio $A'/A$ is bounded by a constant. At each $w$, use $\sqrt{p'q'}\le(p'r+q'/r)/2$ with $r$ as above using the joint densities. Sum and integrate as in (M7). On ${\cal A}$, Taylor's formula on the chord and the ambient Hessian between $-n I$ and $-n I/9$ give
$$
 -4\sqrt n\,d-nd^2/2 \le \log(K(u\mid x')/K(u\mid x))
                        \le4\sqrt n\,d-nd^2/18,\qquad d=|x-x'|.
$$
For $p'/(p K(u\mid x))$ and likewise $q$ the bounds are $c n^{-3/2}$ and $C n^{-3/2}$ by integrating the cap $d\le n^{-1/2}$ and using radial Haar density $\le C d^2$ with log slope $12\beta$. The density ratio is therefore bounded below on ${\cal A}$. Conditioning the old coin there costs at most $12/11$. Other coins are identical conditionally. This proves (M8).

In particular, if an array of such costs has $E_{\widetilde R_T}\sum_{e\in C} H_e\le D$ for each fixed mask, then
$$
 \int_0^1\frac{dt}{1-t^2}E_T\sum_{e\notin T} E_{\widetilde R_T} H_e
 \le (1+C)D\log 2.                                                       \tag{M9}
$$
For each summand force $e$ exact and keep all other bits independent. Its measure is $dt/(1+t)$. Compare this forced law to the unforced mixture by (M8) on the noisy alternative, and sum. For unit costs the original weight is exactly $J\log 2$. The point of the auxiliary strings is to allow an operator that mixes many rows to be used **before** taking the norm, with identical coefficients on both sides of (M8).

## 5. The half-slab calculation

Discard for now the $O(R^2(d+W+1))$ bases within $2d+30W+10$ of an edge of a facet, increasing $d$ to cover each enlarged tile. Their full squared force price is $O(\beta^2 R^2(d+W+1))$ by the exact row weight. Normal links in the remaining part have zero exact score by the independent head rotation in §3. Work on the tangential edges of each remaining facet. Cover the bases by disjoint cores of side $W$ on a grid, using full tiles enlarged by $W$ on all sides. Keep cores intersecting the remaining region, estimating only the desired edges there. Enlargements have bounded overlap and stay on the flat facet with the required margin.

On each enlarged tile choose a fixed coordinate tree on the contact plane. Gauge the **estimated** spatial links $\hat x$ to one on that tree by vertex rotations. Extend these same frames in both normal directions by the actual normal transports of the particular completion. Write $X_k$ for the spatial edge quaternions in this gauge at height $k$ and $\widehat X_0$ for the estimated ones in the initial gauge. The initial rotation is common given the record and coins. Axial links are one. In particular
$$
 |X_k-X_0|=C_{|k|,e},\qquad |X_0-\widehat X_0|=|x-\hat x|.
$$
Use $Y_k=\operatorname{Im}(X_k-\widehat X_0)$. For the sum of squared edge norms over enlarged tiles, denoted by $\|\cdot\|^2$, (M6) and (M7) give
$$
 E\|Y_k\|^2\le C J(|k|\ell^2/\beta+1/n),\qquad |k|\le L .                 \tag{M10}
$$

We record the error of linearization with the powers of the tile size. Outside the event of (M4) and an error $>s$ in any plane link estimate, each $|X_k-1|\le C W^2s$ on the tile. Indeed a tree loop uses at most $C W^2$ tangential plaquettes by straightening its coordinate word. Its product for $\hat x$ differs from that for the actual plane by at most $C W$ times the maximum edge error. A normal strip adds at most $Ls$. The exceptional probability **per tile** is smaller than every inverse power by (M4), (M7) and a union bound. No simultaneous clean event over the full surface is used.

For a corresponding mean-square bound, a tree loop costs at most $C W^4$ times the sum of the plane deficits and squared link errors over that tile, even allowing repetitions by bounding each term by the maximum. Count $O(W^3)$ edges per tile, apply (M6), (M7), and use the normal strips again. Thus for each layer,
$$
 E\sum_{\rm tiles,edges}|X_k-1|^2\le C W^7 J\ell^2/\beta .
$$
Multiplying by the good-event maximum squared and using the trivial bound on each exceptional tile gives
$$
 E\sum_{\rm tiles,edges}|X_k-1|^4
 \le C W^{11}s^2 J\ell^2/\beta +O_A(J\beta^{-A})                         \tag{M11}
$$
for every fixed $A$. Constants multiplying the negligible terms may depend on $A$.

Let $D=d_{\rm sp}^*d_{\rm sp}$ be the ordinary spatial curl squared on real edge arrays, acting on each imaginary component. Here $d_{\rm sp}$ sums oriented edge values round a spatial square. Extend to the infinite spatial grid with a compactly supported tile cutoff $\chi$, one on the core with two layers to spare, zero near the enlarged tile boundary, and nearest-neighbor differences at most $C/W$. For $W$ sufficiently large these requirements are compatible. $D$ is bounded, self-adjoint and nonnegative. Its stencil has bounded range and size, so
$\|[D,\chi]Y\|\le C W^{-1}\|Y\|$ using the enlarged tile. One can equivalently use a finite periodic grid with padding.

At an interior spatial edge the left force in the chosen frame, divided by $2\beta$, is
$$
 \operatorname{Im}(X_{k+1}+X_{k-1}-2X_k)-D\operatorname{Im}X_k + h_k .
                                                                        \tag{M12}
$$
The remainder has magnitude at most $C\sum_{i\ {\rm in\ star}} |X_i-1|^2$. In fact each oriented face contributes minus its signed curl to first order, since conjugation changes the sign of the imaginary part and $\operatorname{Re}X-1=-|X-1|^2/2$. Terms with at least two increments have the stated bound by the finite product expansion. The two normal faces give the consecutive difference in (M12). This is a pointwise Taylor bound on unit quaternions, including bad configurations. From (M11),
$$
 E\|\chi h_k\|^2\le C W^{11}s^2 J\ell^2/\beta+O_A(J\beta^{-A}) .
$$
Only local rows multiplied by the cutoff are needed.

Write $\Delta$ for the difference of the two conditional expectations given the same record and auxiliary coins. Set $v_k=\chi\Delta Y_k$. At $0<|k|<L$ the mean force of each endpoint on these spatial links is zero. This is Haar integration by parts on the individual unobserved link. The frame used in that derivative depends on the plane data and normal links only, and the source, held boundary and all likelihoods miss that link. At height zero on an exact row, (M12) gives the actual score difference rotated by the common known frame. There is no differentiation of the data-dependent frame. Rotate the already evaluated derivative. Subtracting cancels $\widehat X_0$ at every height. Thus on each half,
$$
 (2+D)v_k-v_{k+1}-v_{k-1}=\Delta Z_k,\qquad
 Z_k=\chi h_k+[D,\chi]Y_k,\qquad 0<|k|<L .
$$
On the core at every exact tangential row the rotated $G/(2\beta)$ is
$$
 v_1+v_{-1}-(2+D)v_0+\Delta(\chi h_0).                                  \tag{M13}
$$

For a spectral value $\lambda\ge0$ of $D$ put $2\cosh u=2+\lambda$. The solution on the positive half satisfies
$$
 v_1=A_0 v_0 + A_L v_L+\sum_{k=1}^{L-1} B_k\Delta Z_k,\qquad
 A_0=\frac{\sinh((L-1)u)}{\sinh(Lu)},\quad
 A_L=\frac{\sinh u}{\sinh(Lu)},\quad
 B_k=\frac{\sinh((L-k)u)}{\sinh(Lu)}.
$$
The fractions act by spectral calculus with their continuous limits at zero. Substitution in the scalar recurrence, or telescoping against $B_k$, proves the formula. Their norms are at most $1,1/L,1$ respectively, also on gradients where $\lambda=0$. The negative half uses $-k$.

For clarity define a single random vector on each completion, before projection,
$$
 {\cal H}=[2A_0-(2+D)]\chi Y_0
  +A_L\chi(Y_L+Y_{-L})+\sum_{k=1}^{L-1}B_k(Z_k+Z_{-k})+\chi h_0 .
$$
Use its core rows only. The score in (M13) equals $\Delta{\cal H}$. All its inputs are functions of the latent field and the strings alone. In particular evaluating the *same* formula at an unpinned row requires no unobserved exact record. We do not assert a score identity there. The two components subtract the same estimated plane. This subtraction, prior to estimating the size of the random vectors, removes an otherwise uncontrolled plane term.

The operator bounds, (M10), (M11), and $\|\sum_{k<L} b_k\|^2\le L\sum_{k<L}\|b_k\|^2$ give for either augmented lift at every mask
$$
 E\|{\cal H}\|^2\le C J\left[
 \frac1n+\frac{\ell^2}{\beta L}
 +\frac{L^2 W^{11}s^2\ell^2}{\beta}
 +\frac{L^3\ell^2}{\beta W^2}
 +\frac{L^2}{W^2 n}\right]+O_A(J\beta^{-A}).                            \tag{M14}
$$
Indeed the far trace pays $L^{-2}$ times the bound for $Y_L$. The commutator pays $L/W^2$ times the sum of (M10) over heights. The sign of the commutator follows from $D\chi=\chi D+[D,\chi]$. No estimate uses an inverse curl on the gradient subspace.

At an exact row use $|\Delta{\cal H}_e|^2\le2(E_P[|{\cal H}_e|^2\mid z,\mathrm{coins}]+E_Q[|{\cal H}_e|^2\mid z,\mathrm{coins}])$. Apply (M9) to $|{\cal H}_e|^2$ after all the spatial operators in (M14). With $W=L^3$ and $s=\beta^{-\alpha}$ the nonlinear factor $L^{35}s^2$ is $O(L^{-1})$, and $L^3/W^2=L^{-3}$. Multiplying by the squared force scale gives
$$
 {\cal S}_2(y)\le C_\delta [J\beta\ell^2/L+J\beta^2/n+
                        \beta^2 R^2(d+W+1)] .
$$
This proves (M1), for example with $\eta=\alpha/200$ after reducing $\alpha$ as specified. The log factor can be dropped from the first term if using SB Appendix A instead of the earlier ring estimate. The same order holds for the $dt/(1-t)$ convention by comparison. No log of the number of masks has been inserted.

## 6. A bound on the actual signed spectral intervals

There is a stronger implication than a bound on the final score. One can estimate the variation **inside** the band for each of the two original signed measures in SB, without changing their spectral operators. In particular the cancellation in (M13) is useful before the last projection.

Use SB §§1, 3, 4 and Appendix B, with $x=1-\lambda$, $r=\lfloor R/40\rfloor$, $m=\lfloor(r-5)/2\rfloor$, $\tau=(\log(2J)/(2m))^2$ and $d\omega=dt\,{\rm Ber}(t)^C(dT)\rho_{y,T}(dz)/(1-t^2)$. The new $m$ is the propagation degree, unrelated to the earlier patch count. Denote by $\xi$ the balanced measure with equal radial weights, by $\nu$ the original path measure, and by $|\cdot|$ the vector total variation at a given record. The following bounds are for the uncut strip and retain the two distinct measures. Write $U_*=\sqrt{J\beta^{1-\eta}}$. For all $0\le q\le\tau$,
$$
 \begin{aligned}
 \big\||\xi|(\{q\le x\le\tau\})\big\|_{L^2_\omega}
    &\le C_\delta U_*\min(1,(m\sqrt q)^{-1}),\\
 \big\||\nu|(\{0\le x\le\tau\})\big\|_{L^2_\omega}
    &\le C_\delta \sqrt J\,U_* .
 \end{aligned}                                                        \tag{M15}
$$
At zero the minimum is one. The extra $\sqrt J$ on the path estimate is real in the argument. We can absorb logarithms without reducing $\eta=\alpha/200$ by keeping $L$ in (M14) to the end.

### Intermediate laws

The balanced estimate only needs the two endpoint lifts. For the path estimate also consider SB's normalized strip law $D_\theta$ before observing, at $0\le\theta\le1$. It is the ordinary strip at $y_*$ multiplied by $b_-^{1-\theta}b_+^\theta$ and renormalized. Here $b_-$ is the inner conditional mean of $e^S$ at radius $a-r$ and $b_+$ the ratio of the ring fillings between radius $a+r$ and $b$ with the two outer values. Define $R_\theta=\rho(dz)D_\theta(dU\mid z)$ on this strip. All local conditional rows used below are strictly between the two ends. We verify the analogues of (M6), (M7), (M8) and (M11).

1. Each end log factor has oscillation $\le B$ by the ring bound since $a-r-H-1$ and $b-a-r$ exceed $R/16$ eventually. Thus $D_\theta$ and either endpoint strip law have log ratio bounded by $2B$ in absolute value, and likewise after observing. The conditional log ratio bound is $4B$. The record entropy of $\rho$ relative to the record of $D_\theta$ is $O(B)$ by the endpoint comparison in §4. The unobserved slab under $D_\theta$ is within $O(B)$ in log density of $\mathsf W$ by the same comparison. This proves (M6) for $R_\theta$.
2. At a noisy link, put $a(u)=4\overline{1_+}-2$ coordinatewise. The proof of (M7) for the first endpoint also gives $\Pr(|x-a(u)|>v)\le C e^{-cnv^2}$ by putting this event in the first factor. Thus, under the common record, except at cost $Ce^{-cnv^2}$ there exists a unit $x_0$ within $c_0 v$ of $a(u)$ for any fixed small $c_0>0$. Given all other links and this record, the density under $D_\theta$ in $x$ is proportional to the sign likelihood times a factor of log slope $12\beta$. The ambient log likelihood gradient at $x_0$ has norm $\le C n c_0 v$ by the Bernoulli formula. For $d'=|x-x_0|$ its log increment is at most $C n c_0 v d'-n(d')^2/18$ and at least $-C n c_0 v d'-n(d')^2/2$. For $v\ge C_1/\sqrt n$ and $d'\ge v/2$, the upper increment including the tilt is at most $-c n(d')^2$ by choice of $c_0,C_1$. The lower integral on $d'\le n^{-1/2}$ is $\ge c n^{-3/2}e^{-C-C c_0\sqrt n v}$ times the density at $x_0$ before normalization. Integration of the upper tail with $C(d')^2\,dd'$ and $|\hat x-x_0|\le2c_0 v$ now gives (M7) uniformly. Smaller $v$ cost only a constant. At exact links the same auxiliary coins apply.
3. With $p_\theta,p'_\theta$ the two joint record densities before and after forcing that bit noisy, the new-to-old lift ratio before coin conditioning is
$$
 (A/A')\sqrt{p'q'/(pq)}\,p_\theta/p'_\theta .
$$
The three cap comparisons in §4 hold with identical orders, because the extra strip factors miss the row. Thus (M8) and (M9) hold for $R_\theta$.
4. We need the curvature estimate under $R_\theta$, where the record is generated by the endpoint midpoint. The following fixed-plane consequence of §2 suffices. For a single field with all tangential links identically one on the plane, the proof of (M2) works keeping that plane identically one. Use the same slides to bound perimeter costs and fill all the flat plane pieces by one, including the common central three-cube or cap. The bounds for adjacent cells are unchanged. The proof of polynomial radius gives a saving $s^2/2$ within a common half side $d_1\le C((10W+2)/s)^C$.

   Suppose instead that every tangential plane square in this box has chord at most $w$. A coordinate tree gauge makes its links within $C d_1^2 w$ of one, by the same word straightening as in §5. Set those links to one temporarily, then restore them after the repair. This costs at most $C d_1^5w$ in total by the six staples, counting both changes. One may bound the change using the energy in the box, since after restoration all changed links are interior. A chord $\ge s$ survives at size $\ge s/2$ during flattening if $w$ is sufficiently small. Use the radius for $s/2$ from the outset. Taking $w=c s^2/(1+d_1)^5$ with small absolute $c$ gives a net saving at least $s^2/16$ with the prescribed plane unchanged. The tree rotation can be extended arbitrarily outside and undone at the end.

   To check the plane condition, couple $R_\theta$ with the first endpoint lift by their common record. Each tangential link differs by at most $w/16$ except at probability $C e^{-c n w^2}$ by (M7) for both. The endpoint has plane chords below $w/2$ throughout this box outside the exceptional probability of (M4) with parameters $d_1+2,w/2$ for the smaller region and threshold. The union bound is local. Both radii and $1/w$ are bounded by fixed powers of $(10W+2)/s$. Decrease $\alpha$ once more so all these quantities are $\le\beta^{1/10}$ eventually. Enlarge the facet margin $d$ of §5 to cover these radii. These choices preserve every previous estimate.

   Finally, drop the local normal records in evaluating the gauge-invariant bad event. The independent head rotations in §3 hold also for $D_\theta$ because both end factors are remote. Condition on the actual tangential plane and the exterior of the repair box under its posterior. The plane readings are now constant and every changed link is free. The Haar cap comparison of (M3), with the reduced saving, costs $\exp(C(1+d_1)^4\log(C(1+d_1)/s)-c\beta s^2)$. Together these bounds prove the required per-tile superpolynomial tail. In particular (M10), (M11) and the random-vector estimate (M14) hold under each augmented $R_\theta$. The conclusion concerns an averaged local observation. We have not changed the original interpolation to the geometric mean of the joint latent densities.

### Recovering the force itself on the band

At fixed record and auxiliary strings work in the conditional Hilbert space of either $D_\theta$ or the balanced mixture $M$ of the two normalized endpoint posteriors. Write $P_0$ for expectation onto odd layers (integrate even), $Q_0$ for expectation onto even layers, $K=P_0Q_0P_0$ and $\Pi=1_{[1-\tau,1]}(K)$. For any vector $g$ in the range of $\Pi$,
$$
 P_0g=g,\qquad \|(1-Q_0)g\|^2=\langle g,(1-K)g\rangle\le\tau\|g\|^2 .
$$
Thus any $f$ of zero conditional mean given the odd or given the even layers satisfies $\|\Pi P_0 f\|\le\sqrt\tau\,\|f\|$. The first case actually gives zero. This uses no assertion on the rest of the spectrum.

Here is the relation of this observation to the actual force. On each tangential tile let $f_k$ be the rotated spatial force at height $k$, divided by $2\beta$. Substitution of (M12) into the **pointwise** recurrence for $\chi Y_k$ gives right side $Z_k-\chi f_k-\chi D\operatorname{Im}\widehat X_0$ since $\widehat X_0$ is subtracted at every height. At height zero the same constant spatial term enters with negative sign. Solve as before. The result on the core at exact rows is
$$
 f_0={\cal H}-\sum_{k=1}^{L-1}B_k\chi(f_k+f_{-k})+c(z,\mathrm{coins}),
                                                                        \tag{M16}
$$
where the constant consists of the displayed estimated-plane terms only. Centering in either law removes it. Each rotated $f_{\pm k}$ has zero conditional mean given the other parity. Indeed hold all links except the individual spatial link in the rotated force. The frame uses no such link. Haar integration by parts is valid even in the mixture because its density factors at the ends. Each summand in (M16) therefore costs at most $\sqrt\tau$ times its own norm after projecting. The initial rotation at an exact row is known and orthogonal, so it does not change the trace bound. The full operator $B_k$ has norm at most one. Each of its rows applied on a tile involves at most $C W^3$ supported entries. Hence its contribution for a single output edge has norm at most $C W^{3/2}$ before projection, by Cauchy and the uniform staple bound.

The normal rows require a separate check since a zero endpoint score alone need not imply a zero spectral measure. At each interior normal head the other seven incident links are free and based on its neighboring layer, of relative height $+1$ or $-1$. Rotate the head, holding the exact incoming link fixed and changing just those seven Haar links. Gauge invariance of the incident action identifies the derivative with the negative of that for the incoming link under the head rotation, an orthogonal change of force coordinates depending only on the pinned link. The other observations and boundary weights are unchanged. Integrating gives zero conditional mean for that force given the opposite parity. This provides the same $\sqrt\tau$ estimate. At edges of facets use the trivial bound on the whole row, as in §5.

Let $V_{\rm band}$ be the sum over exact scalar components of $\|\Pi P_0(F_i-E F_i)\|^2$, using the respective conditional expectation. The left side is independent of the extra coins. Average the bound over them. Combining the centered (M16) with (M9), (M14) and the exact row count yields, for either law and uniformly in $\theta$,
$$
 \int V_{\rm band}\,d\omega \le C_\delta\left[
 J\beta\ell^2/L+J\beta^2/n+\beta^2R^2(d+W+1)
 +\tau J\beta^2 L^2W^3\right].                                           \tag{M17}
$$
The last term is negligible since $\tau=O_\delta(\beta^2/R^2)$. This estimate is for the original force and the original spectrum in each law.

To pass to variation, use orthogonality on any disjoint spectral partition inside the band. For the balanced measure $\xi$ of SB (B4), Cauchy gives $2\sqrt{V_{\rm band}}$ times the norm of the restricted balanced label $b_w$. On $x\ge q$ the latter is at most $\min(1,C/(m\sqrt q))$ by (B3), using the averaged odd-layer label. For the path measure $\nu$ apply the same partition estimate at each $\theta$, then Cauchy in $\theta$. The centered log tilt is $L_X-E_\theta L_X$ with $L_X=\log b_+-\log b_-$. Its squared norm integrated over $\theta$ is the difference of its uncentered endpoint means by differentiation of the conditional log partition, at most $2B$. Hence the variation costs at most $(2B\int_0^1 V_{\rm band}(\theta)\,d\theta)^{1/2}$. This proves (M15) using $B\le C_\delta J\ell^2$ and $\ell^4/L=O(\beta^{-\eta})$. No pointwise sign assumption has entered.

### Consequence for the ordered interval test

Pair either signed vector measure with any unit test in $L^2_\omega$ and integrate as in SB (7). For $0<u<\tau$, let $E_u$ be the largest absolute cumulative through $u$ and $P_k$ the largest minimum alternating net mass on $k$ disjoint successive intervals in $(u,\tau)$, as in SB (8). By Cauchy for the test and disjointness of these intervals, (M15) gives
$$
 \begin{array}{ll}
 E_u\le C_\delta U_*,\quad
 P_k\le C_\delta U_*/[k\max(1,m\sqrt u)] &\text{balanced},\\
 E_u+kP_k\le C_\delta\sqrt J\,U_* &\text{original path}.
 \end{array}                                                            \tag{M18}
$$
In the balanced choice $m\sqrt u=\tfrac14\log(2J)$ and $k=\lfloor\log(2J)/64\rfloor$ the alternating price is therefore $O_\delta(U_*/\log^2(2J))$. This improves the variation input of SB §4 by a power of the coupling even in the interior of the band. The same estimate applies after reversing the test. No transfer from one signed spectral distribution to the other was used. The cumulative still costs $U_*$, and both balanced prices allowed here are too large for SB (9).

## 7. Remaining work

The signed, Chebyshev-filtered slow vector of the original path in SB §3 has squared integrated norm $O_\delta(J\beta^{1-\eta})$ by (M1) and the $O(\sqrt\beta)$ error there. The same conclusion holds for the balanced angular average by SB (B6). These implications use the respective paper comparisons. The variation conclusions (M15)–(M18) additionally use the parity estimate, since small signed sums alone would give no control on subintervals.

The upper bound in (M1) divided by the requested order is still of order $J/(\beta^{1+\eta}\ell^2)$, diverging on the physical schedule. The height $L$ in (M14) is microscopic compared with $R$. Even replacing $L$ by $R$ in the first term alone would leave a factor of order $R^2/\beta$. A bound on the signed transmission of the low spatial modes beyond these local slabs is still needed. The formula for $A_L$ suppresses high spatial frequencies but its zero-mode multiplier is exactly $1/L$. Treating all the spatial gradients by this worst case loses information. Any further use of transversality must account for the sign likelihood at a noisy vertex.

The proof keeps the original experiment. It covers an uncut normalized endpoint with all later strings retained, and a value-independent ordering of those strings. A hard moving cut changes both the conditional law and its derivative. A new normalized multiplier introduces the derivative of its log normalizer. Neither is included in the free spatial rows of (M12). There is no extension here to arbitrary revealed partial sign counts, adaptive value selection, the deep normalized 192-path tower, the full class induction, a uniform lower bound on noisy affinity, or the Yang–Mills mass gap.

**Checks that could falsify this argument.** A failure of the paired extension on a fixed plane, an error in the slide incidence when the normal translation is absent, or an exact-row coefficient depending on the mask bit after augmentation would invalidate the transfer. One-field filling alone does not justify (M3). Ordinary-link independence is used nowhere for conditional rows. The bound is weak enough to allow a Coulomb phase or a massless comparison field. The geometric input uses the three-sphere filling in dimensions up to four. It is not a theorem about U(1), discrete groups, SO(3), SU(5), five-dimensional fields, or Gaussian fields.


## 8. Reproducibility

The paper inputs in §1 were read in III, through commit 44ee826683. The recovered SB and TS papers are identified by SHA-256 prefixes 9a6fb1e012a2adb3 and a1b3a19dc8fb813d. The local continuation archive for Derive Roughness Bound includes the inputs and the check script under `checks/check_midpoint.py`. Its finite examples check the dyadic normal windows, midpoint change of law for both endpoints and an intermediate law, mask weights, quaternion derivative, paired Green formula and parity projection. Changing the sign of the commutator moves the Green residual from below $10^{-12}$ to above $40$ in this example. Replacing zero conditional mean by centering alone moves the projected operator norm from $0.1404$ to one at $\tau=0.08$. These are diagnostics. They do not check the geometric existence argument, the estimates uniform in the fields, or the physical limit.

## Appendix. Three consequences for the original ladder question

These concern a single step or an explicitly held patch. No step of §§1–6 uses them. The reference for the smooth cost and the block turn is *Local roughness in a costed SU(2) ladder*, SHA-256 prefix b961156ff91be00a.

### A. A direct deduction from the later Wilson root

At a fixed deficit $d>0$ take $R_d,C_d$ from [root 2927](Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L419). On its allowed periods let $L_d$ bound the number of links of its ball and $P_d=6L_d$. Write $S=\sum D_p$, $S_t=\sum D_p\,\mathrm{smoothTransition}(D_p/t-1)$ for this appendix. For an old multiplier $h$ of patch log oscillation $\le A$, absorb the **entire** simultaneous smoothing error into the multiplier of an ordinary Wilson law at coupling $b$,
$$
 h e^{-bS_t}=\big[h e^{b(S-S_t)}\big]e^{-bS}.
$$
Each changed summand of $S-S_t$ lies in $[0,2t]$, so the new oscillation is $\le A+2btP_d$ and the multiplier is positive continuous if $h$ is. The entered theorem gives directly
$$
 \Pr(D_p\ge d\mid\mathrm{outside})
 \le\min(1,C_d e^{A-b(d/4-2tP_d)})\le\min(1,C_d e^{A-bd/8})
 \quad (t\le d/(16P_d)).
$$
In particular one can use the forward or the cancelled reverse oscillation from the first paper, checking that the chosen patch is free. This shorter deduction loses a factor two in the exponent compared with the first paper. It avoids using its stronger mesh argument and does not establish that exponent in Lean. Unlike a whole-volume comparison, the constant does not deteriorate with the periods.

### B. The switch can hide a whole plaquette mode

Here is an explicit obstruction to lowering the target into the silent part of the cost **uniformly in the fine field**. Take first a translation-covariant collection of fixed weighted paths of length at most ten as in [root 2876](Aperanton/BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D.lean#L494), with endpoints separated by two unit steps. For every sufficiently small $t>0$ and any $0<d<t$, some even fine period and some fixed fine field satisfy, for a specified coarse 01 plaquette and the power-one cost,
$$
 \lim_{a\to+\infty}\ \inf_{b\ge0}
     \Pr_{K_a(U,\cdot)e^{-bS_t}}(D_p>d)=1 .                               \tag{A1}
$$
All probabilities here include division by the full normalizing integral.

Use the circle of quaternions generated by a fixed imaginary unit $i$. On the fine $N^4$ torus, $N$ even and $N>12$, take $\theta=2\pi k/N^2>0$. In representatives $0,\ldots,N-1$ set
$$
 U_1(x)=e^{i\theta x_0},\qquad
 U_0(x)=\begin{cases}e^{-i\theta N x_1}&x_0=N-1,\\1&\text{otherwise},\end{cases}
 \qquad U_2=U_3=1 .
$$
Every 01 face equals $e^{i\theta}$ including the wrap corner by quantization. Every other increasing face is flat. A path followed by the inverse straight path is a closed word of length at most twelve. It lifts to a closed word since $N>12$. Sorting its letters and cancelling inverses gives holonomy $e^{i n_\pi\theta}$ for an integer $|n_\pi|\le 144$, independent of translation of the word. For small $\theta$ the average of these phases has positive real part. Thus the unique single-link mode of $K_a$ is the straight double link times the phase of that average. Under translation covariance this correction is constant in the base for each direction and cancels in every plaquette. The mode field has 01 deficit $2-2\cos(4\theta)$, all other deficits zero. Choose $k,N$ by density so $d<2-2\cos(4\theta)<t$.

A fixed open neighborhood of this field lies entirely in $S_t=0$ with $D_p>d$. The uncosted product concentrates in that neighborhood as $a\to+\infty$ by uniqueness of its maximum on the fixed compact volume. The cost is exactly one inside and at most one everywhere, so its normalized probability is at least the uncosted probability for every $b\ge0$. This proves (A1). Taking an arbitrarily large coefficient cannot make the switch respond.

For general spatially varying choices in the path class, the base-dependent phase corrections $\phi_\ell$ have $|\phi_\ell|\le144\theta$ by the sector bound. Every plaquette angle of the mode is bounded by $580\theta$ before reduction. The arithmetic mean of the unreduced 01 angles over the coarse torus is $4\theta$, since the coboundary of $\phi$ sums to zero. Choose $\sqrt t/1200<\theta<\sqrt t/1000$ and $t$ small. All deficits are below $t$. Some 01 deficit is at least $(4\theta)^2/2>t/180000$, by $2-2\cos u\ge u^2/2$ at these angles. This gives (A1) at least for $0<d\le t/180000$ and some plaquette without assuming translation covariance. It also explains why the obstruction survives changing a finite translation-invariant path list. It gives no lower bound of order one under the Wilson marginal on fine fields, a different quantifier. It neither refutes a genuinely repairing kernel nor decides an induction with a joint fine-field estimate.

### C. Packing disjoint block turns

In the reverse law of the first paper, choose $k$ distinct disjoint fine blocks whose incident links are free. Suppose a common event $A$ requires a link in a prescribed ball for each block, on a crossing link of that block that meets none of the other chosen blocks. Suppose the chosen rotation moves that ball off itself. The $2^k$ images of $A$ under all subsets of the turns are pairwise disjoint, as seen by testing a link in the symmetric difference of the subsets. Haar is preserved. The lower density ratio of a product of $j$ turns is at least $e^{-32|a|j}$ by the single-turn comparison, even if coarse factors overlap. Consequently
$$
 1\ge \Pr(A)(1+e^{-32|a|})^k,\qquad
 \Pr(A^c)\ge1-(1+e^{-32|a|})^{-k}.
$$
The number of tests now appears in the lower bound itself. There was no probabilistic independence assumption. These displaced events are gauge sensitive. No nonempty condition on plaquette deficits alone has the required displacement.
