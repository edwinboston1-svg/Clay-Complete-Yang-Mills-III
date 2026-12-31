# Two disjoint Wilson loops with negative covariance

**Research note for Edwin Boston · 27 December 2026**

The [OMOSEMON ledger, final paragraph](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-OMOSEMON-THE-SAME-SIGN-PREREGISTRATION.md#L195-L203) leaves open whether two simple Wilson loops without a shared edge always have nonnegative covariance under the SU(2) Wilson measure. It reports a positive answer for all 357 such pairs on one small box at three couplings. Here is a family in four dimensions where the loops have **no common vertex** and the covariance is negative at sufficiently small positive coupling.

This is a paper proof developed during the review, with finite checks in `wilson.py`. It has not been formalized in Lean or peer reviewed. It concerns a fixed lattice at strong coupling. The [crossing campaign](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-THE-CROSSING-CAMPAIGN-OF-THE-YANG-MILLS-GAP.md#L1481) explicitly excludes this conjecture from its proof.

## 1. Statement and the smallest example in this family

Assign independent probability Haar variables to positively oriented links, with the inverse on reverse links. The Wilson density relative to this product measure is proportional to

$$
\exp\!\left(\frac{\beta}{2}\sum_f \operatorname{tr} U_f\right),
$$

with one term for each elementary square. All traces are ordinary fundamental traces, so the identity has trace two. Write $W(C)=\operatorname{tr} U_C$.

**Theorem.** For every integer $m\ge2$ there are two vertex-disjoint simple cycles $X,Y$ of length $n=4m+6$ in the free box $[0,2m]\times[0,1]^3$ on the integer lattice such that

$$
\operatorname{Cov}_\beta(W(X),W(Y))
 =-2^{-2n-2}\beta^{n+1}+O_m(\beta^{n+2}).
$$

The same leading term holds in every larger free rectangular box and under any infinite-volume Wilson Gibbs law with the stated local conditionals. The bound on the remainder can be taken uniform over those laws for fixed $m$. No threshold uniform in $m$ is claimed. Dividing each trace by two divides the covariance by four.

For $m=2$, label a spatial point by $i=4x+2y+z$. Close each of these lists back to its first vertex.

| Loop | Fourth coordinate $t$ | Spatial labels in order |
|---|---|---|
| $X$ | 0 | 8, 4, 0, 2, 3, 7, 11, 9, 13, 17, 16, 18, 14, 10 |
| $Y$ | 1 | 8, 4, 0, 2, 3, 7, 11, 10, 14, 18, 16, 17, 13, 9 |

The first nonzero term is $-\beta^{15}/2^{30}$. This leaves the ledger's three coupling values on its original box undisturbed.

## 2. Construction

In spatial coordinates $(x,y,z)$ denote the middle square's corners by $a,b,c,d$ in cyclic order, with $x=m$ and $yz=00,01,11,10$ respectively. Take two paths.

- $A$ goes from $a$ straight to $x=0$ at $yz=00$, turns through $00,10,11$ there, and returns straight to $c$.
- $B$ goes from $b$ straight to $x=2m$ at $yz=01$, turns through $01,00,10$ there, and returns straight to $d$.

Set $p=c\to b$, $q=d\to a$, $r=c\to d$, $s=b\to a$. In the two time slices, take

$$
 X=(A\,p\,B\,q)_{t=0},\qquad Y=(A\,r\,B^{-1}\,s)_{t=1}.
$$

The projected loops differ modulo two by the boundary of the middle square. They use $A$ in the same direction and $B$ in opposite directions. This is the source of the minus sign. III had already found that sign with the arcs on top of each other in its [two decagons](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-OMOSEMON-THE-SAME-SIGN-PREREGISTRATION.md#L45-L49) and [Haar calculation](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/DOCS/III-OMOSEMON-THE-SAME-SIGN-PREREGISTRATION.md#L67-L73). The change here is to separate the time slices and lengthen the arms until the joined surfaces cost less than the separate ones.

## 3. Which surfaces can occur first?

Expand the unnormalized expectation in $\beta$. Changing one link from $U$ to $-U$ preserves Haar measure. Consequently the plaquettes used an odd number of times must have mod-two boundary equal to the inserted loops. At degree $k$ their number is at most $k$. At a minimum of area $k$ each of the $k$ faces occurs once, with weight $(\beta/2)^k$ after the permutation count cancels the factorial.

For a single loop, each of the $2m$ unit intervals along $x$ contains two longitudinal loop edges whose transverse points are distance two apart. The plaquettes parallel to $x$ in that interval project to an edge set in the transverse cube whose odd vertices are precisely those two points. This costs at least two plaquettes per interval. The product of means therefore starts no earlier than degree $8m$, strictly above $4m+7$.

**Claim.** The joint minimum is $4m+7=n+1$, with exactly two fillings. One runs a time strip over every edge of $X$ and adds the middle square at $t=1$. The other runs the strip over $Y$ and adds the square at $t=0$.

**Proof.** Work over $\mathbf F_2$. In each unit $x$ interval record the transverse edge set $V$ of its longitudinal plaquettes. The four odd vertices consist of the two ends of each of two time edges at diagonally opposite spatial corners. The unique two-edge solution $S$ consists of those time edges. Call it standard. Any other solution has at least four edges, since the cube is bipartite and two solutions differ by cycles of even size.

At a transverse slice the faces must fill the symmetric difference of the incoming and outgoing edge sets and the prescribed transverse loop edges there. Let $\mu$ be minimum filling area for a cycle in the transverse cube. It is subadditive under symmetric difference by adding fillings. Use zero for a missing incoming or outgoing set at an end. The cube has six faces and its only nonempty closed face set is all six, since each edge forces its two incident faces to agree.

Subtract $2m$ for the longitudinal baseline of each half, measuring from its outer end toward the middle. Its remaining cost $R$ consists of the excesses $|V|-2$, its outer end faces and its internal transition faces. Leave the middle slice out of both halves. Let $E$ be the two copies of the outer turn, one at each time. Then $\mu(E\triangle S)=2$, with the two time squares along the turn the unique minimum. The following estimates account for all alternatives.

1. If a half contains a standard interval, its transverse cost up to the first such interval is at least two by subadditivity. Thus $R\ge2$, with equality only for all standard intervals and the minimum end filling.
2. If there is a standard interval and the innermost interval is nonstandard, there are at least two units of longitudinal excess and at least one transition face after the last standard interval. Thus $R\ge5$.
3. With no standard interval, $R\ge2m\ge4$. Equality at four forces $m=2$ and both edge sets equal to $E$, since no transverse face can be spent.
4. If the innermost set has six edges, $R\ge6$. Its own excess is four. A prior standard interval costs at least two in transverse faces, and in the absence of a standard interval there is another nonstandard interval.

If both innermost sets are standard, the central cycle has the four time edges and the four middle connectors, two on each layer. It bounds either of two complementary triples of faces, so its minimum is three with exactly two choices. The total excess is at least $2+2+3=7$, achieved only by the stated strips.

If both innermost sets are nonstandard the two halves alone cost at least eight in excess. If just one is nonstandard, a zero central cost would force that set to consist of the other half's two time edges and all four connectors. Its six edges force total excess at least eight. For a nonzero central cost the only remaining way to reach seven is $4+2+1$. In the exceptional half of cost four the innermost set equals $E$ and has no time edge. The central cycle would then contain precisely the two diagonally opposite time edges of the standard half. No single cube face contains those two edges. This rules out the last case and proves the claim.

## 4. Exact Haar sign

For either minimizer integrate the links along the loop at the strip's starting layer. Each is shared by the loop and just one strip face. Orient that face oppositely at the link. Matrix coefficient orthogonality gives a factor $1/2$ and replaces the link by the other three sides of the square. Adjacent time links cancel. After $n$ integrations this gives $2^{-n}$ times the integral of the two projected loops and the middle square on one slice.

The two long path products $A,B$ are independent Haar variables, independent also of the four connectors. For $P,Q$ in SU(2),

$$
 \int \operatorname{tr}(UP)\operatorname{tr}(UQ)\,dU
   =\tfrac12\operatorname{tr}(PQ^{-1}),\qquad
 \int U P U\,dU=-\tfrac12 P^{-1}.
$$

The first identity follows from orthogonality and reality of the trace. For the second put $V=UP$. Conjugation invariance makes $\int V^2$ scalar, and $\operatorname{tr} V^2=(\operatorname{tr}V)^2-2$ has mean $-1$ by orthogonality. Hence, conditioning on the connectors,

$$
\begin{aligned}
\mathbb E_{A,B}\left[\operatorname{tr}(ApBq)\operatorname{tr}(ArB^{-1}s)\right]
&=\tfrac12\mathbb E_B\operatorname{tr}(pBqs^{-1}Br^{-1})\\
&=-\tfrac14\operatorname{tr}(r^{-1}psq^{-1}).
\end{aligned}
$$

The trace on the right is exactly that of the middle square. Its Haar second moment is one. Each filling therefore contributes $-2^{-n}/4$ before the Wilson factors. Both have the same sign. Including the weight gives

$$
 2\,(\beta/2)^{n+1}\,2^{-n}\,(-1/4)
   =-2^{-2n-2}\beta^{n+1}.
$$

The partition function is one at zero. Analyticity of the finite integral and the separate area bound finish the box proof.

## 5. Locality and uniformity

First clamp each coordinate of a larger box to the construction box. This is a cubical chain map over $\mathbf F_2$ sending collapsed cells to zero. It fixes the loops and cannot raise area. At equality no selected face can collapse. Any selected face outside the box must then lie entirely at an outlying constant coordinate. The collection in that coordinate plane has no boundary, because a face crossing to the next plane would collapse and the loop edges are inside. Removing this nonempty collection contradicts minimality. Thus no other joint minima occur in a larger free box.

For a uniform assertion put $k=n+1$. Integrate first over all links in the construction box enlarged by $k+2$ lattice steps in each direction, intersecting with the available box if necessary. Fix every other link. Only finitely many plaquettes touch the integrated links, with count bounded in terms of $m$ alone. The conditional density is the Wilson density for that finite sum, as required also in the infinite-volume Gibbs definition.

At degrees at most $k$, a component of selected odd faces meeting a loop edge cannot reach the artificial boundary. Each new face along a chain of shared edges extends the component by at most one lattice step. Parity on the integrated links therefore forces the union of these components to be an ordinary filling. Components not meeting a loop and repeated factors cannot lower the minimum. At joint degree $k$ the two fillings just proved exhaust the possibilities and use only integrated links. The coefficient is independent of the exterior. The same argument gives the separate lower bounds on the orders of the two means.

The conditional exponential has a uniformly bounded exponent for $|\beta|\le1$ at fixed $m$, and its normalizer is uniformly bounded away from zero. The conditional Taylor remainders are therefore uniform. Average the three moments separately over the exterior, which may itself depend on $\beta$, and only then subtract the product of the means. No differentiability of that exterior law is required.

## 6. Reproduction and scope

`wilson.py` enumerates every transverse cube edge mask and face mask. It retains the least cost and multiplicity for each incoming boundary, then verifies the two explicit minimizers. A second calculation contracts fundamental indices on all their edges using Kronecker and alternating tensors. This independently checks the reduction to the three traces in §4. At $m=2$ the individual minima and counts are $(9,5)$ and $(8,1)$. The joint result is $(15,2)$ and each full Haar integral equals $-1/65536$. The script also checks $m=3,4,5,10,25$. Those finite runs support the all-length proof above.

The witnesses are distinct loops. Reflection positivity constrains a quadratic form and allows negative off-diagonal entries. This calculation gives no sign claim at the continuum limit. The repository's [formal finite-group example](https://github.com/edwinboston1-svg/III/blob/beb73b709b5385f133e6d0223728818fc8977e0a/LEAN/aperanton/Aperanton/NonAbelian4DRefuter.lean#L867-L883) uses a different law and is not a formalization of this argument.

Related work matters for priority. A [public manuscript on non-Abelian Griffiths inequalities](https://airr.science/papers/ARR-2026-1F8QB3DZFZ8HEVF9/) also describes the quaternionic sign on nonorientable surfaces and a Wilson loop versus a plaquette. I have not audited its proof or established priority for any version of the claim. The result established here is the explicit two-loop construction and calculation above.
