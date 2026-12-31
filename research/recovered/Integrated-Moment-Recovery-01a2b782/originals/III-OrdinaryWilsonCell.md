# The ordinary Wilson cell and curvature products at physical radii

27 December 2026. This note uses the notation and the proved paper estimates of [Projected Wilson heads](III-WilsonProjectedHeads.md), called **P** below. No continuum approximation or change of the underlying Wilson law is made. The Wilson estimates are mathematical arguments on paper. The Lean checks are specified in §8.


## Reading guide

* For the exact source overlap and the enlarged polynomial window see §§1–5. In particular (2) is an unconditional bound on the actual ordinary projections.
* For the calculation at $r$ comparable with $1/a_m$ see §§6.2–6.4. Equation (15b) controls long axial transports including the change of frame. Equations (15g)–(15k) compute the contacts before estimating anything. Equation (15m) gives the remaining two weighted nonlinear products for the scalar cell.
* For the open condition see (19) in §7.1. It is enough to test one exterior layer at dyadic radii. The estimates in this note still leave an interval between the proved polynomial window and the beginning of (15b), as well as the two products in (15m) at the physical radius. The old wired heads and general growing row multipliers have separate costs.


## 1. Which radius and which observable

The [local curvature paper](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/DOCS/III-WILSON-LOCAL-CURVATURE-AND-PHYSICAL-TRANSFER-01A2B687.md), §§1, 3 and 9, Theorems 1 and 3, has exactly the ordinary 24-face cell $C_x$ and the ordinary ball and annulus conditionals. Denote its auxiliary large parameter by $L_0$ to avoid confusing it with the radius being tested. It requires even $N\ge40L_0$, $\beta\ge L_0^7$ and a threshold $L_0\ge L_p$ for each fixed order. Its (66) for integer $p\ge2$ gives
$$
 \|\beta(Q_r-P) C_x\|_p+\|\beta\mathcal A_r C_x\|_p
 \le C p\, r^{-4},\qquad 1\le r\le L_0^{3/4}/\log L_0.
$$
Here $\mathcal A_r=r^{-1}\sum_{j=0}^{r-1}(Q_{r+j}-P)$. Thus the largest window obtained this way on the schedule is of order $\beta^{3/28}/\log\beta$. The pair law in (34) and the annulus estimate in (66) are different conclusions. The exterior test in (72) is a sufficient condition for the higher products. The paper proves its capped version only. The [moving-collar estimate](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/III_WilsonCube_TheMovingCollarAndTheCostOfOnePotential_20261227_23797073A7F5.md) in (A1)–(A2) concerns second moments and a different window. Its $3/20$ is not the power in (66).

Root numbers here are the import positions at fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2. Root 2908, line 1329, asks for the bundle in [2565](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D.lean), lines 483–491. The annulus part of **H2** is [2489](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D.lean), lines 228–244. The same moment display occurs in 2371. It asks for $C_{\rm ann}\ge1$, $0<\delta_{\rm uv}\le1$ before $k$, and for each integer $k\ge2$ an exceptional prefactor and a level onset after which **all** $1\le r\le\delta_{\rm uv}/(16a_m)$ satisfy
$$
 P|\mathcal A_r C_0|^k
 \le (4 C_{\rm ann})^k k!\,r^{-4k}
        +C_{\rm span}(k)e^{-\kappa_{\rm BanachUV}r}. \tag{1}
$$
The carrier constant is four. The cell is the average of 24 half-traces, as can also be checked by summing the 16 corners and six planes in 1943, lines 128–155. Each positive face occurs four times. The upper endpoint of (1) is $\exp(\Theta(\beta))$. H2 also has other clauses. The joint tower input of 2571 is separate and has a different order of quantifiers. A test of a single order of (1) does not deliver that joint bound.

Even the **existing** (66) gives a larger window for the unmultiplied (1) than for the sharp normalized law. Indeed $\mathcal A_{r_0}C$ projects to $(Q_r-P)C$ whenever $r\ge2r_0$, by nesting. Use $r_0$ of order $\beta^{3/28}/\log\beta$ inside (66), and use (66) itself at smaller radii (or choose $r_0$ half the window). The extra $1/\beta$ in its norm bound permits $r$ up to a constant times $\beta^{1/4}r_0$, of order $\beta^{5/14}/\log\beta$, for (1) alone. This calculation uses $k^k\le e^k k!$. It gives no decay beyond the cap for the normalized law.

## 2. A larger window and a decomposition at the physical radius

For any pair of planes at a common base put $C_{ij,kl}=8\operatorname{Im} P_{ij}\cdot\operatorname{Im}P_{kl}$, before centering. For $O=C_x$ or any of these products I obtain, on the actual schedule, for every $q\ge1$ and every radius in (1),
$$
 \|(Q_r-P)O\|_q+\|\mathcal A_r O\|_q
 \le C\min\left\{1,\ \frac{q}{\beta r^4}
      +\left(\frac q\beta\right)^2(1+\log_+(\beta/q))^2\right\}. \tag{2}
$$
Use the center $x$ of the observable for the balls. The numerical constants and geometric onset are independent of $r,q$. Thus for every fixed $k$ the sharp upper estimate $\|\beta\mathcal A_r O\|_k\le C k r^{-4}$ holds eventually through $r\le\beta^{1/4}/\log\beta$. The unscaled H2 moment inequality (1) holds eventually through
$$
                r\le\frac{\sqrt\beta}{\log\beta}. \tag{3}
$$
Indeed the ratio of the second term in (2) to $k r^{-4}$ at (3) is $O(k/\log^2\beta)$ for fixed $k$. Increase one common $C_{\rm ann}$ using $k^k\le e^k k!$. The exceptional prefactor is zero here. These are upper bounds only. The second term in (2) does not decay as $r$ increases at fixed $\beta$.

There is also a decomposition **at every physical radius**, for $r$ larger than a numerical constant. In the conditional expectation one may replace $O$ by the sum of a product term $Y_r(O)$ and an explicit interaction $I_r(O)$ in §6. The former has the bound $Cq/(\beta r^4)$ on the entire range of (1). The latter starts in cubic order in deviations of links from identity, apart from terms multiplied by $\beta^{-1}$ and constants. At physical radius §6.2 also controls the full terminal frame change at unmultiplied power four, or five for the heads. For the cell §6.3 absorbs all direct contacts. Section 6.4 then eliminates the quartic remainder. The two projected Wilson products in (15m) still lack the decay required in (1).

## 3. A smooth curvature component with the four-dimensional gain

Use an axial tree as in P, rooted at the base under consideration, with the normal to the chosen plane first. Write $F$ for that plane in this frame. For a weight $w$ of support within distance $Cs$, $|w|\le Cs^{-4}$, suppose along the normal direction its first difference is bounded by $Cs^{-5}$ except on a bounded number of slices with bound $Cs^{-4}$. No transverse smoothness is needed. Set $B_s=\sum w F$. Write $t=\sqrt{q/\beta}$ and take it below a sufficiently small numerical threshold. For dyadic $1\le s\le t^{-1/2}$ we prove
$$
 \|B_s\|_u\le C t\{s^{-2}+t(1+\log s)\},\qquad 1\le u\le 8q. \tag{4}
$$
Only numerical multiples of $q$ will be used. Taking larger fixed multiples in P merely changes the cut-budget constant and the small threshold. In particular the straight-line budget here is $O(t^2 s^3)$, which tends to zero even with fixed support enlargements.

**The paired term at arbitrary radius.** Relabel the normal as time and write $n$ for a slice. For each spatial base $y$ let $g_{n,y}$ be the tree path from the origin to $(n,y)$, the temporal segment first. Put $L_{n,e}$ and $B_{n,e}$ for the lower and aligned upper spatial links of P §3, and $p_{n,e}=B_{n,e} L_{n,e}^{-1}$. Let $F^-_{n,y}$ be the imaginary face rotated by $g_{n,y}$. Define $F^+_{n,y}$ by replacing just the spatial segment of this word with its aligned upper copy. The common temporal prefix stays in place. Define the vector
$$
 Y(w)=\tfrac12\sum_{n,y}\{w(n,y) F^-_{n,y}+w(n+1,y)F^+_{n,y}\}.
$$
For each fixed coordinate this is $-1/4$ times the insertion in [1862](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/SimultaneousElectricCurrentBoundsOnThePeriodicWilsonLattice4D.lean), lines 180–207, 284–295. In fact choose $h_e=g_{n,y}^{-1}h_0$ with $h_0$ rotating the diagonal pure axis to that coordinate. Then the lower component is $-2$ times that coordinate of $F^-$. The upper axis is obtained by multiplying $h$ from the next slice by the temporal link at $y$, which gives exactly $F^+$ since the temporal prefix at $n+1$ equals the prefix at $n$ times the temporal link at the anchor. Take zero weights for the other spatial directions.

Use **Preserves**, not just the earlier-link sufficient condition. On the slice first enumerate the oriented underlying tree edges in increasing depth away from the root, then the nontree links. A forward tree edge moves by left multiplication depending only on earlier links and the frozen temporal data. For a backwards tree edge with positive variable $U_e$, $g_{\mathrm{base}}=g_{\mathrm{parent}}U_e^{-1}$. Thus the motion of $U_e$ becomes right multiplication by an earlier-data rotation. On nontree links it is left multiplication by a tree-dependent rotation. These triangular maps preserve product Haar by successive integration from last to first. A finite chart tree suffices, leaving all other links fixed by the chosen motion or extending the tree over the slice. Use fixed directions elsewhere if needed. The frames are continuous. The construction applies to coefficients of either sign.

Use 1862, lines 382–387, 522–524. For $j=\lfloor\log_2 N\rfloor$ choose the smallest nonnegative integers $k,b$ with $2^k\ge768\beta$ and $2^b\ge8(j+1)$. Eventually $2^{k+b}\le N$ since $\beta=O(j+1)$ on the schedule. This checks the hypotheses directly without assuming a particular coefficient in $\beta\le j+1$. The factor in the Laplace bound is at most $e$. Since $\sum w^2\le Cs^{-4}$, Chernoff in both signs gives
$$
 P(|Y(w)|>x)\le 6e\exp(-c\beta s^4 x^2),\qquad
 \|Y(w)\|_u\le C\sqrt{u/\beta}\,s^{-2}. \tag{5}
$$
For the norm integrate at even order $2\lceil u/2\rceil$ and use the factorial inequality. These bounds hold at **any** chart size fitting the torus and do not require $s\le t^{-1/2}$. This step controls the paired observable of 1863. The one-sided average requires the following correction.

**Returning to a single slice frame.** With $\tau w(n,y)=w(n+1,y)$ the exact difference is
$$
 B_s-Y(w)=\tfrac12\sum (w-\tau w)F^-
                  +\tfrac12\sum(\tau w)(F^--F^+). \tag{6}
$$
The first sum has norm at most $Ct s^{-5/2}$. Here is the single-slice version of P (10) as improved in P §3. An arbitrary array bounded by $Cs^{-4}$ on a single slice of diameter $Cs$ has norm at most $Ct s^{-5/2}$ in the axial frame. Use the nested words there in a cube of side comparable with $s$. The bound before conversion to tree frames is $Ct s^{3/2}s^{-4}$. The conversion at child side $h$ costs at most
$Cs^3 h^{-3}(h\sqrt s\,t)t s^{-4}h^{3/2}$.
The dyadic sum fits since $ts^2\le1$. Fixed enlargements of a cube can be covered by a bounded number of cubes. Use this on the exceptional slices, and the same estimate times $s^{-1}$ on the other $O(s)$ slices. The same reasoning without the first difference gives $Ct s^{-3/2}$ for arbitrary box weights, a bound we also use below.

For the second sum compare the three successive straight spatial runs. On either side of the origin split a run of length $d$ into decreasing dyadic segments given by the binary digits of $d$, walking outwards. Telescope the change from one spatial word to the other at each segment, keeping the earlier prefix lower and the later suffix upper. At fixed slice, direction, sign and dyadic length $h$, fix the two other endpoint coordinates. Endpoints using a given segment share the entire prefix through that segment and range over at most $h$ values of the moving coordinate. Indeed their lengths have the same digits through the $h$ bit. There are $O(s^3/h)$ such groups per slice, since the start of a segment is a multiple of $2h$ from the origin along its run.

For each segment the norm of the difference of the two rotation matrices in $L^{2u}$ is at most $C\sqrt h\,t$. For a positive run write $B_e=p_e L_e$ and move all lower links to the right. This gives an ordered product of conjugates of the $p_e$ by the preceding lower segments. For a negative step use $B_e^{-1}=L_e^{-1}p_e^{-1}$ and include that lower step in the word. The linear imaginary sum has norm $C\sqrt h\,t$ by P (6) with squared budget $Ch^3$. The product remainder and real parts have norm $Ch^2t^2$ by P (5) and the double telescoping of P (9). This fits since $h^{3/2}t$ is bounded. Rotation changes by at most twice the quaternion distance.

Crucially the rotation difference acts on an entire vector sum at the segment end. Its terms are the crossing imaginary faces with upper suffix transports of length $Cs$ and weights bounded by $Cs^{-4}$. The $L^{2u}$ norm of this sum is at most $Cs^{-4}\sqrt h\,t$ by upper/lower exchange in P §3 and P (6), with squared budget $Ch s^2$ after normalization by the actual weight norm. All endpoints in a group have the same cut, and common rotations drop out of the vector norm. Hölder now costs $Cs^{-4}ht^2$ per group. There are $O(s^4/h)$ groups over all slices at this length. Summing over lengths proves (4). This argument uses no decorrelation of the segment and the suffix.

In particular (4) also holds after restricting the weights to the endpoints whose tree paths use a specified edge in a specified orientation. A temporal edge imposes an interval condition in $n$, and a spatial edge fixes $n$. Both add only boundedly many jumps. For a fixed edge the prefix at that edge, including the inverse step if applicable, is common to all paths using it.

## 4. Smoothing a product under the ordinary Wilson conditional

Take $r$ larger than a fixed constant and $t$ small. Choose the largest dyadic $L$ below
$$
 c\min\{r,\,[t(1+\log(1/t))]^{-1/2}\}
$$
for a small fixed $c>0$. The omitted bounded radii and larger $t$ in (2) follow from P (5), contraction and boundedness. All translates of stencils, cubes and paths used below fit strictly inside the free ball, including their unit neighbors. The numerical constant $c$ is chosen after the support constants. In particular, for $1\le s\le L$, (4) gives $\|B_s\|_u\le Ct s^{-2}$ for its stated weights and edge restrictions. Each plane uses its **own** normal-first axial tree based at the same point $x$. Use the kernels of P (11) and put
$$
        D_s=(P_s F_i)(x)\cdot(P_s F_j)(x)
$$
where $i,j$ index planes. The product at $s=1$ is the unscaled dot product in the original frame. The terminal norm is at most $Ct^2 L^{-4}$. Telescope $D_s-D_{2s}$ changing one slot at a time. Call its companion $B_s$ even if the companion kernel has radius $2s$. By P (11)–(13) each change has the form
$$
 \sum_z\lambda_z K_z\cdot B_s+\sum_e\lambda_e J_e\cdot B_s,
 \qquad \sum|\lambda|\le Cs,\qquad \sup|\lambda|\le Cs^{-3}. \tag{7}
$$
The coefficients here and below are the entries of $dH_s,d^*H_s$ with the appropriate component signs, with bounded multiplicity. A $K$ is $dF$ or $d^*F-J$ in the changed tree. We bound the projection $\mathcal D=Q_r-P$, allowing any larger free ball throughout.

**Contacts between two different trees.** By P (12) the $J$ part of (7) becomes the projection of
$$
 (2\beta)^{-1}\sum_e\lambda_e
 \left(\sum_{a} a\cdot D_{e,a} B_s-3\sum_f w_f b_{fe}\right). \tag{8}
$$
The subtraction is deterministic. In this formula $a$ runs over the three color axes, $w_f$ is the companion weight, and $b_{fe}$ is signed boundary incidence in its plane. The derivative uses the changed tree. A direct incidence gives a diagonal error at most $Cs^3t^2$ in $L^q$ before weighting. To see this, in either original axial gauge, any other path to the same endpoint of length $O(s)$ differs from its tree path in $L^{4q}$ by $Cs^{3/2}t$, by summing P (9) for its links. In the direct insertion $\operatorname{Im}(H_1 a H_2)$ in P (14) the two relative transports therefore obey this same bound. Its diagonal change is quadratic by the real-part identity and $a\cdot(v\times a)=0$. There are at most six incident faces at weight $Cs^{-4}$. This gives a total at most $Ct^4$ after the coefficient sum and $\beta^{-1}\le t^2$.

A frame derivative on a companion face is a commutator with a transported $\pm a$. The transport differs from identity by $Cs^{3/2}t$ in $L^{2q}$ by the same path argument. Its value at identity has zero diagonal, so the error per face costs $Cs^{3/2}t^2$. Count the uses of a link before bounding the sum. For the companion paths $\gamma_f$,
$$
 \sum_e|\lambda_e|\sum_{f:e\in\gamma_f}|w_f|
 \le Cs^{-3}\sum_f|w_f|\,|\gamma_f|\le Cs^{-2}.
$$
This contribution to (8) costs $Ct^4s^{-1/2}$. This proves a bound $Ct^4$ for the whole contact at one scale.

**Refining the nonlinear term.** In P (13) we may write
$$
 K_z=\sum_{\rm strips}\sum_{p\in{\rm strip}} c_p F_p\times F_l+K'_z,
 \qquad |c_p|\le C,\qquad
 \|K'_z\|_{2q}\le Cs(1+\log s)t^3 . \tag{9}
$$
There are boundedly many straight strips of length $Cs$ or less with bounded multiplicities, allowing singletons. Each $l$ is fixed for its strip. Indeed the two sources of the quadratic terms are the products of faces of a unit cube and the linearized conjugations of a face by boundedly many gauge links. In the latter each link uses the straight strips of P (9). To improve that expansion, split a strip product recursively in halves. At a node of length $h$ the additional error beyond its two children is the product of the two child deviations from identity. Each has norm $C\sqrt h\,t$ by the substrip bound of P (9), so the cost is $Cht^2$ by Hölder. Summing each generation and including the leaf real parts gives $Cs(1+\log s)t^2$. Combining a bounded number of strips costs another $Cst^2$. Multiplying by the adjacent face gives (9), since the other terms of the conjugation error are bounded by the square of the link deviation times the face. The products from the unit cube satisfy the same bound by P (5), (9) and the finite expansion in P (13). The contribution of $K'_z$ to (7) thus costs $Ct^4(1+\log s)$.

## 5. The cubic terms, with the length of the strip accounted for

For each strip in (9) and $\mathcal P=Q_r$ or $P$ we claim
$$
 \sum_{p\in{\rm strip}}\|\mathcal P[(F_p\times F_l)\cdot B_s]\|_q
 \le C s\,s^{-2}\{t^3 L^{-3}+t^4(1+\log L)\}. \tag{10}
$$
The factor $s$ counts the strip only once. It is important here that the face $l$ is fixed.

Smooth the two sharp slots at the same dyadic scales from 1 through $L$ as in P (15). For each one use a **new** axial tree rooted at its own face base, precomposed with the path to this base in the original changed tree. This gives exactly its original vector at scale one. A common rotation preserves norms, so the terminal product costs $Ct^3L^{-3}s^{-2}$ per $p$ by the arbitrary-weight estimate after (6). For each step from $h$ to $2h$ change the two slots successively. The other moving slot, denoted $B'_h$, has norm at most $Ct h^{-3/2}$ including for deterministic weight restrictions. Each changed slot has coefficients of total size $Ch$ and individual size $Ch^{-3}$. Its $K$ in its **local** gauge costs $C\sqrt h\,t^2$ by P (13), so the nonlinear contribution costs at most $Ct^4s^{-2}$ per $p,h$.

Here are the derivative details of the $J$ contribution. The path to the differentiated base $e$ is a word $G$ consisting of the old anchor path and the new local path. It can use $e$ twice. The generator in the fixed left frame is $\operatorname{Ad}_{G^{-1}}a$. It has Haar divergence bounded by a numerical constant, since expansion into three fixed left directions differentiates at most two occurrences of $e$ in each coefficient, each at bounded cost. The action derivative is still $-2a\cdot J_e$ with the local current rotated by the anchor. In (12) add $(\operatorname{div} D_{e,a})H$ to the derivative of the test. This costs at most
$Ct^2 h(t h^{-3/2})(t s^{-2})$
per $p,h$ including the coefficients. There is no differentiation of any exterior data.

The test is the alternating determinant with slots $a,B'_h,B_s$ in the appropriate order. On the companion frames, differentiation gives commutators with signed subset averages. For each tree occurrence the prefix through the edge is common on the subset, so its axis is common, even when random. Differentiating a separate anchor acts on the whole sum. The resulting bounds are $Ct h^{-3/2}$ and $Ct s^{-2}$, by the unrestricted subset bound and the temporal restriction in (4), respectively. These give the same cost as the divergence. Direct incidences at identity vanish because the determinant then has two equal axes. We bound their errors separately.

* On $B'_h$ there are at most six incident faces, at weight $Ch^{-4}$. Incidence requires the two sharp bases to be within $Ch$, which happens for at most $Ch$ values of $p$ on the strip, also when it is the slot at $l$ that changes. In the original changed gauge both old anchor paths are identity. The two local paths and the short incidence paths have length $O(h)$ in a region of radius $C(s+h)$. Thus the relative insertion error costs $Ct h\sqrt{s+h}$ by P (9) and telescoping. Including $Ch$ for the coefficients, $Ct s^{-2}$ for the remaining slot and $Ct^2$ for the inverse coupling, the total over these $p$ is bounded by
$$
       Ct^4 s^{-2}h^{-1}\sqrt{s+h}\le Ct^4 s^{-2}s .
$$

* On $B_s$ use both full paths in the original changed gauge, giving error $Ct(s+h)^{3/2}$ times $Cs^{-4}$. An incidence sees only $C\min(s,h)^4$ possible links from the intersection of the supports. Thus the coefficient sum is at most $Ch\min(1,(s/h)^4)$. The cost per $p,h$ is at most
$$
       Ct^4 h^{-1/2}s^{-4}(s+h)^{3/2}\min(1,(s/h)^4)
       \le Ct^4s^{-2},
$$
by splitting at $h=s$.

All the moment bounds in these products use Hölder at fixed multiples of $q$. A path-distance bound is used for a product of unit quaternions by telescoping, without any pointwise small-field assumption. Summing the dyadic steps proves (10).

Apply (10) in (7) by subtraction, so $s$ from the strip and $s$ from the coefficient sum cancel $s^{-2}$. With (8) and (9) the resulting bound for the projection of the product is
$$
 C\{t^2 L^{-4}+t^3 L^{-3}(1+\log L)+t^4(1+\log L)^2\}.
$$
The middle term fits the first since $tL(1+\log L)$ is bounded. The choice of $L$ proves (2) for the products. All repeated, reversed and degenerate orientations are included by skew symmetry.

For the half-trace use the exact identity
$$
 \tfrac12\chi(P_f)=1-\tfrac12|F_f|^2-\tfrac18 D_f^2,
 \qquad D_f=2-\chi(P_f).
$$
The last term costs $Ct^4$ by P (5). The 24 bases are at bounded offsets, so their entire constructions fit by decreasing $c$ and handling bounded radii separately. Average the 24 results. All these estimates apply to each $Q_{r+j}-P$ with the original scale choice. Minkowski gives (2) for the annulus. This proves (3) without any exceptional events.

## 6. What the calculation pays at the physical radius

We now do the calculation **without the cutoff in $t$**. Take $S$ the largest dyadic at most $c r$, $r$ larger than a numerical constant. Keep the same fixed $S$ for the projections at all radii from $r$ to $2r-1$. All geometric arguments for compact supports and free-link integration still hold. No estimate for a long unpaired strip from P (6) will be used.

**Removing the normal shift.** For the terminal kernel $w=P_S$ about the selected face base, put $T=(I-\tau)/2$ in the chosen normal direction and
$$
 w^\sharp=\sum_{i=0}^5 T^i w,\qquad
 V=Y(w^\sharp)+\sum T^6 w\,F^-,\qquad
 M=\tfrac12\sum(\tau w^\sharp)(F^--F^+).
$$
Then $B_S=V+M$ exactly, by $(I-T)\sum_{i=0}^5 T^i=I-T^6$. In P (11) the first kernel estimate works up through six differences, since $4+6<12$ in the Fourier integral. Hence $\|T^6 w\|_1\le CS^{-6}$ in counting measure. The correction has deterministic norm at most $CS^{-6}$ and random $L^q$ norm at most $CS^{-6}\sqrt{q/\beta}$ by P (5). The terminal weight and its sharp version have squared sums at most $CS^{-4}$. By (5),
$$
             \|V\|_q\le C\sqrt{q/\beta}\, r^{-2} \qquad(q\ge1). \tag{11}
$$
The remaining $M$ starts at second order, since the difference of the two rotations vanishes at identity and the imaginary face does too.

For a dot product $O=F_i(x)\cdot F_j(x)$ use the following two actual functions on the original Wilson space.
$$
 \begin{split}
 Y_r(O)&=V_i\cdot V_j,\\
 I_r(O)&= M_i\cdot B_{S,j}+V_i\cdot M_j\\
       &\quad+\sum_{s<S}\sum_{\text{two changes in (7)}}
        \left\{\sum_z\lambda_z K_z\cdot B_s
        +\frac1{2\beta}\sum_e\lambda_e
         \left(\sum_a a\cdot D_{e,a} B_s-3\sum_f w_f b_{fe}\right)\right\}.
 \end{split} \tag{12}
$$
Use dyadic scales, and the weights and derivatives of the particular change. Extend linearly, assigning constants zero, and assign the half-trace remainder $-D_f^2/8$ entirely to $I_r$. For every $\rho\ge r$ with the same center,
$$
 (Q_\rho-P)O=(Q_\rho-P)[Y_r(O)+I_r(O)],\qquad
 \|Y_r(O)\|_q\le C q/(\beta r^4). \tag{13}
$$
This is the exact telescope with free-link integration by parts, followed by Hölder in (11). In (12) the powers of order three or higher at fixed lattice size follow from (9)'s algebraic expansion, or directly from the Bianchi and transport identities. The contact carrying $\beta^{-1}$ has zero constant and linear terms after the trace subtraction, by (8). This order statement gives no bound on the coefficients as $r$ grows.

**A joint physical estimate with a common base.** There is extra information in (5) before taking moments. Let the $n$ insertions be the ordinary products or the cell, on the separated tuple of P §1 with $r=R$. Then for numerical $c_*,C_*>0$,
$$
 P\exp\left(c_*\beta r^4\sum_{i=1}^n
               |\mathcal A_r Y_r(O_i)|\right)\le e^{C_* n}. \tag{14}
$$
This includes arbitrary choices of the $n$ radii instead of annular averaging. It also applies to a fixed finite menu of shifted and centered linear combinations with bounded coefficient sum, after adjusting constants. The onset only needs the chart, torus and $\beta\le r^8$ requirements, in particular it is independent of the number of admissible disjoint charts.

To prove it, put one selected vector $Y_i=Y(w_i^\sharp)$ in each chart with a common ordered plane and coordinate convention. For every deterministic vector array $z_i\in\mathbb R^3$,
$$
       P\exp\big(\sqrt\beta\,r^2\sum_i z_i\cdot Y_i\big)
                 \le e\exp(C_0\sum_i|z_i|^2). \tag{15}
$$
In the frame of each chart choose its constant rotation to give axis $z_i/|z_i|$, with arbitrary choice at zero. Use the scalar weight $-\sqrt\beta\, r^2 |z_i| w_i^\sharp/4$ in the root-1862 insertion. On each slice the disjoint spatial chart trees form a forest. The depth enumeration from §3 and then the remaining links still give product Haar preservation. Temporal prefixes are frozen data. There is room for the extra adjacent slices, and charts on the same slice are spatially disjoint by separation. The squared weights add, so one application of the Laplace inequality gives (15), with $C_0=(14+16\|I_2\|_{\rm F})\sup_i r^4\sum |w_i^\sharp|^2/16$ or any common upper bound, by 1862, line 239. There is only one surcharge here.

Integrate (15) at $z_i=\sqrt{2\eta}\,G_i$ against independent standard three-dimensional Gaussian **test vectors**. By completing the square, for $0<4C_0\eta\le1/2$ this gives
$$
 P\exp(\eta\beta r^4\sum |Y_i|^2)
 \le e(1-4C_0\eta)^{-3n/2}.
$$
The Wilson vectors have not been assumed independent. The deterministic correction to each vector has squared cost at most $C\beta r^{-8}\le C$, so one may substitute $V_i$ at half the rate. Split the finitely many planes, positions within a cell and legs of each product into a fixed number of groups, using Hölder at that **fixed** number. Use $2|v\cdot v'|\le|v|^2+|v'|^2$. This proves the exponential estimate before projection. Centering costs at most the same factor again by Jensen. Each local product is supported strictly inside its ball. By the disjoint-ball conditional factorization of P §1, the individual conditionals equal those on the common exterior. Apply conditional Jensen there and Jensen over the choices of radii. This proves (14), with the empty tuple interpreted separately.

In particular all signs are covered at once. For $0\le H\le1$ of mass $b>0$, Jensen for $H\,dP/b$ and (14) give
$$
 |P[H\sum_i\epsilon_i\mathcal A_r Y_r(O_i)]|
 \le \frac{b}{c_*\beta r^4}(C_* n+\log(1/b)).
$$
No exceptional set is removed. Multipliers bounded by a fixed constant times $\beta$ are allowed at scale $r^4$ by shrinking the rate. For both mixed electric–magnetic differences, apply P (20) to (13) with the reflected balls pulled back as well. Bounded shifts of a face center and the shift of a reflected time-link base cost only the fixed support margin. Indeed all differentiated links are still free, and (15) is invariant under a **common** reflection of the configuration. Group the two orientations by Cauchy–Schwarz. This pays the indicated part of both differences at order four. This termwise comparison loses the extra power in the old order-five test. The next calculation retains the difference.

### 6.1 Paying the fifth power for the smooth part of F112 and F123

One can do better on the actual difference than bounding its two summands at scale four. Choose the electric tree normal to axis 0 and the magnetic tree normal to axis $k$ of $kl$. Both are rooted at $x$. Even in the latter tree the path to $x+\hat0$ is just its one time link. Therefore **before any projection**,
$$
 E_h=8 F_{0j}(x)\cdot\partial_0 F_{kl}(x)
$$
in these two frames with the forward difference in the second frame. Use (7) and (12) with this same $\partial_0$ throughout on that slot. On a changed slot it differentiates the kernel $H_s$ one additional time. On a companion it replaces its weights by a difference of translates, with exactly the same contact subtraction using these weights. Call the resulting interaction $I_r^{(5)}(h)$, including the factor eight. No new integration formula is required.

In the terminal magnetic slot use the construction preceding (11) with $w$ the **difference** of the two translates of $P_S$. The normal shift $\tau$ is in direction $k$, distinct from this time difference. The bounds become
$$
 \sum |w^\sharp|^2\le C S^{-6},\qquad
 \sum |T^6 w|\le C S^{-7}.
$$
Indeed the order-seven Fourier integral is still convergent after rescaling, since $4+7<12$. Thus the $L^q$ cost of the resulting vector $V_{\partial}$ is $C\sqrt{q/\beta}\,r^{-3}$. Its deterministic correction has squared cost $C\beta r^{-8}$ when scaled by $\sqrt\beta r^3$. Write $Y_r^{(5)}(h)=8 V_{0j}\cdot V_{\partial}$. Then exactly
$$
 \mathcal A_r E_h=\mathcal A_r Y_r^{(5)}(h)+\mathcal A_r I_r^{(5)}(h).
$$
Use the argument of (15) with the factor $r^3$ in place of $r^2$ on the differentiated vectors. Its squared-weight price is still numerical. Applying the two Gaussian tests separately and combining their square bounds by Cauchy–Schwarz proves
$$
 P\exp\left(c_*\beta r^5\sum_i
     |\mathcal A_r Y_r^{(5)}(h_i)|\right)\le \exp(C_* n). \tag{15a}
$$
Both index patterns, reversals and zeros are covered, and by finite grouping this holds jointly with the $r^4$ terms in (14) at their own scales. The same rare-probe bound holds with $r^5$ in place of $r^4$. This proves a fifth-power bound only for the displayed part. The remaining interaction contains the two frame mismatches, the nonlinear Wilson equations and the subtracted derivative contacts, now with the difference kernel where specified. Its projected fifth-power estimate is open.


### 6.2 The full terminal frame change at large radius

There is a further estimate from the Wilson link integrals. At the unmultiplied powers $r^4$ and $r^5$ the terminal mismatches in (12) and §6.1 can also be removed from the remaining test at physical radius. This argument needs the paths of the chosen tree, including in the ordinary curvature problem. Its tree order can be arbitrary. In particular the same tree may be used for every plane, as will be needed in §6.3.

Here is the vector estimate. Use disjoint charts as in (14) with a fixed plane and tree order. Let $s$ be large, $s\ge\beta^4$, $\beta\ge2$, with free chart margins as above, and use arbitrary deterministic weights supported at distance at most $C s$ and bounded by $C s^{-4}$. Write
$$
          B_i=\sum_y w_i(y)\operatorname{Ad}_{g_{i,y}}\operatorname{Im}P_f(y)
$$
in chart $i$, where $g_{i,y}$ is its original axial path. Then for some numerical $\eta>0,A<\infty$,
$$
             P\exp\left(\eta s^4\sum_i|B_i|^2\right)\le A^n. \tag{15b}
$$
The fixed support constants are allowed in $\eta,A$. No smallness of the link deviations in the tree gauge at distance $s$ is required.

**Conditional rotation along a line.** Select positive links parallel to one axis, with no plaquette meeting two selected links. Given all other links, the selected links are independent and each has density proportional to
$\exp(2\beta\,v\cdot U)$ on the unit quaternion sphere, with $|v|\le6$. Indeed the six incident positive faces are linear in $U$ or $U^{-1}$, and each scalar part is a real linear form of norm one. This is the original Wilson conditional, including the normalization. For either sign of a step,
$$
       \|\mathbb E[\operatorname{Ad}_{U^{\pm1}}\mid\text{other links}]\|_{\rm op}
                 \le 1-c_0/\beta . \tag{15c}
$$
To see this rotate the density center to 1 by multiplication, which adds only a fixed orthogonal factor. The scalar coordinate $u$ then has density proportional to $e^{\lambda u}\sqrt{1-u^2}$ on $[-1,1]$, $\lambda=2\beta|v|$. Conjugation symmetry makes the mean rotation scalar with coefficient $(4\mathbb E u^2-1)/3$ by its trace. This is at least $-1/3$. For $0\le\lambda\le1$ comparison with Haar gives $\mathbb E(1-u^2)\ge c$. For $\lambda\ge1$, put $x=1-u$. The denominator after removing $e^\lambda$ is at most $\sqrt2\int_0^\infty e^{-\lambda x}x^{1/2}dx=C\lambda^{-3/2}$. On $1/(2\lambda)\le x\le1/\lambda$, $1-u^2=x(2-x)\ge x$, so the numerator for $\mathbb E(1-u^2)$ is at least $c\lambda^{-5/2}$. This proves (15c) also for inverse links by transposition. It applies uniformly under every frozen field.

**Decomposition by the last long coordinate.** Number coordinates in tree order from 1 through 4 and use signed chart coordinates about the root. Take $H=\lceil C_3\beta\log s\rceil$ with $C_3$ large enough that $(1-c_0/\beta)^{H/2-2}\le s^{-10}$. For $s$ sufficiently large, $H<s$. Assign each endpoint to its last coordinate $j$ of absolute value at least $H$. The central box where none qualifies costs at most $Cs^{-4}H^4$ deterministically, at most $Cs^{-2}$ in the stated range. Split each $j$ by sign and by the parity classes of the $j-1$ earlier coordinates. When $j=4$ split once more by the parity of the last base coordinate. The number of classes is fixed.

For a fixed class, freeze everything except the $j$-directed runs from 0 outwards in that sign, one per earlier-coordinate tuple, with all later coordinates zero. Include one extra step at the far end. For $j=4$ select only links whose **positive base coordinate** has parity opposite to the endpoints in the class. This leaves at least half the path steps up to rounding, and freezes every face at the endpoints even when the plane contains the last direction. Collinear distinct parallel links never share a plaquette. Different selected lines are separated by at least two transversely, and chart neighborhoods have a margin. Thus (15c) and the product conditional apply to the entire class in all charts. The prefix before the run and suffix after it use no selected direction. A face at an endpoint can meet a selected link only on its own run, and then at its terminal step or the immediately following step. Indeed any other parallel edge of that face differs transversely by a unit, and distinct selected lines cannot have these earlier coordinates. For $j=4$ no face in the sum uses this direction at all.

For clarity, on each ray group summands by the last selected step needed to read them. Each is a product of independent rotations along its prefix, interleaved with fixed rotations, applied to a vector depending on at most the last two selected steps and frozen data. For a run of length $d$ there are at least $d/2-2$ independent rotations before this last dependence. Distinct signed coordinates grouped at a common last step have bounded multiplicity along each ray. The norm of its conditional expectation is at most $s^{-10}$ times the bound for the vector by (15c). In particular the conditional mean of one class in one chart has norm at most $Cs^{-10}$. This estimate uses the distance from the start of the run, even if the support does not begin at that start.

**Fluctuations of the rays.** Split a ray into blocks of $\lceil\beta\rceil$ selected steps and expose blocks successively from the start, completing one ray before going to the next. Let $a_d$ bound the sum of absolute weighted vector norms grouped at last step $d$, using only frozen data. Write $A_b$ for its sum on block $b$. For a scalar coordinate or a unit scalar projection the difference of consecutive conditional means on revealing block $b$ has modulus bounded by
$$
       C\sum_{v\ge b}\exp[-c(v-b)] A_v .
$$
Earlier terms are unchanged. Terms in blocks $b,b+1$ cost at most twice their size. For later blocks take the conditional expectation over intervening independent rotations, omitting at most two steps at the terminal end. By (15c) the product of their mean matrices has norm at most $C e^{-c(v-b)}$, both before and after the reveal. Terms on other rays have unchanged expectations. Squaring these bounds and summing costs at most $C\sum_b A_b^2\le C\beta\sum_d a_d^2$, by weighted Cauchy–Schwarz and the geometric sum, also summed over rays.

For a centered increment bounded by $D$ in absolute value, the chord between $\pm D$ bounds its conditional exponential at rate $u$ by $\cosh(uD)\le e^{u^2 D^2/2}$. The last inequality follows from the series. Iteration, conditional on the frozen data, proves a scalar Laplace estimate at squared cost $C\beta\sum a_d^2$. In chart $i$ tested against a vector $z_i$, multiply this cost by $|z_i|^2$. Costs add over the charts.

For $j<4$, at most $C H^{4-j}$ endpoints contribute to one last step and there are at most $Cs^j$ such steps. Thus
$$
       \beta\sum_{\rm rays,d} a_d^2
       \le C\beta s^{j-8} H^{2(4-j)}\le C s^{-4}.
$$
For the second inequality use $\beta(H^2/s)^{4-j}\le C$ when $s\ge\beta^4$, since $\beta^3(\log s)^2/s$ is bounded there. For $j=4$ take $a_d$ to be the sum of $|w_i(y)|\,|\operatorname{Im}P_f(y)|$ over the boundedly many contributions at a step, zero otherwise. These are frozen. The same price follows on the event
$$
       G_i=\left\{\sum_{y\ {\rm in\ the\ support}}D_{f(y)}
                            \le C_4 s^4/\beta\right\}
$$
since $|\operatorname{Im}P|^2\le D_f$. Take a support without multiplicity. Here one needs a small distinction between classes. For the conditional bound use only the roughness sum of the endpoints in the current class, which is frozen. The full good event implies that bound since all defects are nonnegative. One can enlarge to this class event before taking the conditional expectation. The full support is used in the probability estimate below. For every subtuple $J$, P (5) on the union of the disjoint supports gives
$$
                P\Big(\bigcap_{i\in J}G_i^c\Big)
                      \le e^{-c_4 s^4 |J|} . \tag{15d}
$$
Explicitly if each support has at most $C_5s^4$ faces, take $C_4/48>C_5(8+6\log50)/6+1$ and $c_4=1$.

For any subtuple of good charts first test a class at vectors $s^2 z_i$. The small conditional mean contributes at most $C\sum_i(1+|z_i|^2)$ to the log price. The centered costs give the same bound. For $j=4$ integrate on the indicated good event, and for earlier coordinates discard that event after taking the nonnegative exponential. The Gaussian test of (15) therefore bounds the joint exponential of $\eta s^4$ times the sum of squared class norms on the good event by $A_0^n$. Combine the fixed number of classes by $|\sum_{b=1}^d x_b|^2\le d\sum_b|x_b|^2$ and Hölder, decreasing $\eta$. This handles the central box as well.

Finally partition by the exact set $J$ of bad charts. Each vector has a deterministic bound $C_6$ by absolute summation. On the complement of $J$ use the good-subtuple estimate at twice the rate, and on $J$ use (15d) by Cauchy–Schwarz. The total for this set is bounded by
$A_1^n\exp[(\eta C_6^2-c_4/2)s^4|J|]$
at a sufficiently small rate. Sum over the at most $2^n$ choices. This proves (15b) **on the whole space**.

**Application to the exact projection.** Take $s=S\asymp r$ in (12), requiring $S\ge\beta^4$, automatic at a fixed physical separation eventually. In §6.1 apply (15b) to $S$ times the differenced weights, still bounded by $CS^{-4}$. Let $T_r(O)$ be the original terminal product $D_S$ with all factors of the observable, including the differentiated slot for a head. For the cell use $-\tfrac12$ times the average of the terminal squares, leaving the half-trace remainder separate. By (15b), $2|x\cdot y|\le |x|^2+|y|^2$, finite grouping and the conditional Jensen argument of (14),
$$
 P\exp\left(c\sum_i r^{p_i}|\mathcal A_r T_r(O_i)|\right)
            \le A_2^n,\quad
 p_i=4\ \text{for cell or product},\qquad p_i=5\ \text{for a head}. \tag{15e}
$$
This pays the **full terminal term**, including the two frame changes. It also pays the terminal differences $T_r-Y_r$ by (14), (15a) and Cauchy–Schwarz. The factor $\beta$ of (14) has been lost in this last argument. One must keep the mismatches for coefficients growing like $\beta$ unless another estimate is supplied. The bound (15e) does not use Hölder over a growing number of sites. Its constants precede the tuple and its radius onset is uniform for all $S\ge\beta^4$ with the stated support margins.

It follows that for bounded coefficients on this large-radius interval one can replace $I_r$ by
$$
    J_r^{\rm rem}(O)=I_r(O)-(T_r(O)-Y_r(O)) \tag{15f}
$$
in every remaining test below, with the analogous definition using the superscript five. Explicitly only the dyadic sum in (12) and, for the cell, the quartic half-trace remainder remain. For a cell square the two trees are identical. The entire frame-derivative part of (8) then vanishes because its commutator is perpendicular to the differentiating axis. There are still the direct contact terms and the nonlinear $K$ terms. This last observation does not delete the transports within $K$.

### 6.3 Removing the derivative contacts on the ordinary block

Use the same axial tree for all planes at a fixed base $x$ in this construction. There is an exact alternative to (12) in which the two final smoothings have disjoint supports. Write $h_f=\chi(P_f)/2$ and work first at $x=0$ with positive planes.

Let $G$ be the Fourier inverse on $\mathbb Z^4$ of $\lambda^{-1}$ for the multiplier in P (11). Choose a smooth radial cutoff $\xi$ equal to one up through radius 1 and zero beyond 2 in Euclidean norm. Put
$$
     H_b(y)=\xi(y/b)G(y),\qquad \phi_b=\delta_0-\Delta H_b .
$$
These symbols are local to this construction. The scalar Green function is well defined since $|\theta|^{-2}$ is integrable at zero in four dimensions, and $\Delta G=\delta_0$. For any fixed difference order $j$,
$|\nabla^j G(y)|\le C_j(1+|y|)^{-2-j}$.
Here are details of the Fourier estimate. Split a smooth neighborhood of zero into dyadic frequency annuli of size $v$ by differences of successive rescalings of a smooth cutoff. On each, derivatives of order $a$ of the differenced multiplier including the cutoff are $O_a(v^{j-2-a})$ by the product rule, $\lambda\asymp v^2$ and the sine factors of the differences. Integration by parts $M$ times along a largest coordinate of $y$, or absolute integration, bounds the inverse transform there by $C_M v^{j+2}(1+v|y|)^{-M}$. Sum with $M>j+2$. Away from zero use smooth periodic integration by parts. Thus $\phi_b$ is supported at distances in $[b-1,2b+1]$, sums to one and has size $Cb^{-4}$ and first differences $Cb^{-5}$. For these last two bounds apply the discrete product rule on the transition region, including the two neighboring layers. Elsewhere $\Delta G=\delta_0$ or the cutoff vanishes. Also $|\nabla H_b(y)|\le C(1+|y|)^{-3}$.

Use the counting pairing of forms over positive components, leaving the color vector uncontracted. Write $e_i$ for plane $i$ and define
$$
 \begin{split}
 B_{i,b}&=\langle\phi_b e_i,F\rangle,\qquad
 L_{i,b}=d^*(H_b e_i),\\
 N_{i,b}&=\langle d(H_b e_i),dF\rangle
              +\langle L_{i,b}, d^*F-J\rangle .
 \end{split}
$$
This defines the nonlinear term using the **exact** Bianchi and Wilson deviations in P (13), including all transports. The identity
$$
             F_i(0)=B_{i,b}+N_{i,b}+\langle L_{i,b},J\rangle
$$
is just $\Delta=dd^*+d^*d$ and summation by parts. Choose $b$ of order a small fixed fraction of $r$ and $a_0=\lfloor b/8\rfloor$, both large. For any two planes set
$$
 \begin{split}
 T_{ij}&=B_{i,b}\cdot B_{j,a_0},\\
 U_{ij}&=N_{i,b}\cdot F_j(0)+B_{i,b}\cdot N_{j,a_0},\\
 d_{ij}&=\langle d^*(H_b e_i),d^*(\delta_0 e_j)\rangle .
 \end{split}
$$
For $\mathcal D=Q_\rho-P$, $\rho\ge r$,
$$
 \mathcal D[F_i(0)\cdot F_j(0)]
 =\mathcal D[T_{ij}+U_{ij}]
         +\frac{3d_{ij}}{2\beta}\mathcal D h_j(0). \tag{15g}
$$
Indeed first change slot $i$ with $j$ sharp, then change $j$ on the term with the smoothed $i$. In P (12) every derivative of a tree frame gives a commutator with $\pm a$, hence zero when dotted with $a$. In the second change the differentiated edges lie within $2a_0+1$ of the root and cannot meet a face of the outer shell. In the first change the frame at the sharp base is identity. On the two edges of the face with that base, a direct insertion is $\pm aP$ or $\pm Pa$. On the opposite edges the path to the link base is exactly the single tree step from the sharp base, so the inserted generator moves to the beginning or the end of the face word with the same incidence sign. Each diagonal reading is $b_{fe}\operatorname{Re} P_f$ in quaternion notation. Summing the three axes and contracting against $L_{i,b}$ gives (15g). In particular there is no bound by path length in this contact.

By signed permutation symmetry of the scalar Green function, for $i=(u,v)$,
$$
        d_{ii}=\sum_{l\in\{u,v\}}\big(2H_b(0)-H_b(\hat l)-H_b(-\hat l)\big)
                 =\tfrac12\Delta H_b(0)=\tfrac12 .
$$
The first equality follows by taking the two backward differences in $d^*$ and pairing against the same differences of the point mass. All $d_{ij}$ are bounded constants, independent of large $b$ since only finitely many values next to 0 occur. The identity $|F_i|^2=2-2h_i-D_i^2/4$ now gives the exact formula
$$
 \boxed{\displaystyle
 \mathcal D h_i(0)=
   -\frac{1}{2+3/(4\beta)}\,
       \mathcal D\left[T_{ii}+U_{ii}+D_i^2/4\right].} \tag{15h}
$$
Thus the direct contact is absorbed, with a positive denominator. Substitution back into (15g) handles every ordinary curvature product, including disjoint planes. The factor eight in the raw fields is applied after this calculation. Shifting to the finitely many cell bases costs only the fixed support margin. The same identities hold after averaging the radii with the same kernels.

If $a_0\ge\beta^4$ then (15b) and conditional Jensen give the joint bound (15e) for $T_{ij}$ with $p_i=4$, since both lengths are comparable with $r$. For the cell let $\operatorname{av}_{24}$ denote the actual 24-face average with the individual trees translated to the face bases. At these radii an equivalent residual in (17) or (19) is just
$$
              \mathcal U_r=\operatorname{av}_{24}
                            \big(U_{ii}+D_i^2/4\big). \tag{15i}
$$
Indeed multiply (15h) by its uniformly bounded denominator, average and use the terminal $L^p$ estimate $Cp r^{-4}$ from (15e) in either direction. The tail of the exponential gives that norm with the same constant for every $p\ge1$. Equivalently one may expand the term $N_{i,b}$ in (15i) as the weighted sum of the two exact defects above. The remaining quantities in this version are their **combined projected products** and the quartic face term, with cancellations allowed. A separate bound on the absolute values of the defects before projection is unnecessary. For smaller radii in (16) the original interaction (12) can still be used. For coefficients larger than a fixed constant the use of (15e) here would lose that multiplier.

There is also a useful exact check for the original heads. Choose time first in the common tree and subtract the sharp companion at 0 from the one at $\hat0$. On the latter face the tree to each opposite link base is the time step followed by the spatial step. Thus the same diagonal calculation is valid. Take the difference of the inner shell translates for the second change and keep the outer shell fixed. The contact becomes
$$
   \frac{3}{2\beta}\mathcal D
        \left[d_{ij}(\hat0)h_j(\hat0)-d_{ij}(0)h_j(0)\right],
 \quad d_{ij}(y)=\langle L_{i,b},d^*(\delta_y e_j)\rangle .
$$
These are the contacts for the dot product before the factor eight. For F123 both coefficients vanish by disjoint planes. For F112 with $i=01,j=12$ the shared link direction is 1. The two incidence factors are a forward difference in direction 0 on the first boundary and a negative forward difference in direction 2 on the second. Explicitly
$$
 d_{01,12}(y)=H_b(y-\hat0)-H_b(y)-H_b(y+\hat2-\hat0)+H_b(y+\hat2).
$$
In particular $d_{01,12}(\hat0)=-d_{01,12}(0)$ by reflection symmetry. The coefficient at zero equals $-\int (1-\cos\theta_0)(1-\cos\theta_2)\lambda(\theta)^{-1}\,d\theta/(2\pi)^4<0$ by the Green formula and evenness in each coordinate. Thus the term is proportional to a **sum** of neighboring half-traces and gives no derivative gain. The terminal product with the difference of translates has the joint $r^5$ estimate by (15b). The contact and nonlinear terms must be tested together for F112. Nothing in this calculation excludes cancellation or proves a lower bound for the full head.


### 6.4 Eliminating the quartic term as well

For H2 one can leave **only the two nonlinear Wilson terms**, with explicit scalar weights. The second weight matters because inserting the first one in the inner integration by parts produces another contact.

Put $\lambda=4\beta$, $w(u)=\sqrt{1-u^2}$, and define the following deterministic numbers and functions on the trace interval:
$$
 \begin{split}
 c_\lambda&=\frac{\int_{-1}^1 u w(u)e^{\lambda u}\,du}
                   {\int_{-1}^1 w(u)e^{\lambda u}\,du},\\
 g(u)&=\lambda\,\frac{\int_{-1}^{u}(v-c_\lambda)w(v)e^{\lambda v}\,dv}
                       {(1-u^2)^{3/2}e^{\lambda u}},\\
 k(u)&=\lambda\int_{-1}^u e^{-\lambda(u-v)}g(v)\,dv .
 \end{split}
$$
Here $k(u)$ is a function, distinct from a moment order. These are auxiliary scalar integrals solving differential equations. No law for a Wilson plaquette is being assumed. The functions extend smoothly to the endpoints. At $-1$ substitute $v=-1+(1+u)y$ in the numerator. At $1$ use the negative of the integral from $u$ to $1$, possible by the choice of $c_\lambda$, and substitute $v=1-(1-u)y$. In each case the singular power cancels and all remaining derivatives on the fixed interval are locally bounded by constants times $\sqrt y$ for each fixed $\lambda$. Direct differentiation gives
$$
 (1-u^2)(g+g'/\lambda)-3u g/\lambda=u-c_\lambda,
                  \qquad k+k'/\lambda=g. \tag{15j}
$$

Use $h=h_i(0)$ and $F=F_i(0)$ for a single plane. The direct derivative of $h$ at an incident edge is $-b_{fe}\,a\cdot F$ as seen from the same short paths used in (15g). With test $F g(h)$, the outer current contraction in the first Hodge identity therefore equals, **inside** $Q_\rho$ or $P$,
$$
       \lambda^{-1}\{3h g(h)-(1-h^2)g'(h)\},
$$
by $d_{ii}=1/2$. Move these terms to the left and use (15j), obtaining the projection of $h$ as the projection of $(B_{i,b}+N_{i,b})\cdot F g(h)$. In a second use of the Hodge identity, take the inner slot and test against $B_{i,b} k(h)$. As before, its direct outer-shell incidence vanishes and the derivative of the outer frame has zero trace. The only contact remaining is $-B_{i,b}\cdot F k'(h)/\lambda$. Move this to the left and use the second equation of (15j). The result is the exact identity
$$
 \boxed{\displaystyle
 \mathcal D h=\mathcal D\left[k(h)T_{ii}
      + g(h) N_{i,b}\cdot F + k(h) B_{i,b}\cdot N_{i,a_0}\right].} \tag{15k}
$$
Every use of $\mathcal D$ here works first for the conditional and the full integral separately, with $c_\lambda$ canceled on subtraction. This identity is valid at every radius with the shell margins. It does not require an asymptotic expansion in the coupling.

**Cost of the weights.** Uniformly for $\lambda\ge 2$,
$$
 |g(u)|+|k(u)|\le C\lambda,\qquad
 \sup_{u\ge0}(|g(u)|+|k(u)|)\le C . \tag{15l}
$$
First $1-c_\lambda\le C/\lambda$, by the substitution $x=1-u$ as in (15c), bounding the numerator by $C\int_0^\infty x^{3/2}e^{-\lambda x}dx$ and the denominator below on $[1/(2\lambda),1/\lambda]$. For $u\le0$, the numerator integral of $g$ without its prefactor is bounded by
$2w(u)e^{\lambda u}\min(1+u,1/\lambda)$
because $w$ increases there. Thus $|g(u)|\le C\min(\lambda,1/(1+u))$. For $0\le u\le1-1/\lambda$ put $d=1-u$, $z=u-v$. The absolute integrand divided by $e^{\lambda u}$ is bounded by $C(d+z)^{3/2}e^{-\lambda z}$ because $d\ge1/\lambda$. Integrating costs at most $Cd^{3/2}/\lambda$. For $d<1/\lambda$ use the opposite integral from $u$ to 1, where $|v-c_\lambda|\le C/\lambda$ and $e^{\lambda(v-u)}\le e$, giving the same bound. This proves both bounds for $g$, also a uniform one for $u\ge-1/2$. The positive convolution defining $k$ has mass at most one. For $u\ge0$ the contribution from $v<-1/2$ is at most $C\lambda e^{-\lambda/2}$. This proves (15l).

For any fixed integer $p\ge2$ the $L^{2p}$ norms of both weights are at most a common numerical $C$ eventually. Indeed $h<0$ implies $D_f>2$, of probability at most $\exp((8+6\log50)/6-\beta/24)$ by P (5). The contribution of $(C\lambda)^{2p}$ there vanishes for each fixed order. For $a_0\ge\beta^4$ the terminal norm of $k(h)T_{ii}$ in $L^p$ is therefore at most $Cp r^{-4}$, by Hölder and (15b). The constant is independent of $p$, the onset is after $p$ and uniform in the radii.

Even for the joint test there is no need to discard these tails. By (15l), $|g(h)|+|k(h)|\le C(1+\beta D_f)$ everywhere. P (5) pays the exponential of the sum of their absolute values at a common small rate for distinct faces. For a fixed finite list per chart use bounded multiplicity and the disjoint charts. Together with (15b) this yields
$$
      P\exp\left(c\sum_i(r^4|k(h_i)T_{ii}|)^{1/2}\right)\le A_3^n
$$
by $2\sqrt{xy}\le x+y$ and Cauchy–Schwarz. Here the subscript on a term denotes its chart and chosen plane. This estimate survives centering, projection and annulus averaging by the conditional tail integration in P §5 with degree two. Explicitly, first subtract a constant whose scaled modulus is bounded by the one-slot second moment of the root. For the projected slot, the square root of its scaled modulus is bounded by the conditional $L^2$ norm of the root. That norm is at most the log conditional exponential moment plus $\sqrt{2}$ by integrating the conditional tail. The conditional moments multiply inside the common exterior because the input functions are supported on the disjoint interiors. Apply the same bound to the independent choices of radii for the annulus. This also handles bounded linear combinations by the fixed grouping argument of P §5. Thus the two nonlinear products suffice in this form for bounded-coefficient ordinary rows, with a freely chosen degree at least two.

In particular for the scalar moment test, at every $r$ with $a_0\ge\beta^4$ the final residual can be taken to be
$$
 \boxed{\displaystyle
      \mathcal V_r=\operatorname{av}_{24}
       \{g(h_i)N_{i,b}\cdot F_i(0)+k(h_i)B_{i,b}\cdot N_{i,a_0}\}.} \tag{15m}
$$
The origin means the particular face base. As in (15i) the shell radii are fixed multiples up to integer rounding of the tested radius. This version uses **no** quartic remainder, moving-frame mismatch at the terminal radius, or derivative contact. The transports within $N$ are retained. For a general bounded-coefficient product in (15g) substitute (15k) for its single half-trace. What is still needed is decay after projection of the exact nonlinear combinations. For instance the outer $N$ has a gradient weight of order $(1+|y|)^{-3}$, and the second factor there is a sharp face. Estimating by absolute summation before projecting would cost a factor of order $r$ from this kernel.


## 7. A remaining physical estimate for the ordinary tower

For the scalar large-radius test one may substitute (15m) for $I_r(C_0)$ when $a_0\ge\beta^4$, and use (12) elsewhere, where $a_0=\lfloor b/8\rfloor$ in §6.3. In that convention the terminal norm cost in the larger range is $Cp r^{-4}$ at each fixed order eventually, without a factor $1/\beta$. The proof below first uses the original (12) on the whole interval and then the equivalence from (15k).

For the cell alone, (1) is equivalent, allowing a change of the common factorial constant, to the same test on $\mathcal A_r I_r(C_0)$ just for
$$
         \sqrt\beta/\log\beta < r\le \delta_{\rm uv}/(16a_m). \tag{16}
$$
Indeed (3) pays the lower interval, and by (13) the omitted term has $k$th moment at most $(Ck/\beta)^k r^{-4k}$ throughout. Apply $|x+y|^k\le 2^{k-1}(|x|^k+|y|^k)$ in either direction and $k^k\le e^k k!$. The exceptional rate is unchanged and its prefactor may be multiplied by $2^{k-1}$. All onsets remain after $k$, uniform in radius. In particular, a sufficient estimate on (16), without an exceptional event, is
$$
 \sup_{\substack{H\ {\rm exterior\ to\ the\ }r{\rm\ ball}\\
           \|H\|_{k/(k-1)}\le1}}
 |P[(H-PH)I_r(C_0)]|\le C k r^{-4}. \tag{17}
$$
By duality this is the single-ball norm, and one may project it again onto any larger exterior. To check duality directly use the sign of the projected variable times its $(k-1)$st absolute power and normalize in the dual norm, treating zero separately.

For the finite ordinary curvature block with coefficients $O(\beta)$, (14) also allows exactly the same replacement of the joint annulus clause by one for the projected interactions (12). For example at any common integral degree $D\ge1$ use $x^{1/D}\le1+x$ on the piece controlled by (14) and subadditivity of the root. On the good event of the other piece apply Cauchy–Schwarz, enlarging the scale constants by $2^D$ and by the reciprocal rate as needed. This works in either direction by (13), retaining the same exceptional event. For the two wired heads the same equivalence uses (15a), $I_r^{(5)}$ and the original power five. It combines with other channels by P §5, and applies only at the stated coefficient size. Higher polynomial multipliers need a separate price check.

### 7.1 A single boundary layer and the rare probes already paid

In fact (17) is necessary as well, with a new absolute factor on the constant. For $r$ in (16) let $r_0=\lfloor r/2\rfloor$. Then $(Q_r-P)C_0=Q_r\mathcal A_{r_0}C_0$. For fixed $k$ the exponential term of (1) at $r_0$ is at most $r_0^{-4k}$ eventually, uniformly on (16), since the minimum $r_0$ tends to infinity. Take the $k$th root, use $r_0\ge r/3$, project, and subtract (13). This gives (17). No exceptional prefactor has to be uniform in $k$ here.

One can restrict to a smaller class of tests. Use **only dyadic $r$** in (16). Take the shell of exterior links whose bases have sup distance $r+1$ from the center. Each action plaquette meeting the ball uses only interior links and links in this shell, since its link bases differ by at most one in sup distance. Hence $Q_r C_0$ is a function of this shell alone. By gauge invariance of $C_0$, invariance of Haar under fixed vertex transformations and cancellation of exterior factors, this function is gauge invariant. One may take the ratio of the actual continuous integrals as a version everywhere.

Fix a graph on the positive faces made entirely of shell links, joining two when their base distances are at most two. Its maximum degree is bounded by $\Delta=6\cdot 5^4$. For a connected subset $D$ of these faces impose the roughness test
$$
        \sum_{f\in D} D_f\le 48(\log\beta)|D|/\beta
        \qquad\text{whenever } |D|\ge \lceil\log r\rceil .
$$
Call the simultaneous event $G_r$. Its complement has probability at most
$$
 C r^3 \sum_{j\ge\lceil\log r\rceil}
       \left(\Delta^2 e^{(8+6\log50)/6}/\beta\right)^j. \tag{18}
$$
Indeed there are $O(r^3)$ possible first faces. A spanning tree walked in both directions from one such face enumerates a connected set of $j$ vertices in $2(j-1)$ steps, so the number per initial face is bounded by $\Delta^{2(j-1)}$. Apply P (5) and exponential Markov to each set. For each fixed $p$ this is at most $r^{-4p}$ eventually, uniformly on (16). The event concerns only exterior faces. It says nothing about local gauge compatibility on a rough patch. Replacing the length cutoff by $r$ gives an $O(e^{-r})$ bound, useful for simultaneous tower events by a union bound. The shorter cutoff in (18) is used here only for the fixed-order test.

For each integer $p\ge2$ it now suffices to prove, eventually with $C$ independent of $p$, for all the above dyadic radii and gauge-invariant shell events $B\subseteq G_r$ of mass $b>r^{-4p}$,
$$
 \left|P\big[(1_B-b) I_r(C_0)\big]\right|
            \le C p\,r^{-4} b^{1-1/p}. \tag{19}
$$
This is a necessary test too, by (17). Here is the sufficiency argument including the constants lost to the smaller events. By (13) add back the terminal term at cost at most $2 C_1 p\,r^{-4}b^{1-1/p}/\beta$ by Hölder. For $X=(Q_r-P)C_0$ we have $|X|\le2$. Thus for $b\le r^{-4p}$ the estimate for $|P[1_B X]|$ already holds at price $2r^{-4}b^{1-1/p}$. It also holds on the part of any shell event in $G_r^c$, by (18). Splitting an arbitrary gauge-invariant shell event into its two pieces gives
$$
        |P[1_B X]|\le C_2 p\,r^{-4} b^{1-1/p},
        \qquad C_2=C+2C_1+4
$$
for $\beta\ge1$. In particular use the two shell events $\{\pm X>u\}$ to get
$P(|X|>u)\le 2(C_2 p\,r^{-4}/u)^p$.
For the desired moment take $p=2k$, integrate up to $u_0=C_2 p\,r^{-4}$ with the trivial tail bound and above it with this power. The result is at most $3u_0^k$. For an arbitrary larger radius take the greatest dyadic radius below or equal to it. Use (2) if that radius is outside (16) on the low side. Project to each of the required exteriors, losing at most $2^4$ in norm from the dyadic comparison, then average. This proves (1) with one common factorial constant by $k^k\le e^k k!$, and zero exceptional prefactor. The proof never takes an intersection over infinitely many moment onsets.

Thus at the physical end the tiny-mass events, the long rough clusters just specified and the signed terminal term are all covered by Wilson bounds. The remaining estimate concerns (19) on the indicated shell events of larger mass. Even the ordinary weighted interaction at bounded event mass requires decay in $r$ that the local estimates do not supply.

## 8. Verification boundary

The companion Lean module proves the finite shifted-weight identity (paired_split) at every order and the integrated product step (joint_product) from two square estimates. Its weighted_cell theorem checks the two integrated substitutions in (15k) assuming the contracted Wilson identities and scalar equations. It does not derive those hypotheses. The axial frames, the use of the Wilson Laplace inequality, the conditional estimates and the reductions here are paper proofs.

I have not proved (17) on (16), including the simpler test with (15m) on the interval where it applies. The estimate from §§3–5 for an order-$k$ conditional on this range leaves a term of size $O((k/\beta)^2(1+\log\beta)^2)$, also after subtracting the part paid in (13). This is much larger than $k r^{-4}$ at the endpoint. In particular the decomposition does not establish the full ordinary tower input, the rotation premise or the end theorem.

## 9. Later source comparison

I checked the subsequent six commits through [5a71b633](https://github.com/edwinboston1-svg/III/commit/5a71b6337304359cf8847c13491aab4b11eaa033). The additional imports are 2912 and 2913. The relevant overlap is as follows.

* [Harmonic alignment](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/III_WilsonCube_HarmonicAlignmentAndSignedPathEnergy_20261227_23797073A7F5.md), (1), concerns the same cube prediction at **second order**. Its bound $\beta^2 V_r\lesssim\max(r^{-8},\beta^{-4/3})$ retains the sharp normalized upper power through $r$ of order $\beta^{1/6}$. Its boundary energy and spectral estimates have different conclusions. It does not replace (66) at all fixed orders.
* [Two integrations by parts](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/TwoIntegrationsByPartsForTheWilsonElectricMagneticSite4D.md), (1) and (12), treats the two exact ordinary heads. It gives $C(p/\beta)^{7/4}\log^3(2\beta/p)$ for $2\le p\le\beta$, $4\mid N$, $N\ge100(1+\beta)^2$ and $r\ge1000\lceil(\beta/p)^{1/4}\rceil$. Its §2 uses the same compact Green decomposition as §6.3 here. The two-shell contact formula and the scalar weight equations in this note use a different choice of test. The bound on the heads in P §3 uses the reflected moment inequality instead. None of the displayed marginal powers supplies the missing $r^{-5}$ estimate.
* The [schedule and stress note](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/DOCS/WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md), §7.2, discusses the signed source curvature of JointExcessVarianceHyp. The [stopped rough rows note](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/StoppedRoughRowsAndDivergenceOfTheSignedWilsonScore4D.md) treats the mixed score and its divergence. A bound on a signed insertion under the original Wilson law does not by itself give uniform control of all the tilted covariances.
