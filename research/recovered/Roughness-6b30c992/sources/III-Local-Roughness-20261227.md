# Local roughness in a costed SU(2) ladder

**Paper proof and source audit · 27 December 2026 · III through 615c4ab5cb2ede9106458465a810b7eafc3e7b18**

## 1. Result and quantifiers

Use the fundamental real trace, normalized Haar on each forward link, and one plaquette per base point and pair of axes $\mu<\nu$. Identify SU(2) with the unit quaternions. Write
$$
 f_p(V)=|1-V_{\partial p}|,\qquad
 D_p(V)=2-\operatorname{ReTr} V_{\partial p}=f_p(V)^2,\qquad
 S(V)=\sum_p D_p(V).
$$
The norm in $f$ is quaternionic. The matrix Frobenius norm of $1-V_{\partial p}$ is $\sqrt2 f_p$. The two identities follow by writing the eigenvalues as $e^{\pm i\theta}$. Wilson weight at coupling $\beta$ is proportional to $e^{-\beta S}$. Gauge changes conjugate each holonomy at its base, preserving all three quantities.

**Theorem A.** Fix any deficit $0<d\le4$. On every periodic four-cube, for every plaquette $p$, there is a patch of at most $L=L(d)$ links. Fixed aspect ratio boxes also work with constants allowed to depend on the aspect bound. Arbitrary rectangular tori work when all periods exceed $2R(d)+2$. There exist $t_*>0$ and $v>0$, independent of volume, coupling, ladder depth and fields, with the following property. Set
$$
 F_t(x)=t\,\mathrm{powerCharge}(t,1,x)
       = x\,\mathrm{smoothTransition}(x/t-1),\qquad
 S_t=\sum_p F_t(D_p),\qquad 0<t\le t_* .
$$
Use the cost $\exp(-b S_t)$, $b\ge0$, on **all plaquettes simultaneously**. Thus the coefficient of root 2902's unscaled charge is $\lambda=bt$. For any positive density factor $h$ with log oscillation at most $A$ when only the patch varies, one has
$$
 \boxed{\quad
 {\mathbb P}_{h e^{-b S_t}}(D_p\ge d\mid\text{outside})
 \ \le\ \min\{1,v^{-1}e^{A-bd/4}\}.\quad}                                      \tag{1}
$$
Outside means any fixing leaving the patch free, with the pointwise conditional distribution given by Haar integration. This includes no fixing. The same holds with $S$ in place of $S_t$. Densities below are continuous and strictly positive. For a small box the patch may be the entire box.

Throughout, the patch in a large box is fixed by the base of $p$ before any field is chosen. For the step from finer $U$ to coarser $V$, take $h(V)=K_a(U,V)$, the product of normalized stapled factors or the path averages of root 2876. Then $A=4|a|L$. For every $U$, even a rough one, and any continuous $g\le1$ vanishing off $D_p\ge d$,
$$
 \boxed{\mathrm{ladBack}_j(g)(U)\le
 \epsilon_j=\min\{1,v^{-1}\exp(4|a_j|L-b_jd/4)\}.}                               \tag{2}
$$
For a desired $0<\epsilon<1$ it suffices to choose
$$
 \lambda_j=b_jt\ \ge\ \frac{4t}{d}
 \left(4|a_j|L+\log\frac1{v\epsilon}\right).
$$
A pre-existing cost with patch log oscillation $A_0$ adds $A_0$ inside the parentheses. Plain ladders have $A_0=0$. For $a_j=a_0\kappa_j$, a fixed $b_j=b_0\kappa_j$ with $b_0 d/4>4|a_0|L$ gives an exponential rate. Sections 5–6 give stronger conditional conclusions and their prices. Section 7 gives the complementary full-charge estimate of root 2885 near a clean background, for arbitrary powers.

The order is **target $d$, patch, $t$, coefficients, then volume and fields**. These constants can be extremely large. The proof does not set $d=2t$ in (1), or claim that the roughness radius required after a chart theorem has been applied will equal the input radius here. The event is local. Section 8 shows why neither a whole-box event nor unrestricted extra costs admit this conclusion.

## 2. A local density comparison

Let $I$ be the free patch, $\nu$ its normalized product Haar, and fix everything else. Suppose every $x$ in an event $B$ has a measurable comparison set $A_x$ of $\nu$-mass at least $v$ such that
$W(x)\le C W(y)$ for every $y\in A_x$. Then
$$
 v W(x)\le C\int_{A_x} W\,d\nu\le C\int W\,d\nu .
$$
Integrating over $B$ gives $\mathbb P_W(B)\le C/v$. No joint measurable selection is needed. Integrating the numerator inequality over the other free links proves it under every permitted fixing. If $W=h e^{-bE}$ and $E(y)\le E(x)-s$ there, take $C=e^{A-bs}$. The reference energy can depend on the exterior. Its absolute size disappears.

One useful special case already works without geometric filling. Charge just a selected plaquette, with uncharged background $h$ of patch log oscillation $A$. When one of its links occurs once, varying it makes the holonomy Haar by translation and inversion. For energy $D_p$ take $v=m(\sqrt{d/2})$ and $s=d/2$, where
$$
 m(u)=\frac{\theta-\sin\theta\cos\theta}{\pi},
 \qquad \theta=2\arcsin(u/2),\quad 0\le u\le2 .
$$
Indeed the unit three-sphere has normalized polar density $(2/\pi)\sin^2\theta$, and chord length $2\sin(\theta/2)$. If a side degenerates one can instead free all distinct links of that plaquette and take each within $\sqrt{d/2}/4$ of one. The mass is at least $m(\sqrt{d/2}/4)^4$ by the telescoping product inequality. This also works for a fixed finite sum by freeing the union of the supports. **One may not repeat the single-term argument while silently dropping other, equally scaled, overlapping costs.** Their oscillations would have order $b$ too. We next prove a common comparison for the sum.

## 3. Local energy improvement in four dimensions

This section supplies the geometric input on paper. It uses the boundary filling principle of root 2907 and gives details of the graded construction alluded to in the later recursion note. No unentered Lean draft is assumed.

### 3.1. A cube with prescribed boundary

In dimensions $2,3,4$, a lattice cube of side $l\ge1$ has the following extension property. If boundary plaquette defects are at most $u/l^2$, $0\le u\le U_*$, there is an extension keeping every boundary link and with defects at most $C(U_*)u/l^2$. In dimension two replace the boundary hypothesis by a perimeter holonomy of defect at most $u$. This is precisely the part of `exists_filling` used below.

Here is a proof for clarity. On a box carrying all its links, transport from a corner in fixed coordinate order. Interchanging adjacent distinct steps changes the product by at most the intervening defect, since multiplication on both sides is isometric. Appending an edge to the coordinate path and moving it into its ordered position takes at most $nl$ interchanges in dimension $n$. Thus after gauging, links differ from one by at most $nu/l$. In dimension two gauge the perimeter along a spanning path, leaving only its total product on the last edge. Distribute this product equally over the $4l$ oriented edges by a vertex gauge, possible since the oriented products agree. A shortest logarithm has norm $\le(\pi/2)u$, so the same bound up to a constant holds.

In dimensions three and four apply the box gauge to the bottom face and transport vertically on the side walls. The side vertical links become one. Comparing each horizontal link down a strip of at most $l$ squares gives a bound $C u/l$. Gauge the top face separately. The pointwise quotient of the gauges on the top rim moves by at most $C u/l$ per edge, by the triangle inequality applied to the two transformed versions of that edge. We detail why this quotient extends to the top with bound $C(U_*)u/l$. Its domain is the boundary of a box of dimension at most three. For $0<\xi<1$ subdivide each face into coordinate patches of lattice diameter at most $\xi l/(C'(1+U_*))$, using singletons if that length is below one. There are at most $C''(1+U_*)^2\xi^{-2}$ patches and the image of each lies in a chord ball of radius $\xi$. Balls of radius $2\xi$ have mass at most $C\xi^3$ by the formula for $m$. Choose $\xi$ so the doubled balls do not cover the sphere. Stereographic projection from a missed point is uniformly Lipschitz on the image, with constant depending only on $U_*$. Rim distances along edges are at most three times ambient lattice distance up to a dimension constant. On equal or meeting faces go through their intersection by coordinate moves, and for opposite faces use a side wall, adding at most $2l$ to a distance at least $l$. Extend each projected coordinate by $\inf_z(g(z)+K|x-z|_1)$ with its Lipschitz constant $K$, then invert stereographic projection, whose derivative is bounded. Multiply the top gauge on the left by this extension of the quotient in the matching order. The gauges now agree and all boundary links are $O_{U_*}(u/l)$ from one.

For completeness, let $\alpha$ be this last bound. If $\alpha\ge1/2$ then $l\le 2C(U_*)U_*$ and $u/l^2$ is bounded below by a positive constant depending only on $U_*$, so any filling works. Otherwise take imaginary quaternion logarithms $A_i$ on boundary links. Their norms are $O(\alpha)$ and each boundary additive curl is $O(u/l^2+\alpha^2)$ by expanding each of the two length-two products to first order with uniformly bounded quadratic remainder. For an $i$-edge extend its value by inclusion-exclusion
$$
 \widetilde A_i=\sum_{\varnothing\ne J\subseteq\{1,\ldots,n\}\setminus\{i\}}
 (-1)^{|J|+1}P_J A_i .
$$
$P_J$ pins coordinates in $J$ to endpoints and averages over endpoints with independent linear weights $1-x_j/l,x_j/l$. On a wall transverse to an axis other than $i$, terms paired by including that axis cancel except for the prescribed value. In an $i,j$ curl, sets avoiding both directions give interpolated boundary curls. The remaining differences differentiate a linear weight and cost at most $2\sup |A|/l$ each. Hence the extension is $O(\alpha)$ with curl $O(u/l^2+\alpha^2+\alpha/l)$. Exponentiating, the same two-product expansion gives defects $O_{U_*}(u/l^2)$ since $u^2\le U_*u$. Extend the vertex gauge arbitrarily inside and undo it. This also covers zero defect.

### 3.2. A shell with a sublinear energy price

Let $B_T=[-T,T]^4$ and count a plaquette in a box if it is contained in it. Write $S_T=S(V;B_T)$, $D=S_{8T}-S_T$ for dyadic $T\ge1$. There is a field equal to $V$ off the inner links of $B_{8T}$ (in particular on its boundary), satisfying
$$
 S(V';B_{8T})\le D+C\min(D,D^{3/4}).                                             \tag{3}
$$
Here and below $C$ can increase by an absolute factor. Only some exponent below one is needed.

**Construction.** Translate the centre by a vector $z$ with independent coordinates uniform on $T$ consecutive integers of absolute value $\le T/2$ (use zero for $T=1$). Write $B^z(r)=z+[-r,r]^4$. For dyadic $l\le T$ set $r_l=4T-2l$. For $l<M$ run a mesh of side $l$ in the layer between $r_l$ and $r_{2l}$, based at $z+l\mathbb Z^4$. Its thickness is $2l$. All interfaces are grid planes for both adjacent meshes. Preserve the exterior of $B^z(r_1)$ with its rim. This box contains $B_T$ and lies inside $B_{8T}$. All ordinary layers, including the innermost rim at $r_T=2T$, are disjoint from the interior box $B_T$ with room to spare. Take $M=T$ when $D\le1$. The core then consists of the one cube of side $4T$ with its already filled boundary. For $D>1$ choose $M$ dyadic as specified below and use a final cap of thickness $M$ from $r_M$ down to $r_M-M$ with cubes of side $M$. Inside its inner rim put every link equal to one, including that rim.

**Compatibility and energy accounting.** In an ordinary layer preserve the original links on each mesh edge. On an interface take the finer subdivision. Fill the interface squares and then its three-faces first, using the cube lemma. The outermost rim has unit grid and stays unchanged. On the boundary of a larger cell the already filled pieces are entire faces or their subdivisions. Indeed the layer boundaries are coordinate cube walls aligned with the grid, and a cell intersects such a wall in a union of faces. The coarser mesh edges there are unions of finer edges, so still carry their original links. Fill all other mesh squares, then three-faces, then four-cells, each shared face just once. A face meeting a prefilled wall only in lower dimensions takes its data from those lower faces. Different interfaces do not meet. In the cap take unused mesh edges equal to one, respecting both prescribed rims, and proceed identically. This uses no extension between two fixed boundaries of a punctured core.

For an ordinary grid square $Q$ of side $l$ let $w_Q$ be the defect of its perimeter in the original field. By interchanging successive path steps across the square and then Cauchy–Schwarz,
$$
 w_Q\le\min(2,\sum_{p\subset Q} f_p),\qquad w_Q^2\le l^2\sum_{p\subset Q} D_p .
$$
Use the finer squares on interfaces. In an ordinary four-cell of side $l$ the resulting defects are bounded by $C l^{-2}$ times the maximum $w_Q$ of its ordinary and subdivided boundary squares, including those of its prefilled three-faces. To see this, apply §3.1 first with $U_*=2$ to the squares. For a three-face the bound on its rim gives an input $u$ at most a constant times that maximum, allowing a factor four when the side doubles. Repeat in dimension four. At the small-energy core the side ratio is at most eight, again a fixed factor. There is no iteration of constants through the number of layers because the interfaces were filled directly from original edges. Each four-cell contains at most $C l^4$ plaquettes, and each charged square is used by only boundedly many such cells (at most two adjacent scales, bounded side ratios). The total new energy including the small-energy core is therefore bounded by $C\sum_Q w_Q^2$. For the large-energy cap all missing perimeter defects are bounded by two, and the prefilled rim has defects at most $C/M^2$ by the same construction. Each cap cell thus costs at most a constant. Their number is at most $C(T/M)^3$ by taking the difference of fourth powers of the grid side counts. The untouched exterior costs at most $D$.

**Averaging.** For a fixed elementary plaquette of orientation $i,j$ to occur in a selected square of side $l$, both transverse coordinates must equal the corresponding coordinates of $z$ modulo $l$, of probability $l^{-2}$. Its base must also be at sup distance within $C l$ of $r_l$ from $z$, since the layer has thickness $2l$. Some coordinate must therefore lie in one of two intervals of length $O(l)$ after translation. If transverse, conditional on the residue this permits only $O(1)$ among $T/l$ choices. If longitudinal it permits $O(l)$ among $T$ choices. Union over the four coordinates costs a constant. For a given grid and orientation the elementary plaquette belongs to at most one distinct grid square of that size. Thus its contribution in expectation after multiplication by $l^2$ is at most $C(l/T)D_p$. All squares used for this averaging lie in the outer shell. When $T=1$ the unit rim of the small-energy core obeys the same estimate directly. Summing the geometric series gives at most $C(M/T)D$. For $D>1$ choose the largest dyadic $M\le T D^{-1/4}$, using one if the right side is smaller than one. The cap then costs $O(D^{3/4})$, and so do the ordinary layers, which are empty in the fallback case. Some translation attains at most the mean. This proves (3).

### 3.3. A fixed patch saves a fixed amount

Centre the boxes at the base of $p$. If $D_p\ge d$ and none of the first $n$ replacements can save $d/2$, put $a_i=S_{8^i}-d/2$. Then $a_0\ge d/2$ and (3) implies, with $D_i=a_{i+1}-a_i$,
$$
 a_i\le C\min(D_i,D_i^{3/4}),\qquad
 a_i\le 24(2\cdot8^i+1)^4\le1944\,4096^i.
$$
Only inner links move, so no plaquette outside the replacement box changes. From the first inequality $a_{i+1}\ge(1+1/C)a_i$ and also $a_{i+1}\ge(a_i/C)^{4/3}$. Increase $C$ to at least one. After a bounded number of steps depending on $d$, $a_i/C^4\ge2$. This ratio thereafter grows at least by raising it to power $4/3$ each step, contradicting the displayed exponential upper bound for some finite $n=n(d)$. Choose $R=8^n$. This proves that a replacement saving at least $d/2$ exists within the inner links of $B_R$ for every bad field. No boundary-dependent choice of radius remains in the probability estimate.

For periods $>2R+2$ this argument embeds in the torus. On the remaining cubes use the entire torus and compare with the identity field, saving at least $d$. If $\max N_\mu\le H\min N_\mu$ the same fallback works with $L=4\lceil H(2R+3)\rceil^4$, also bounding the large-box patch. Take $H=1$ on cubes. The proof here makes no uniform assertion for a sequence of arbitrarily long thin tori with one period below the embedding threshold.

## 4. The physical small set and the comparison factor

A directed link in direction $\mu$ is used for each $\nu\ne\mu$ at the base of the link and at that base shifted by $-e_\nu$. Those are the only possibilities, by reading the two parallel sides of a square. Coincidences only reduce the distinct count. Thus at most six plaquette terms per link and at most $P=6L$ affected plaquettes suffice, including the small torus fallback. Repeated appearances inside a single term are still counted in the following four-factor bound.

Hold all other links fixed. Given a bad configuration $x$, let $y_0$ be a Wilson-energy minimizer over the patch, which exists by compactness. By §3, $S(y_0)\le S(x)-d/2$. When each patch link of $y$ is within quaternion distance $u$ of its counterpart in $y_0$, telescoping the four unit factors and using inversion isometry bounds the holonomy difference by $4u$. The map $g\mapsto2-2\operatorname{Re}g$ is 2-Lipschitz. Thus $S(y)\le S(y_0)+8Pu$. Choose
$$
 u=\frac{d}{64P},\qquad v=m(u)^L,\qquad t_*=\frac{d}{16P}.
$$
The patch Haar mass is $m(u)^{|I|}\ge v>0$ by invariance and independence, regardless of the outside, $U$ or the minimizer. On $x\ge0$ one has $x-2t\le F_t(x)\le x$, since the smooth factor is between zero and one and equals one from $2t$ on. Subtract only on the affected terms. Consequently
$$
 S_t(x)-S_t(y)\ge d/2-8Pu-2Pt\ge d/4.
$$
Section 2 proves (1). The count $P$ never multiplies an unbounded number of unaffected terms. In particular, using $t$ times the total number of plaquettes in this line would lose uniformity.

## 5. Both directions of the ladder

Write $T$ for the finest level in this and later sections. In the notation of roots 2840, 2869 and 2876, suppressing the level on the right,
$$
 B_\ell(U,v)=a\sum_\pi w_{\ell\pi}\operatorname{ReTr}(U_\pi^{-1}v),\quad
 k_\ell(U,v)=e^{B_\ell(U,v)}/\int e^{B_\ell(U,w)}dw,\quad K(U,V)=\prod_\ell k_\ell(U,V_\ell).
$$
The weights are nonnegative and sum to one. The paths start and end at the doubled endpoints, so changes of fine gauge act by the corresponding endpoint transformations of $v$. Haar invariance preserves the one-link integrals. This gives the kernel turn law. Continuity, positivity, locality and unit integral follow from finite paths, compactness and the positive denominators. The additional cost $E_j=e^{-b_j S_{t,j}}$ is positive, continuous and invariant. This gives the ladder laws, also by root 2893's §4. With
$$
 M_j(U)=\int K_j(U,Y)E_j(Y)dY,\quad
 L_j(U,V)=K_j(U,V)E_j(V)/M_j(U),
$$
the exact recursion and conditional means are
$$
 W_T\propto e^{-\beta S},\quad
 W_j(V)=E_j(V)\int K_j(U,V) W_{j+1}(U)/M_j(U)\,dU,\quad
 \mathrm{ladBack}_j(g)(U)=\int L_j(U,V)g(V)dV,
$$
$$
 \mathrm{ladStep}_j(H)(V)=
 \frac{\int H(U)K_j(U,V)W_{j+1}(U)/M_j(U)\,dU}
      {\int K_j(U,V)W_{j+1}(U)/M_j(U)\,dU}.
$$
Global constants in $W$ do not matter. Both denominators are positive. In the reverse conditional law $E_j(V)$ cancels but $M_j(U)$ stays.

**Forward and marginal estimates.** For fixed $U$, $|B_\ell|\le2|a|$ and changing a coarse link cancels its normalizer. Thus the ratio of kernels is bounded by $\exp(4|a|L)$ on the patch. This proves (2) with no assumptions on the fine field. The same bound holds for the ratio of the integrals multiplying $E_j$ in $W_j$, by integrating the pointwise inequality against the same positive measure $W_{j+1}/M_j$. Thus (2) holds also for the level-$j$ law given **any outside of the patch**, for $j<T$. At the top it holds with $A=0$, $b_T=\beta\ge0$ and unsmoothed Wilson energy. This deduction uses uniformity at fixed $U$, which an unconditional small mean alone would not imply.

Let $H\ge0$ be continuous on the finest field and let $H_i$ denote its successive blocks. They are nonnegative by the quotient. Fubini with the joint law $W_{j+1}(U)L_j(U,V)$ gives
$$
 \langle gH_j\rangle_j=\langle (\mathrm{ladBack}_jg) H_{j+1}\rangle_{j+1}
 \le \epsilon_j\langle H_{j+1}\rangle_{j+1}
 =\epsilon_j\langle H\rangle_{\rm Wilson}.
$$
The last equality follows by iteration with $g=1$. This is the local replacement for the weighted conclusion of root 2893. The same proof works for bounded measurable tests by positivity and Fubini.

**Reverse and held estimates.** For $1\le i\le T$ condition level $i$ on **any** coarser field $V$ of level $i-1$. The marginal weight $W_i(X)$ acquires the factor $K_{i-1}(X,V)/M_{i-1}(X)$. How many coarse factors read a changed fine link? For a stapled link only the blocks of the two endpoints are read (root 2840, stapledReads). A given fine base lies in one block and that block has at most eight incident coarse links. Thus $J=8$ works. For the full path class a fine base is at distance at most three from the doubled base of a reading coarse link. Dividing coordinates by two with flooring puts its block within two in periodic sup distance, so $J=4\cdot5^4=2500$ works (root 2902, card_readers_le). Hence at most $JL$ factors change.

Cancel the one-link integral factors **before** comparing. Put $B(X,Y)=\sum_\ell B_\ell(X,Y_\ell)$ at step $i-1$. The tilt equals
$$
 \frac{e^{B(X,V)}}{\int e^{B(X,Y)} E_{i-1}(Y)dY}.
$$
Uniformly in $Y$, $|B(X,Y)-B(X',Y)|\le4|a_{i-1}|JL$. The numerator and denominator in the quotient therefore cost at most this much each in log oscillation, regardless of $b_{i-1}$. For any fixing leaving the patch free, (1) gives
$$
 \boxed{\quad \mathrm{ladStep}_{i-1}(\mathbf1_{D_p\ge d})(V)
 \ \le\ e_i:=\min\{1,v^{-1}\exp(A_i-b_i d/4)\},\qquad
 A_i=4L|a_i|\mathbf1_{i<T}+8JL|a_{i-1}| .\quad}                              \tag{4}
$$
Use $a_T=0$, $b_T=\beta$. The same calculation applies with an immediately finer field fixed instead of integrated, since the forward factor then has exactly the same oscillation bound. It does not require any derivative estimate for the inherited weight at rough fields. The price at the top cannot be reduced by changing $b_{T-1}$ via this argument. The result requires free link patches. Freezing selected interior tree links changes the ensemble and can invalidate the comparison.

For example, if $0<\kappa_{i-1}\le\kappa_i$, $a_i=a_0\kappa_i$ below the top, $b_i=b_0\kappa_i$ below the top and $\beta\ge b_{\rm top}\kappa_T$, then (4) gives a single positive rate
$$
 \gamma=\min\{b_0 d/4-(4+8J)L a_0,\ b_{\rm top}d/4-8JL a_0\}
$$
whenever the minimum is positive. For $b_{\rm top}>0$ first choose $0<a_0<b_{\rm top}d/(64JL)$, then $b_0>4((4+8J)L a_0+1)/d$. These choices are independent of depth and volume. This proves existence in a concrete regime. It does not assert this very small $a_0$ is allowed by a separate form recursion. With a top cutoff identically one, the top price is unnecessary for that cutoff. Equation (2) can reach any fixed exponential rate for a prescribed $a_0$ by increasing $b_0$ alone.

## 6. From a local event to several places

Use $p_i$ for the appropriate one-plaquette bound from (2), the Wilson top estimate, or (4), under one fixed law. For a fixed list of $N$ plaquettes the probability of any defect on the list is at most $\min(1,Np_i)$. For bases at mutual sup distance $>2R+2$ on a large cube the simultaneous probability is at most $p_i^N$. Indeed each remaining event reads only held links in the first comparison, so one conditional expectation removes the first indicator at price $p_i$. Iterate the integral inequality. One can enlarge $R$ for the bounded-aspect fallback so a small torus allows at most one separated base. 

In any set of $s$ plaquettes greedily select a separated subset of size at least $\lceil s/B\rceil$, where $B=6(4R+5)^4$ bounds removals per choice. Join plaquettes whose bases have sup distance at most one, a graph of degree at most $D_0=6\cdot3^4$. A connected size-$s$ set containing a specified plaquette has a depth-first traversal of a spanning tree of length $2s-2$. Fix an ordering to choose a traversal. Its visited set recovers the set, so there are at most $D_0^{2s-2}$ choices. Any larger connected cluster contains such a subset. Thus
$$
 \mathbb P(\text{rough cluster at a given plaquette has size at least }s)
 \le \min\{1,D_0^{2s-2}p_i^{\lceil s/B\rceil}\}.
$$
This is an exponential contour tail for $D_0^2 p_i^{1/B}<1$. It needs no independent-plaquette assumption. The fixed-site and separated estimates usually give better constants for the cutoff terms.

## 7. The independent-link argument of root 2885 at its physical parameters

There is a second, sharper estimate for the *same* cost when the fine field has a clean neighborhood. It also works for all nonnegative integer powers $k$ of the charge. We verify its assumptions explicitly, since this method alone cannot be applied at every $U$.

Let $\chi(x)=\mathrm{powerCharge}(t,k,x)$ with $t>0$, and $\lambda=c_0\kappa\ge0$, $a=a_0\kappa>0$. Then $0\le\chi(D)\le Q=(4/t)^k$ on SU(2), it vanishes for $D\le t$, and equals $(D/t)^k$ at $D\ge2t$. Thus each $E_p=e^{-\lambda\chi(D_p)}$ is a measurable local factor in $[\omega,1]$, $\omega=e^{-\lambda Q}$. The mean is exactly the product of the normalized $k_\ell$ laws tilted by these factors and divided by their expectation. This follows directly by product Haar integration, or from root 2885's product-density identity and root 2902's exp_neg_normPotential. For (1)–(4) use $k=1,c_0=b_0t$. One can enlarge $Q$ to root 2902's operator-norm bound if needed.

Set $r=t/40$ (one can take a smaller positive $r$), $\eta=r/[40(1+\|\phi\|)]$ with $\phi=\operatorname{ReTr}$ in the matrix norm of root 2902. Take $A_0$ to be the links based within distance two of the base of $p$. This is threeLinks with all three centres equal. For each base $w$ within $4n+2$ require a gauge in which fine links based within radius eight of its doubled site are within $\eta$ of one in Frobenius norm. Different $w$ may use different gauges. Here is an explicit gauge-invariant sufficient condition on large tori. In the lifted radius-nine cube about each such site require every $D_q\le\eta^2/(2\cdot72^2)$. For periods $>19$ these cubes embed. The coordinate-path gauge of §3.1 uses at most $4\cdot18=72$ swaps per link. Each costs at most $\eta/72$ in Frobenius norm. This proves the condition even for links based at radius eight pointing outwards. Extend gauges arbitrarily off their cubes. On a wrapped small torus local holonomy around short cycles could obstruct that construction. The unconditioned geometric comparison above already handles small cubes.

Let $b_\ell=\sum_\pi w_{\ell\pi}\rho(U_\pi)$, where $\rho$ is the fundamental representation, and
$$
 D_\ell^U(v)=2-\operatorname{ReTr}(b_\ell^*\rho(v)),\qquad
 \mathrm{bad}_\ell=\{v:D_\ell^U(v)\ge r\}.
$$
These are closed sets. The one-link law has density proportional to $e^{-aD_\ell^U(v)}$. For all coarse bases within two of $w$, every path link is based within $4+3\le8$ of the doubled site, by root 2876's path locality. All paths have length at most ten and common endpoints, so telescoping in that gauge puts each transformed average within $10\eta$ of one. Multiplication by a unitary preserves Frobenius norm. Hence $D_\ell^U(v)$ differs from the deficit of the corresponding transformed $v$ by at most $\|\phi\|10\eta\le r/4$. Each plaquette incident to a link based at $w$ uses only these framed links. If its links are good, their transformed deficits are at most $5r/4$. Telescoping and Cauchy–Schwarz give $D_p\le4\sum_{\ell\in\partial p}D(v'_\ell)\le20r\le t$ with multiplicity. The library's weaker $32(5r/4)=40r$ works as well. This verifies CleanUpTo even at the last height.

The Haar set of transformed $v$ with deficit at most $r/4$ has mass $m_0=m(\min(2,\sqrt{r/4}))>0$. Its original link deviation is at most $r/2$. Bounding the bad numerator by $e^{-ar}$ and the denominator below by $m_0e^{-ar/2}$ proves
$$
 \nu_\ell(\mathrm{bad}_\ell)\le m_0^{-1}e^{-ar/2}.
$$
For the incidence hypothesis use the six-term count of §4, relaxed to $a_{\rm inc}=24$ as in the source. Two squares sharing a link have all side bases within sup distance four of one another by two triangle inequalities. Thus take neighbors within four, including self, and $\Delta=4\cdot9^4=26244$. The height $\lfloor(\operatorname{dist}_\infty+1)/4\rfloor$ from the centre is zero on $A_0$ and rises by at most one per neighbor. Up to height $n$ there are at most $4(8n+5)^4$ links, also bounded by the three-ball count $12(8n+5)^4$. In particular $|A_0|\le2500\le7500$.

Set $c=a_0r/8$, $\delta=e^{-c\kappa}$, $m_{\rm height}=1$, $K=\max(1,\lceil24c_0Q/c\rceil)$. Choose $n\ge1$ so
$$
 (1+1/(2K))^{n-1}>12(8n+5)^4.
$$
Such an integer exists since the logarithm of the left side grows linearly. Finally take
$$
 \kappa\ge\max\left\{1,\frac{\log(2/m_0)}{2c},
 \frac{\log6+(\Delta+1)(7500+1)\log2}{c}\right\}.
$$
Then the one-link bound is at most $\delta^2/2$, $\delta^{2K}\le(\omega^2)^{24}$, $2^{\Delta+1}\delta\le1/2$ and, separately,
$$
 3\cdot 2^{(\Delta+1)|A_0|}(2^{\Delta+1}\delta)\le1/2.
$$
The last condition is additional to WallNumbers.small. For the direct proof below, these constants also give $\Delta^2\delta\le1/2$ and $8\delta\le1/2$, since $\Delta^2\le 2^{\Delta+1}$ here. The target plaquette reads the link at its base in its first direction, in $A_0$. All conditions of RareRough.charged_le now hold. For $d\ge2t$ it gives
$$
 \boxed{\qquad\mathbb P(D_p\ge d\mid U)\le2e^{-\lambda(d/t)^k}.\qquad}            \tag{5}
$$
For a general shape replace $(d/t)^k$ by any lower bound for the charge on $[d,4]$. The fields beyond the specified neighborhood are arbitrary.

**Direct proof of the charged comparison.** Delete the target factor, calling the new law $\mu^-$ and partition functions $Z^-,Z$. For a fixed initial link of the plaquette, suppose it is bad. Grow its connected bad set $C_j$ to graph distance $j$ along bad links. For some $j<n$ the bad external neighbor set $B_j$ has size at most $|C_j|/(2K)$, since otherwise the successive sizes grow faster than the volume bound at $n$. Every vertex considered is at height at most $n$. For a fixed candidate $C$ of size $s$ condition on all links off $C$. The number of bad exterior neighbors is now known. When it is $\le s/(2K)$, integrating all-good values on $C$ supplies product probability at least $(1-\delta^2/2)^s$. Every incident factor then equals one except possibly the at most $24|B_j|$ factors reading bad exterior links. Those are at least $\omega$. The all-bad numerator costs at most $(\delta^2/2)^s$ times factors disjoint from $C$, which cancel. Hence the conditional bound for this candidate is at most $\delta^{2s}\omega^{-24s/(2K)}\le\delta^{3s/2}\le\delta^s$. If the exterior count is too large the candidate event is empty. This comparison is valid with the target deleted. Count connected candidates by $\Delta^{2s-2}$ as in §6. The union over the four initial links costs at most $4\delta/(1-\Delta^2\delta)\le1/2$ by the displayed smallness. Thus $Z/Z^-=\mu^-(E_p)\ge1/2$, since the factor is one if all four links are good. On the event it is at most $e^{-\lambda(d/t)^k}$. Dividing proves (5).

**Why the clean hypothesis matters.** Take a large coarse cube. Set a coarse field $Z$ to $-1$ on one link and $1$ elsewhere. Lift it to the fine field that is one inside each block and is $Z_\ell$ on every crossing of face $\ell$. In root 2876's stapledPath the offset has zero component in the axial direction. Both offset paths stay inside their blocks and of the two axial links exactly one crosses. Every stapled path for $\ell$ therefore has value $Z_\ell$. Four preferred values around an incident plaquette give $-1$. For $2t<4$, a neighborhood product of the four preferred values has positive charge throughout. Each uncosted link law concentrates at its preferred value as $a\to\infty$, by the same Haar ball estimate. The union of four sets of vanishing one-link probability cannot meet that entire product. Thus rarity and CleanUpTo cannot both hold uniformly in $U$ here. This is a physical obstruction to invoking root 2885 unconditionally. It does not concern the costed comparison (1).

## 8. Exact obstruction and two quantifier checks

For a fixed coarse field in a reverse step let $T_g$ be the gauge rotation by $g$ throughout one fine block. If links are held, require all links with either endpoint in that block to be free. The transformation preserves the product Haar on the free links. All of $W_{j+1}/M_j$ is gauge invariant, by induction from Wilson, kernel covariance and gauge invariance of costs, with a coarse change of variables in $M_j$. The transformed kernel at $V$ is the old kernel at inversely rotated $V$. At most eight coarse factors move by at most $e^{4|a|}$ in either direction. If $T_g A\subseteq A^c$, for the actual complement probability $p$,
$$
 p\ge\mathbb P(T_g A)\ge e^{-32|a|}\mathbb P(A)=e^{-32|a|}(1-p).
$$
Therefore every upper bound $q$ satisfies
$$
 q\ge\frac1{1+e^{32|a|}},\qquad q=e^{-P}\ \Longrightarrow\
 P\le\log(1+e^{32|a|}).
$$
This is the exact algebraic consequence, also with the stated holding condition. It is not an assertion of optimality for every SU(2) box. At $a=0$ a hemisphere condition on a crossing link and the central sign flip attain $1/2$ up to its null equator. A crossing-link ball of radius less than one in quaternion distance is disjoint from its translate by $-1$. In contrast any nonempty set specified solely by plaquette deficits is invariant and cannot be displaced. With $a=\kappa/1024$ the limiting price per $\kappa$ for a displaced box is at most $1/32$, far below $18\pi^2/11$ in the repository's proposed counting argument. No cost changes this calculation.

**No global event for fixed coefficients.** Take $0<d<4$, the plain product kernel with the stated simultaneous cost and fixed finite $a,b,t$. On sufficiently large cubes choose arbitrarily many plaquettes with disjoint links and a distinguished link in each. Given all other links, the distinguished-link law has log oscillation at most $4|a|+24b$ by the six incident terms and $0\le F_t\le4$. Hence each conditional bad probability is at least $\rho=e^{-4|a|-24b}(1-m(\sqrt d))>0$, since the Haar holonomy is uniform. Successively integrating the distinguished links bounds the probability of no defects among $N$ chosen plaquettes by $(1-\rho)^N$. The probability of some defect tends to one. In particular a fixed list or a count of places must accompany the local bound.

**No uniform result for arbitrary other costs.** An allowed extra invariant factor $e^{bS_t}$ cancels the entire new cost at that coefficient. With $a=0$ the result is product Haar, with the positive bad probability just computed before the oscillation loss. Even independently of $b$, an extra cost $e^{|\Lambda|D_p}$ is continuous, positive and invariant for each box and its local oscillation diverges. For $a=0$ and fixed $b$, compare high values $D_p\ge d'>d$ to $D_p<d$ on the distinguished link. The chance of the latter is at most $e^{24b-|\Lambda|(d'-d)}/(1-m(\sqrt{d'}))$, tending to zero for $d'<4$. Root 2893's unrestricted cost slot needs a local price or a structural hypothesis.

## 9. Annulus estimates with explicit remaining terms

Let $P_i$ here denote the approximants in the annulus theorem, $|P_i|\le CP_i$ and $P_0=0$. For the cutoff take a fixed set $\mathcal P_i$ of $N_i$ plaquettes and define $X_i$ as the product of continuous functions of their deficits that are one on $[0,d]$, fall linearly to zero at $d'>d$, and stay zero above $d'$. Set $\sigma_i=1-X_i$. These are continuous gauge invariant cutoffs and majorants. The empty product is one. Write $\bar e_i$ for (2) at $i<T$ and $\min(1,v^{-1}e^{-\beta d/4})$ at $T$. Put
$$
 u_i=\min(1,N_i\bar e_i),\qquad q_j=\min(1,N_{j+1}e_{j+1})\quad(j<T).
$$
Then $0\le\sigma_i\le \mathbf1_{\{\exists p\in\mathcal P_i:D_p\ge d\}}$ and
$$
 \langle \sigma_i^k\rangle_i\le u_i,\quad
 \mathrm{ladStep}_j(\sigma_{j+1})(V)\le q_j,\quad
 \mathrm{ladStep}_j(X_{j+1})(V)\ge1-q_j
$$
for $k\ge1$, by the union bound and (4). Thus if $q_j<1$ the price and price_exp fields of LadderRings hold with $\eta_j=-\log(1-q_j)$, even before restricting $V$ to $X_j\ne0$. If $q_j=1$ the displayed bound gives no finite price. One must reduce the list, change the parameters, or prove a stronger estimate. For example $q_j\le1/2$ implies $\eta_j\le2q_j$ by integration. The bound for a list may deteriorate with its cardinality.

**Root 2843.** For exceptional sets $E_i$ contained in the indicated union, the exact definition of ladExceptTotal, with its own indexing of $CP$, yields for nonnegative prices and bounds
$$
 \mathrm{ladExceptTotal}\le
 \sum_{j<T}2CP_j\left[u_j+(1+e^{2\delta_j})e^{2\sum_{j<l<T}\delta_l}
                         \sum_{j<l<T}u_l\right].
$$
The exceptional contribution at order $k=n+2$ is at most $k S_{\max}^{k-1}$ times this expression when the centred observable is bounded by $S_{\max}$. The separate relative-mixing condition outside $E_i$ and the main moment terms remain.

**Roots 2894 and 2901.** Use the ring numbers
$$
 K_j=\frac{\exp(c_j+\sum_{j<l<T}(c_l+\eta_l))-1+q_j}{1-q_j}
$$
when the remaining ring hypotheses hold, or the numbers from CentreCov under its actual covariance hypotheses. Write $F_i$ for the block of the centred field, $B_i=\|F_i-P_i\|_{L^k(W_i)}$ with $W_i$ normalized, and $C_i^s=\sum_{l=0}^i CP_{l+1}$ as in the source (one may set $CP_{T+1}=0$). Then the cleanWeight norm is at most
$$
 Z_i=B_i+2C_i^s u_i^{1/k}
 +\mathbf1_{i<T}\left[B_{i+1}+CP_{i+1}
       \left(K_i+\min\{q_i,u_{i+1}^{1/k}\}\right)\right].                     \tag{6}
$$
Indeed its terms are $|F_i-P_i|$, $2 C_i^s\sigma_i$, and below the top the step mean of $|F_{i+1}-P_{i+1}|$ plus $CP_{i+1}(K_i+\mathrm{ladStep}_i\sigma_{i+1})$. Conditional Jensen and transposition bound the two step norms by their input norms, while (4) supplies the second estimate on the last one. Minkowski proves (6). Consequently, under the hypotheses of the cited moment theorem,
$$
 \mathbb E_{\rm Wilson}|\mathrm{annulusCondCentred}|^k
 \le\sum_{i=0}^T\theta_i^{1-k}Z_i^k
 \quad(\theta_i>0,\ \sum\theta_i=1),
 \qquad \|\mathrm{annulusCondCentred}\|_k\le\sum_i Z_i .
$$
The last step takes $\theta_i$ proportional to $Z_i+\varepsilon$ and lets $\varepsilon\downarrow0$. This displays the $k$th-root loss on exceptional probabilities. Even a bound $e^{-\gamma\kappa}$ there gives $e^{-\gamma\kappa/k}$ in the norm.

There is a useful refinement **below the finest level**. In the pairing inequality before Young's inequality, each term $2C_i^s\langle\sigma_i H_i\rangle_i$ for $i<T$ is at most $2C_i^s u_i\langle H\rangle_{\rm Wilson}$ by §5, taking $g=\sigma_i$ and the union bound on ladBack. The other term $\langle(\mathrm{ladStep}_i\sigma_{i+1})H_i\rangle_i$ is at most $q_i\langle H\rangle_{\rm Wilson}$ by (4). Thus in the pairing one may **replace** those components by the constants $2C_i^s u_i$ and $CP_{i+1}q_i$ at their corresponding levels, since $\langle H_i\rangle_i=\langle H\rangle$. The reduced weights are continuous nonnegative. Apply root 2894's invariant-pairings theorem to them, giving the same norm bound with
$$
 Z_i'= B_i+2C_i^s u_i+B_{i+1}+CP_{i+1}(K_i+q_i)\quad (i<T),\qquad
 Z_T'= B_T+2C_T^s u_T^{1/k}.                                                   \tag{7}
$$
Use either estimate term by term. For a finest-level cutoff whose every test patch is contained in the ball hidden from the outside test $H$, the Wilson held estimate of §5 gives $\langle\sigma_T H\rangle_T\le u_T\langle H\rangle_T$ by freezing the complements separately, hence $u_T$ in (7) too. Otherwise keep the root loss there or set $X_T=1$ if the other hypotheses permit. This refinement uses a bound **against every admissible nonnegative test**. Substituting a marginal probability alone in the pairing would be invalid.

This supplies no proof of the four-point RingDensity bounds for the cut held weights, support nesting, the approximant errors, or CentreCov. Root 2371 asks ultimately for $(c_R C_{\rm ann})^k k! R^{-4k}+C_{\rm span}e^{-\kappa_{\rm BanachUV}R}$ at each fixed $k\ge2$ with common leading constants and its schedule quantifiers. Neither a local exponential tail nor (6)–(7) alone implies that scaling.

## 10. Chart and normalizer

For exactly the cost in Theorem A take the exponent index **one**, $a=a_0\kappa$, $c_0=b_0t$ and $\lambda=c_0\kappa$. Root 2902 gives $M=\exp(-\mathrm{normFree})$. A fine weight $W=e^{-F}$ therefore enters the step as $W/M=\exp[-(F-\mathrm{normFree})]$. The sign is important. The new coarse potential also has its explicit additive $bS_t$ term. Its derivatives vanish in the interior of the silent region where every relevant deficit is below $t$. Its effect outside that region cannot be ignored.

At good walls the product-law estimates of §7 are in the regime of roots 2895, 2897, 2902 and 2903. For example, differentiating the finite log partition at fixed parameters differentiates the link exponents under a normalized mean. Subtracting its zero-cost version cancels the mean in the independent law, since the normalized product integrates to one. The score is supported on the readers of the varied link. A second differentiation adds a covariance, a third adds the corresponding covariance terms and third cumulant. Root 2903's closeMeans_three controls these local tests, and the wall estimates supply distance dependence. The bound on one charged probability by itself is insufficient for these derivative conclusions.

More precisely, the existing mixed estimate across a clean annulus of sufficient fixed width is $C(R_1+1)^8\kappa e^{-c_1\kappa}$ for normFree. The RegionStep transfer in root 2903 increases $C_2,C_3$ and the form error each by $C\kappa^2e^{-c_1\kappa}$, raises the crude exponent from $p$ to $p+4$, and restricts the clean radius. Its SU(2) chart theorem gives MidConvexOn with modulus $\alpha\kappa/17408$ under its full assumptions. These include $746560\alpha+q\le c$, LevelBounds for $F$, row and column sums of the link weights, region size at most $\kappa^4$, the background, collar, plaquette, alignment and chart radius conditions, KernelAgainstStapled for the actual $k,V,K$, nonnegative derivative prices and
$$
 (D_3+10(2\sqrt{\mathrm{blockFibreLieDim}}\,r_{\rm chart})D_2+4D_1+E)/2
 \le\alpha\kappa/69632 .
$$
The normalizer parameters must match the kernel of the actual step. This transfer preserves the modulus when the assumptions hold. It is not an existence theorem for a tower satisfying them.

**Residual quantitative issue.** The clean radius returned by these estimates depends on $t,a_0,c_0$ and the previous bounds. The threshold in Theorem A is chosen after $d$, with $t\le d/(16P)$. A reverse implication that all deficits below $d$ lie in that clean chart does not follow. A single deficit between $2t$ and $d$ can already activate the charge, and link alignment in a prescribed gauge is a separate condition. If a proposed induction asks for $d$ below a radius produced only after $t$ is chosen, it must solve those inequalities together or use a different argument. In particular no fixed-point claim about the clean radii, arbitrary-level uncosted roughness, or mass gap is made here.

## 11. Source pins, later work and verification status

The requested commits are [2885](https://github.com/edwinboston1-svg/III/commit/6a12e4e9135929d3195effa9b2d369c044dacd5a) and [2893](https://github.com/edwinboston1-svg/III/commit/0b5701cdef6b76230ea45167d7877a7eb748451b). I checked the subsequent history through [615c4ab5cb](https://github.com/edwinboston1-svg/III/commit/615c4ab5cb2ede9106458465a810b7eafc3e7b18), 29 commits ahead of 2893, and its [import list](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton.lean#L2885-L2909). The comparison file list is capped, so the source checks use individual modules and the commit sequence.

| Root | Source lines | Relevance |
|---|---|---|
| 89 | [496-506](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/LatticeGaugeModel4D.lean#L496-L506), [604-611](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/LatticeGaugeModel4D.lean#L604-L611), [654-655](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/LatticeGaugeModel4D.lean#L654-L655) | Oriented forward links, six planes, Wilson sign, product Haar |
| 2371 | [144-163](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D.lean#L144-L163) | First annulus clause and quantifiers |
| 2840 | [312-339](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D.lean#L312-L339), [776-794](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D.lean#L776-L794), [948-967](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D.lean#L948-L967), [1020-1050](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/LadderOfBlockStepsWithAnyLinkKernelsItsLevelsItsBlocksAndTheirCovariances4D.lean#L1020-L1050) | Step normalization, recursion, stapled readers, two directions |
| 2843 | [274-289](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D.lean#L274-L289), [1785-1808](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D.lean#L1785-L1808), [2140-2176](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D.lean#L2140-L2176) | Transposition, exceptional total and relative mixing |
| 2876 | [503-523](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D.lean#L503-L523), [1436-1442](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D.lean#L1436-L1442), [1511-1526](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D.lean#L1511-L1526), [2054-2056](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/BlockStepsWithAnyAverageOverWeightedPathsOfLinksAndTheirFreeEnergies4D.lean#L2054-L2056) | Paths, face crossing and link exponent |
| 2885 | [470-472](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D.lean#L470-L472), [509-526](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D.lean#L509-L526), [1342-1364](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D.lean#L1342-L1364), [1744-1758](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D.lean#L1744-L1758) | TermsNear, CleanUpTo, RareLaw, charged_le |
| 2893 | [462-479](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/TheTurnOfABlockAndTheRoughPlacesOfALevelUnderCostsOfAnyCoefficient4D.lean#L462-L479), [565-595](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/TheTurnOfABlockAndTheRoughPlacesOfALevelUnderCostsOfAnyCoefficient4D.lean#L565-L595), [715-736](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/TheTurnOfABlockAndTheRoughPlacesOfALevelUnderCostsOfAnyCoefficient4D.lean#L715-L736), [768-809](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/TheTurnOfABlockAndTheRoughPlacesOfALevelUnderCostsOfAnyCoefficient4D.lean#L768-L809) | Turn, cost, global comparison, weighted transport |
| 2894 | [570-611](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/MomentsOfTheAnnulusMeanFromTheRingsOfALadderWithACutoffAtEveryLevel4D.lean#L570-L611), [731-744](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/MomentsOfTheAnnulusMeanFromTheRingsOfALadderWithACutoffAtEveryLevel4D.lean#L731-L744), [876-916](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/MomentsOfTheAnnulusMeanFromTheRingsOfALadderWithACutoffAtEveryLevel4D.lean#L876-L916), [918-978](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/MomentsOfTheAnnulusMeanFromTheRingsOfALadderWithACutoffAtEveryLevel4D.lean#L918-L978) | Rings, cleanWeight, pairing and moments |
| 2901 | [504-514](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/MomentsOfTheAnnulusMeanFromTheConstancyOfTheBlocksOfTheOutsideNearTheCentre4D.lean#L504-L514), [717-772](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/MomentsOfTheAnnulusMeanFromTheConstancyOfTheBlocksOfTheOutsideNearTheCentre4D.lean#L717-L772) | CentreCov and pairing before powers |
| 2902 | [263-375](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D.lean#L263-L375), [767-815](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D.lean#L767-L815), [851-864](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D.lean#L851-L864), [1138-1174](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D.lean#L1138-L1174), [1291-1304](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D.lean#L1291-L1304), [1722-1756](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D.lean#L1722-L1756), [2555-2567](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/NormaliserOfAStepWithACostOfRoughPlaquettesReadsFarDataThroughCleanWalls4D.lean#L2555-L2567) | Incidence, charge, mass, readers, WallNumbers, MixedLe |
| 2903 | [429-523](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/NormaliserOfAStepWithACostIsHarmlessInTheClassOfALevelAndInItsChartModulus4D.lean#L429-L523), [1797-1810](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/NormaliserOfAStepWithACostIsHarmlessInTheClassOfALevelAndInItsChartModulus4D.lean#L1797-L1810), [2178-2226](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/NormaliserOfAStepWithACostIsHarmlessInTheClassOfALevelAndInItsChartModulus4D.lean#L2178-L2226), [2300-2307](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/NormaliserOfAStepWithACostIsHarmlessInTheClassOfALevelAndInItsChartModulus4D.lean#L2300-L2307) | Three-ball laws, RegionStep, chart assumptions and SU(2) conclusion |
| 2905 | [159-170](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/TheChanceOfLeavingABoxAtEveryOutsideHasALowerBoundFromTheKernelAlone4D.lean#L159-L170), [225-285](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/TheChanceOfLeavingABoxAtEveryOutsideHasALowerBoundFromTheKernelAlone4D.lean#L225-L285), [325-352](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/TheChanceOfLeavingABoxAtEveryOutsideHasALowerBoundFromTheKernelAlone4D.lean#L325-L352) | Held-turn proof and weaker exported bound |
| 2906 | [1897-1914](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/WeightOfTheFarConfigurationsOfARegionFromTheChanceOfARoughFinestField4D.lean#L1897-L1914), [1969-1985](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/WeightOfTheFarConfigurationsOfARegionFromTheChanceOfARoughFinestField4D.lean#L1969-L1985), [2008-2029](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/WeightOfTheFarConfigurationsOfARegionFromTheChanceOfARoughFinestField4D.lean#L2008-L2029) | Wilson normalization, gauge-fixed regional statement |
| 2907 | [1789-1796](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.lean#L1789-L1796), [1927-1932](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.lean#L1927-L1932) | Boundary filling in dimensions two through four |

The later [coefficient audit](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/DOCS/QUANTIFIER_ORDER_OF_THE_COST_COEFFICIENT_AND_THE_SWITCHES_2026-12-26.md) distinguishes a cost chosen per lattice from one fixed before the volume. The [recursion note, §§7–8](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md) proposes shell filling and the Wilson base comparison. The [filling handoff](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/STDLIB/build/aperanton/exothen2/unify/hand_20261210b/handoff_1227/6d48.md) separates root 2907 from the graded-mesh and resampling drafts. The [subsequent handoff](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/STDLIB/build/aperanton/exothen2/unify/hand_20261210b/handoff_1227/c917.md) reports progress on a different healed kernel and lists outstanding premises. Roots 2895 and 2897 develop collar propagation and free energy, 2904 concerns chain energy, 2906 concerns a regional ensemble with frozen tree links, and 2909 concerns the linear form at a lift. None of these is being cited as an entered version of (1)–(4). The [one-tower end theorem](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1326-L1395) remains conditional.

**What is new in this argument.** The geometric starting point and the idea of a Wilson base comparison are from the repository. The proof here spells out the interface and cap construction, preserves the finite Wilson saving under the exact smooth power-one cost, controls the reverse tilt by cancelling the normalizers before comparing, and makes the cutoff substitution before moments. These are paper deductions for this cost and parameter order. No new result is attributed to a repository build.

**Lean companion.** The proposed additive module LocalPlaquetteComparison4D imports existing modules and contains ten proof scripts. The local comparison is split into the deterministic smoothing bound, product and density ratios, a small-set integral inequality, integration over a free patch, ladBack_local_le, and weighted_of_local. charged_plaquette applies the entered physical three-ball estimates to the charged-term lemma, retaining its separate smallness condition. turn_floor solves the exact scalar inequality. The file includes axiom queries. The mesh proof, Wilson saving, construction of the Haar balls and the full physical instantiation of (1)–(4) remain on paper. No upstream source was edited. No Lean executable or Lake installation was found here. **No compilation, axiom probe or forged-control run is claimed for this file.**

A short additional change at root 2905 would give the exact held bound without weakening its current interface. Keep the original theorem and add a version with the same binders and left side `Real.exp (-(8 * p)) / (1 + Real.exp (-(8 * p)))`. Its proof through `hZ0` is unchanged. In place of the final relaxation, the proposed last lines are

```lean
  rw [div_le_div_iff₀ (by positivity : 0 < 1 + Real.exp (-(8 * p))) hZ0, hsum]
  linarith only [key]
```

Here `key` compares the two unnormalized masses. Expanding the common complement term leaves precisely that inequality. This edit is also untested. For negative controls, removing the unit term in the logistic denominator fails at zero sharpness, deleting the small-set divisor fails on three equiprobable points with raw weights $1,1/4,1/4$ and the last two bad (ratio $1/4$, actual chance $1/3$), and dropping the comparison-patch restriction fails by §8.
