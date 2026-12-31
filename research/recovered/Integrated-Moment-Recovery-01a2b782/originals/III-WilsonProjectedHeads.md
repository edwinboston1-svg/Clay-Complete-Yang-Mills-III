# Projected Wilson heads and the reflection of curvature rows

27 December 2026. Paper proofs on the defining SU(2) schedule in III. Source pin 615c4ab5cb2ede9106458465a810b7eafc3e7b18. Numbers for old modules are import positions at this pin.

* The centered Wilson projection of each electric–magnetic difference has an all-order bound $C(q/\beta)^2(1+\log_+(\beta/q))$, capped by a constant. A separate argument using only the existing cut estimate gives exponent $47/25$. In particular the earlier $17/10$ estimate is valid. The improvement uses deterministic nested paths in one cut, followed by simultaneous smoothing of two factors in an alternating product.
* The joint exponential price at square-root scale $\beta^{17/20}$ is bounded by a constant to the tuple length after $\beta\ge n^{94/9}$ and the chart onset. The original $17/10$ calculation already gives square-root scale $\beta^{5/6}$ after $\beta\ge n^{51}$. No independence is required.
* At physical scale I give a conditional transfer of ordinary annulus estimates to reflected and mixed rows, and prove the curvature-reflection premise for a specified choice of rows **assuming the annulus and rotation premises on the indicated system**. This uses an auxiliary rank-four block and the actual signed change of basis in III. The rotation tests involving that block matter. A smaller list of rotation tests suffices for the comparison alone.
* Neither the physical $R^5$ estimate for the old wired heads nor the ordinary tower annulus or rotation premises are proved. No Yang–Mills existence conclusion follows here.

## 1. Variables and sources

Fix the schedule, row data and towers in the order in the relevant theorem, including the chosen $c_w,c_l$. Put $a=\ell/(2^m M)$, $N=2^{1+K(m)+m}M$, $R=\lfloor\delta/(16a)\rfloor$ and $\beta=$ the actual two-loop coupling. See [471](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean#L249-L252) and [1501](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125-L128). At fixed positive separation the slope is positive, the schedule error tends to zero, $\beta\asymp m\asymp\log R$, and eventually $4\mid N$, $0<\beta\le N$, $N>8R+8$, $m\ll R$. Here and below the onset can depend on separation.

Use positive faces once each and the [root 89 action](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/LatticeGaugeModel4D.lean#L604-L612)
$$
 P(dU)=Z^{-1}\exp\{\beta\textstyle\sum_f\chi(P_f)\}\prod_e dU_e,
 \qquad \chi=2\operatorname{Re}_{\mathbb H}=\operatorname{Re}\operatorname{tr}_{2}.
$$
Haar factors have mass one. For a ball of bases of radius $R+j$ at $z_i$, $Q_{ij}$ denotes conditional averaging, with exterior fixed, integrating the faces touching that ball and dividing by the integral of their weight. Thus it is the ordinary conditional expectation operator. Take the exact [raw field](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/IdentityCoverLayer3BBridgeDischarge4D.lean#L163-L186) at the specified free base. Write
$$
 f_i=\psi_{\alpha_i,m}(z_i)-P\psi_{\alpha_i,m}(z_i),\qquad
 A_i=R^{-1}\sum_{0\le j<R}Q_{ij} f_i .
$$
Shift covariance identifies the centering at the origin. Pairwise $a\,d_\infty(z_i,z_l)\ge\delta/3$ gives distance at least $16R/3$. At large levels no face couples distinct balls, even at maximal radius. Conditional on their common exterior the interiors are independent by factorizing the normalized density. The conditional of each local field agrees with the individual $Q_{ij}$. No independence of the boundary data follows. In particular, the boundary law has the product of the interior partition functions multiplying the weight of the exterior-only faces, divided by the global partition function.

For the wired electric–magnetic heads let $A=P_{0j}(x)$, $B=P_{kl}(x)$, $C=U_0(x)P_{kl}(x+\hat0)U_0(x)^{-1}$ with $(j,k,l)=(1,1,2)$ or $(1,2,3)$. The quaternion identity $\operatorname{Re}(vw)=-v\cdot w$ for imaginary vectors gives
$$
 E_h=-\operatorname{Re}\operatorname{tr}[(A-A^{-1})(C-C^{-1}-B+B^{-1})]
 =8\,\mathrm{Im} A\cdot(\mathrm{Im} C-\mathrm{Im} B).
$$
The head is bounded by 16. Its $a^{-5}$ multiplier cancels the raw $a^5$ after the switch. Hence $f_i=E_h-PE_h$, bounded by 32. The time difference is on the magnetic factor only. Spatial permutations and reversal of the magnetic plane give both nondegenerate index patterns, with a sign for reversal. A repeated magnetic index gives zero.

**Inputs from III.** The first route uses the following two estimates.

1. [1690, joint_moment, 440–444](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean#L440-L444). With $4\mid N$, $0<\beta\le N$, for distinct positive faces $\mathcal P$, $D_f=2-\chi(P_f)=|P_f-1|^2$ in quaternion norm,
$$
 P\exp[(\beta/48)\textstyle\sum_{\mathcal P}D_f]\le \exp(C_*|\mathcal P|/6),
 \qquad C_*=8+6\log 50. \tag{5}
$$
2. [1713, su2_moderate, 527–532](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/ExponentialMomentsOfTransportedWilsonCurrents4D.lean#L527-L532). On one cut normal to axis 0, for spatial links $e$ in its lower slice, real weights of squared sum at most one, spatial words $l_e$ there, and unit imaginary axes $a_e$, the measured current $J$ obeys
$$
 P(\beta J^2)^k\le 2e^{50}(2e^2)^k k!,\qquad
 k\ge1,\quad16k(\textstyle\sum_e |w_e|\,|l_e|)^2\le\beta. \tag{6}
$$
Here $|l_e|$ is word length. The time extent is $2(m'+1)$ with $m'>0$ and all spatial extents even at least four. The current is the weighted sum of twice the coordinates of the imaginary parts of the crossing plaquettes, conjugated by the lower-slice words, up to the choice of orthonormal axes. Indeed [1710](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/ReflectionEstimateForMovingWilsonDirections4D.lean#L711-L716) uses the inverse face in the current and the axis conjugated by the inverse word (877–878). For a pure unit axis $u$, $(\chi(uP^{-1})-\chi(-uP^{-1}))/2=2u\cdot\mathrm{Im}P$. Compare [1715](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/PauliCurrentsAndTheConditionalWilsonCubeEnergy4D.lean#L122-L136), [1734](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/UniformFourthMomentOfTransportedPauliCurrentsOnACut4D.lean#L112-L142), [1738](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/StraightLinesOfSignedWilsonPlaquettesInEveryPlane4D.lean#L249-L269). Translation and permutation of axes preserve product Haar and the action since orientation reversal inverts a face. We may choose any incident direction as normal, changing an orientation sign when needed. No multi-cut version of (6) is assumed.

**First, a joint linear estimate.** The quaternion inequality $|\mathrm{Im}P_f|^2\le D_f$ gives $|E_h|\le8D_{0j}+4D_{kl}+4D_{kl}(\cdot+\hat0)$. For one site in each separated ball every face has coefficient at most eight. Thus $P\exp[(\beta/384)\sum |E_i|]\le e^{C_*n/2}$. Jensen pays the same factor for centering. Conditional Jensen on the common exterior, followed by Jensen in the radius, proves
$$
 P\exp[(\beta/384)\textstyle\sum |A_i|]\le e^{C_*n}. \tag{7}
$$
In particular for every sign and every $0\le B'\le1$ of mass $p>0$,
$$
 |P[B'\textstyle\sum\epsilon_i A_i]|\le (384/\beta)p(C_*n+\log(1/p)).
$$


Here $P H$ means expectation. In (5) root 1690 raises the exponential of the site cost over six to the number of faces. In (6) the budget is exactly the absolute-weighted length, with no additive unit. Root 1710 uses the lower slice and the inverse face. For each nonzero group of weights divide by its actual Euclidean norm and use the three fixed pure unit quaternions successively. A common random rotation of the result costs nothing in its Euclidean norm, even when that rotation reads the cut. One cannot put arbitrary random coefficients inside (6). These observations use the statements and normalizations of the cited III sources as mathematical lemmas.

## 2. The all-order projection theorem

Use (5)–(6) with $N$ common to the four sides, $4\mid N$, $0<\beta\le N$, $N>8R+8$. Let $Q$ be **any** indicated radius conditional and $\mathcal D=Q-P$. There are numerical constants $C,C_0$ such that if $R\ge C_0(1+\beta^{7/25})$, then simultaneously for every real $q\ge1$,
$$
  \|\mathcal D E_h\|_q,\quad \|A_h\|_q
     \le C\min\{1,(q/\beta)^{47/25}\}. \tag{8}
$$
All norms are under the original torus law, including the average over boundary fields. Constants may change by numerical factors below. The result concerns the conditional mean. It gives no supremum over boundaries or bound at this scale for the unprojected field or a tilted log partition ratio.

Write $t=(q/\beta)^{1/2}$. For $t$ larger than a small fixed threshold increase $C$ and use $|\mathcal D E_h|\le32$. Otherwise use dyadic lengths
$$
  H\asymp\varepsilon t^{-2/5},\qquad L\asymp t^{-14/25},\qquad
  v_s=\min(s,H)^{-3/2},\qquad 1\le s\le L .
$$
Round down to powers of two, with the threshold small enough that $1\le H\le L$. All stencils and paths lie in a chart of radius $C_1 L$ inside the ball, with room for all their unit neighbors. Choose $C_1$ for the finitely many support enlargements below and then $C_0$. No estimate uses a sum over the position of the chart. $\|\mathcal D Y\|_q\le2\|Y\|_q$.

For clarity on the orders, use (5) up to $1024q$ and (6) up to $256q$. For any such order $u\ge1$ take $k=\lceil u/2\rceil$, use monotonicity on probability space and $k!\le k^k$. Thus $\||P_f-1|\|_u\le Ct$ by expanding (5), and a normalized admissible current has norm $\le Ct$ by (6). For the latter $k\le129q$ and the largest squared budgets used below are $C_2 H^5$ for boxes and $C_2 L^3$ for straight lines. Indeed
$$
 16k C_2 (H^5+L^3)/\beta \le 16\cdot129 C_2(\varepsilon^5+t^{8/25})\le1
$$
by first choosing $\varepsilon$ and then the threshold. Thus the bounded-order hypothesis in (6) really is respected. We use link bounds through $128q$, box bounds through $32q$, local remainders through $8q$ and the projection estimates at $q$. Products are bounded by Hölder, using deterministic unit bounds on surplus factors. Constants are independent of the order, coupling, volume, position and tuple. For instance the one-face constant at $u$ can be taken as $\sqrt{48\lceil u/2\rceil/q}\,e^{C_*/(12\lceil u/2\rceil)}$ multiplying $t$. For a normalized current it is $\sqrt{2e^2\lceil u/2\rceil/q}\,(2e^{50})^{1/(2\lceil u/2\rceil)}$.

**Transport and the axial tree.** Use the tree from the origin following axes in a fixed order, each coordinate run going monotonically to its signed value. Let $g_x$ be the product along this path and $V_{x,i}=g_x U_{x,i}g_{x+\hat i}^{-1}$. Tree links are identity. Write $F_{ij}(x)=\mathrm{Im}(g_xP_{ij}(x)g_x^{-1})$, skew in the indices. In these frames $E_h=8 F_{0j}(0)\cdot\partial_0 F_{kl}(0)$, where $\partial_0$ is the forward difference, because the first edge from the origin is in the tree.

We record the bounds, at distance $O(s)$ for $1\le s\le C_1 L$,
$$
 \|V_e-1\|_u\le C\sqrt{s}\,t,\qquad
 \mathrm{Im}V_e=\textstyle\sum_{\nu=1}^{O(s)}\pm F_{f_\nu}+\mathcal R_e,
 \quad \|\mathcal R_e\|_u\le Cs^{3/2}t^2. \tag{9}
$$
To verify them, strip the coordinates later than the link direction in reverse order. For the last nonzero such coordinate $j$, both $j$-edges in the elementary strip are tree edges. Hence $V_i(y+\hat j)=P^g_{ji}(y)V_i(y)$, with $P^g$ the face in the tree frame. For negative runs use the inverse recurrence. Once all later coordinates are zero the $i$-link is a tree edge. This expresses $V_e$ as at most three ordered strips with total length $O(s)$, every strip a straight line. On that line the frame is precisely one common rotation times straight transport from its first base. This also holds for negative coordinates by reversing the traversal. For a product of unit quaternions $H_\nu$, telescoping twice bounds
$$
 |\textstyle\prod H_\nu-1-\sum(H_\nu-1)|
 \le\sum_{\mu<\nu}|H_\mu-1||H_\nu-1|.
$$
The real parts of $H_\nu-1$ are quadratic. Thus only the linear imaginary sums remain to bound. Apply (6) to each strip with weights normalized by its length's square root and normal $i$, transverse to the line. The words are the straight segments in the slice and the squared budget is $O(s^3)$. Taking $k=\lceil u/2\rceil$, $k!\le k^k$ gives norm $C\sqrt{s}\,t$ for the unnormalized vector by summing its three coordinates. Random common rotation preserves its norm. Since $s^{3/2}t\le C$, the quadratic error is absorbed. This first proves the norm estimate, including for any contiguous subproduct within a strip. For an initial segment crossing several strips add at most three such bounds. In the product expansion, now multiply each $H_\nu-1$ by the preceding product minus one. Each term has norm at most $C\sqrt s\,t^2$ by the norm estimate at twice the order, and the real-part sum costs $Cs t^2$. This gives the stated improved remainder in (9).

**Smoothing with nested transports.** For a fixed plane and deterministic weights supported in a box of side $O(s)$ anywhere in the chart with $|w|\le Cs^{-4}$, including arbitrary restrictions to subsets, put
$$
 B_s=\sum_x w(x)F_{ij}(x).
 \qquad \|B_s\|_u\le C t v_s . \tag{10}
$$
Here and below the support and weight constants are fixed. To prove this, slice in direction $i$. Partition each slice into dyadic cubes of side $b=\min(s,H)$, with $O((s/b)^3)$ cubes per slice. Refine down to unit cubes. Empty sites carry weight zero. Join each parent anchor to each child anchor by a deterministic path inside the parent. Starting at any cube $D$ of side $h$, concatenate down to any leaf. Length is $O(h)$ by geometric summation and the word stays in the lower slice.

Let $S_D$ be the weighted sum of the faces of the leaves, transported by these words to the frame at the anchor of $D$. In the original links this is the sum allowed by (6), up to a common conjugation. Its weight norm is at most $Cs^{-4}h^{3/2}$. After normalizing, the sum of absolute weights is at most $h^{3/2}$ by Cauchy–Schwarz, so the squared budget is $O(h^5)$. Consequently
$$
 \|S_D\|_{2u}\le Ct s^{-4}h^{3/2}.
$$
The top cubes together cost at most $Ct b^{-3/2}$ after the $O(s)$ slices. In tree coordinates the recursion reads $S_D=\sum_{D'}\operatorname{Ad}_{V_{D,D'}}S_{D'}$ over children. Replacing it by simple addition costs at most $2|V_{D,D'}-1||S_{D'}|$ per child. By (9), telescoping along the connecting path gives $\|V_{D,D'}-1\|_{2u}\le Ch\sqrt L\,t$ for children of side $h$. Subtract the total of each generation from that of its parent generation, in the common tree coordinates. The number of children of side $h$ in all slices is $O(s^4h^{-3})$. The cost is therefore at most $Ct^2\sqrt L\,h^{-1/2}$ per generation. Summing gives $Ct^2\sqrt L$. This fits (10) since $t\sqrt L\lesssim t^{18/25}\lesssim H^{-3/2}$. The leaves sum to the required untransported tree-frame sum. This argument uses the signed estimate on a whole child **before** bounding its transport error. It does not multiply estimates from different cuts.

**Finite support smoothing.** On $\mathbb Z^4$ let $d$ be exterior difference built from forward differences and $d^*$ its counting-measure adjoint. Anticommutation of exterior multiplication and contraction gives $\Delta=dd^*+d^*d$ componentwise with multiplier $\lambda=2\sum(1-\cos\xi_i)$. Define $\cos\theta=1-\lambda/8$ and
$$
 \widehat P_s=\left(\frac{\sin(s\theta/2)}{s\sin(\theta/2)}\right)^{12},
 \qquad \widehat H_s=(\widehat P_s-\widehat P_{2s})/\lambda .
$$
Use removable values at zero. $P_1=I$. The squared sine quotient is the normalized Fejér polynomial in $\cos\theta$ of degree $s-1$ by squaring the geometric sum. Since the numerator for $H_s$ vanishes at $\lambda=0$, both are polynomials of degree $O(s)$ in the nearest-neighbor Laplacian. Their supports have radius $O(s)$. For any $j=0,1,2$ forward or backward differences,
$$
 \|\nabla^j P_s\|_\infty\le C s^{-4-j},\qquad
 \|\nabla^j H_s\|_\infty\le C s^{-2-j}. \tag{11}
$$
Indeed $\sin(\theta/2)=\sqrt{\lambda}/4\asymp|\xi|$ on the frequency cube. The first multiplier is bounded by $C(1+s|\xi|)^{-12}$. The identity $\widehat P_{2s}=\widehat P_s\cos^{12}(s\theta/2)$ supplies an additional factor $\min(1,Cs^2\lambda)$ in the numerator. Integrate absolute values times $|\xi|^j$ in Fourier inversion. The corresponding $\ell^1$ bounds follow by multiplying by $Cs^4$.

In particular $P_s-P_{2s}=\Delta H_s$. A difference of smoothings evaluated at a point, optionally with $j=0,1$ additional differences, is therefore a sum of entries of $dF,d^*F$ with total absolute coefficient at most $Cs^{1-j}$, by moving one difference onto $H_s$. There is no boundary remainder since all supports fit in the chart.

### 2.1 The Wilson equations with the test still inside the integral

For a link $e=(x,i)$ and a unit imaginary basis vector $a$, differentiate by left multiplication by $\exp(\tau g_x^{-1}a g_x)$ at $\tau=0$, calling this $D_{e,a}$. This vector field preserves Haar. If the path to $x$ avoids $e$, the generator is independent of that link. Otherwise its last edge is $e^{-1}$, $g_x=g_{x+\hat i}U_e^{-1}$, and the motion is right multiplication by a fixed generator. In particular the integration-by-parts formula does not acquire a divergence of the generator. The motion acts on every tree frame by either zero or infinitesimal left multiplication by $\pm a$, as follows by differentiating the unique path, including the reverse case.

Define the vector $J_e$ by $D_{e,a}\sum_f\chi(P_f)=-2 a\cdot J_e$. For a positive face $f$ let $b_{fe}$ be the signed incidence of $e$ in its boundary. Cyclically moving the insertion to the beginning of the trace gives
$$
 J_e=\sum_{f\ni e} b_{fe}\operatorname{Ad}_{T_{ef}}F_f ,
$$
where $T_{ef}$ transports from the base of $e$ to the base of $f$ in the tree gauge along the face. For a negative incidence the generator comes just after the inverse link, hence still at the base of $e$. These paths have bounded length. Differentiating the Boltzmann integral in the free link gives, for smooth scalar tests $H$,
$$
 Q[(a\cdot J_e)H]=(2\beta)^{-1}Q[D_{e,a}H]. \tag{12}
$$
The same holds for $P$ and $\mathcal D$ by subtraction. It holds for every exterior for the explicit integral. The factor two comes from the unnormalized character.

We need three local estimates. For locations $O(s)$ from the origin let $K$ denote either a component of $dF$ as a vector in color, or an entry of $d^*F-J$. Then
$$
 \|K\|_u\le C\sqrt s\,t^2,\qquad
 K=\sum_{p,l} c_{pl} F_p\times F_l+K',\qquad
 \sum |c_{pl}|\le Cs,\quad \|K'\|_u\le Cs^{3/2} t^3 . \tag{13}
$$
All faces in the sum lie within $O(s)$. For $d^*F-J$, use the previous transport formula, (9), and
$\operatorname{Ad}_T v=v\pm2\,\mathrm{Im}(T)\times v+O(|T-1|^2|v|)$, with sign fixed by the chosen quaternion basis. For $dF$, compare the path along three distinct axes in order $ijk$ to $kji$ by swapping adjacent letters. The two routes swap $(ij,ik,jk)$ or $(jk,ik,ij)$. The products of the three plaquettes on each route, conjugated by the path prefixes, agree because each swap multiplies by the holonomy of the old path times the inverse new path. The bases on the first route are $x,x+\hat j,x$, and on the second $x+\hat i,x,x+\hat k$. The linear imaginary difference is $-dF_{ijk}$ with the indicated orientation. Expanding the imaginary part of each product, the quadratic terms are cross products, including those from conjugating by the prefixes. All other terms contain at least three small factors, counting $1-\mathrm{Re}H=|1-H|^2/2$ twice. This polynomial expansion is global for unit quaternions. For the coarse bound use the exact linear terms and bound the prefix changes by $C\sqrt s\,t^2$ and the product error by $Ct^2$. For the refined bound replace each prefix's imaginary part by the linear sum in (9), incurring $Cs^{3/2}t^3$ after multiplication by the face. Higher products obey the same bound by Hölder and unit norm. This proves (13).

The derivative of a face has the form
$$
 D_{e,a}F_f=b_{fe}a+U_{ef,a},\qquad
 \|U_{ef,a}\|_u\le C\sqrt s\,t,\qquad
 \left\|\sum_{a}a\cdot U_{ef,a}\right\|_u\le Cs t^2. \tag{14}
$$
The sum uses three orthonormal axes. A differentiated frame contributes $\pm[a,F_f]$ or zero, with zero diagonal reading. A direct incidence contributes $b_{fe}\,\mathrm{Im}(H_1 a H_2)$, where the two products use boundedly many $V$-links or inverses. At identity this is $b_{fe}a$. Its first-order change from imaginary factors is perpendicular to $a$, and changes of real parts are quadratic. Equation (9) and Hölder give (14). The statements include nonincident faces, on which only the frame may vary. A tree link can contribute to many frames but their total coefficient in a weighted sum is bounded by the absolute weight sum.

### 2.2 Alternating product with both sharp factors smoothed

Let $p,l$ be faces at distance $O(s)$ from the origin. Use a $B_s$ of (10) in this region. For $\mathcal P$ either $Q$ or $P$,
$$
 \|\mathcal P[(F_p\times F_l)\cdot B_s]\|_q
 \le C v_s\left[t^3 H^{-3}
          +t^4(\sqrt{s}+1+\log H)\right]. \tag{15}
$$
The estimate is uniform in coinciding faces, planes and incidences. Smooth the first two slots of the alternating product from scale one to $H$ in lockstep, changing first one and then the other from $h$ to $2h$. The terminal product has the first bound by (10), (11), contraction and Hölder. Each changed slot is a combination of $dF,d^*F$ of absolute coefficient sum $\le Ch$ by (11). The other moving slot $B'_h$ has weight bound $Ch^{-4}$, support radius $O(h)$ and norm $\le Ct h^{-3/2}$. Locations for (9), (13), (14) are at distance $O(s+h)$, including when the averaging boxes are translated.

On the $K$ part, the first inequality of (13) gives cost at most
$C\sqrt{s+h}\,t^4 h^{-3/2}v_s$ before summing coefficients. On the $J_e$ part use (12) component by component with test $a\cdot(B'_h\times B_s)$, up to sign. Both leading derivatives from (14) vanish identically because two copies of $a$ occur in a determinant. The remaining derivative of either smoothed slot at scale $b=h,s$ costs at most $C\sqrt{s+h}\,t v_b$ in $L^{2q}$. Indeed the direct errors see at most six weights of size $Cb^{-4}$, while the frame terms are commutators with signed subaverages on the deterministic subsets of paths using the differentiated link. Equation (10) applies to each such subset, with either sign. Multiply by the other slot and $(2\beta)^{-1}\le t^2/2$. This gives the same bound as for $K$. The sum after the factor $Ch$ costs at most a constant times
$\sum_{h<H} h^{-1/2}\sqrt{s+h}\le C(\sqrt s+1+\log H)$.
All scale sums in this proof are dyadic. This proves (15), also for $\mathcal D$ by subtraction with twice the constant.

### 2.3 Closing the estimate and checking the shorter chart

Write $D_s=(P_s F_{01})(0)\cdot(\partial_0 P_s F_{kl})(0)$. We have $8D_1=E_h$ exactly. The terminal term satisfies
$$
 \|\mathcal D D_L\|_q\le Ct^2 L^{-1}H^{-3}.
$$
In $D_s-D_{2s}$ change one factor at a time. Moving the exterior derivative or codifferential onto the kernel costs a total $Cs^{1-j}$ on the changed factor when $j=0,1$ of the time differences land there. The companion is $s^{-(1-j)}B_s$, so these scalar factors cancel. In the $J_e$ term use (12) on the companion. The leading contracted derivative $3\sum_f w_f b_{fe}$ is deterministic and is killed by $\mathcal D$. Frame derivatives have zero trace. The diagonal error in (14) sees at most six weights $Cs^{-4}$, hence costs $Ct^4s^{-3}$ including the inverse coupling. For the $K$ terms apply the second assertion of (13), (15) and (10). Altogether
$$
 \|\mathcal D(D_s-D_{2s})\|_q
 \le C\left[
 t^4 s^{-3}+ s v_s\{t^3 H^{-3}+t^4(\sqrt{s}+1+\log H)\}
 +s^{3/2}t^4 v_s\right]. \tag{16}
$$

Now $\sum s v_s\le C(1+L H^{-3/2})=O(1)$ and
$\sum s^{3/2}v_s\le C(1+\log H+(L/H)^{3/2})$.
Thus the result before substituting the lengths is
$$
 C\{ t^2 L^{-1}H^{-3}+t^3 H^{-3}
     +t^4(1+\log H+(L/H)^{3/2})\}.
$$
The powers of $t$ are $94/25$, $21/5$, $4$ with at most one logarithm, and $94/25$. This proves (8), since $t^{94/25}=(q/\beta)^{47/25}$. Minkowski over the actual $R$ radii gives the assertion for the annulus. There is no exceptional set.

For the original size condition $R\ge C_0(1+\beta^{1/5})$, set $L=H$ instead throughout. The same proof gives $Ct^{18/5}$, hence even $9/5$ and in particular $17/10$ under the original hypotheses. The argument is valid for arbitrary real $q\ge1$, with the chart chosen anew for that order and a single size hypothesis covering all orders. This rederivation does not rely on extending the cut theorem past its moderate range.

A check on the earlier $17/10$ arithmetic alone is also possible. At $L=H$ transport each slice from one anchor directly. Its error is $Cs^{3/2}t^2$ by (9), so replace $v_s$ by $u_s=s^{-3/2}+s^{3/2}t$. With time first in the tree the electric transports in a time slice are exact and retain $s^{-3/2}$. Smoothing just one sharp factor up to $L$ in (15) gives $Ct^3(L^{-3/2}+L^{3/2}t)u_s$, since the unchanged sharp factor costs $Ct$, the summed coefficients cost $CL$ and derivative and local errors cost $C\sqrt L\,t^4u_s$. As $\sum s u_s\lesssim1+tL^{5/2}$ and $\sum s^2u_s\lesssim \sqrt L+tL^{7/2}$, the cubic contribution is $O(t^{17/5})$ and even the coarser $Cs^2t^3$ remainder fits. The terminal product is $O(t^2 L^{-4}+t^3/L)$. This verifies the earlier calculation separately.

## 3. A stronger single-cut comparison and an almost quadratic estimate

We can replace the moderate cut restriction on the dense arrays by another use of the Wilson reflection form. Under the size hypothesis of (8), even under $R\ge C_0(1+\beta^{1/4})$,
$$
 \|\mathcal D E_h\|_q,\quad\|A_h\|_q
 \le C\min\left(1,(q/\beta)^2[1+\log_+(\beta/q)]\right). \tag{16a}
$$
This is another paper proof. The integrated cosh comparison alone would not permit comparison of Taylor coefficients.

**A moment inequality directly from the reflected integral.** In the notation of root 1710, lines 108–146, 528–576, 597–638, take the two aligned half-fields $x,y$. Their joint density relative to two copies of block Haar is proportional to
$$
 u(x)u(y)\exp\{\beta\, b(x)\cdot b(y)\}.
$$
Here $u$ is the half weight and $b$ collects the real character features of both cuts. The defining character of $g h^{-1}$ is the inner product of $\sqrt2$ times the two quaternion vectors. Use the partition and aligned-read identities of 1710, which reverse the second half and align the endpoints across the cuts by the time links. The hypothesis $m'>0$ keeps the endpoints distinct. Only functions of the aligned variables are read in this formula. Use $\mathbb E$ for the normalized reflected expectation. On the observed cut write $L_e,B_e$ for the lower and aligned upper links. The crossing face is $B_e L_e^{-1}$ by lines 692–708.

For real weights $w_e$ and pure unit directions $P_e(L)$ given by conjugating axes with lower words, put
$$
 A=v(x)\cdot b(y),\qquad A'=v(y)\cdot b(x),\qquad
 \Delta=A+A',\qquad c=v(x)\cdot v(y)/\beta .
$$
The observed part of $v(x)$ is $w_e/2$ times the difference of the features at $P_e(L)L_e$ and $P_e(L)^{-1}L_e$, and the other part is zero. Thus $|c|\le b_0=2\sum w_e^2/\beta$ by Cauchy–Schwarz. $A$ is the measured current, twice the weighted coordinate of the lower-word rotations of the imaginary faces. $-A'$ is exactly the same expression using upper words, because the swapped face is the inverse. Compare 1713, lines 178–201. In particular the reflected joint expectation of functions of $A,\Delta$ is the Wilson expectation of the corresponding current and mismatch.

For every positive odd integer $k$,
$$
 \|A\|_{2k}\le C\big(\sqrt{k b_0}+\|\Delta\|_{2k}\big). \tag{16b}
$$
To prove this, replace the first feature by $b(x)+s v(x)/\beta$ and the second by $b(y)+r v(y)/\beta$ in the exponential kernel and integrate with the same half weights and original normalization. This gives a positive semidefinite kernel in $(s,r)$ by the tensor-power expansion of the exponential of an inner product. Its mixed derivative of order $(k,k)$ at zero is nonnegative. Indeed the same order-$k$ finite difference in both arguments is a quadratic form, and dividing by the step to power $2k$ and taking the limit preserves its sign. All features are bounded in each finite problem, so differentiation under the integral is legitimate. The new factor is $\exp(s A+r A'+sr c)$. Consequently
$$
  0\le\mathbb E Q_k(AA',c),\qquad
  Q_k(z,c)=\sum_{j=0}^k \binom{k}{j}^2 j! c^j z^{k-j}.
$$
In absolute value $Q_k$ is at most $(|z|+k b_0)^k$ since $\binom{k}{j}j!\le k^j$. For $z=-w$, $w>0$, $w\ge 8k b_0$, put $D_i=(-1)^i Q_i(-w,c)$. Then $D_0=1$, $D_1=w-c$ and
$$
 D_{i+1}=(w-(2i+1)c)D_i-i^2 c^2 D_{i-1}.
$$
For example the recurrence follows by expanding $\sum_{i\ge0} Q_i(z,c)u^i/i!=(1-cu)^{-1}\exp(zu/(1-cu))$, differentiating and multiplying by $(1-cu)^2$ in formal series. Inductively $D_{i+1}\ge(w/2)D_i$ through order $k$, since $(2i+1)b_0+2i^2 b_0^2/w\le w/4+w/32$ for $i<k$. Thus for odd $k$, $Q_k(-w,c)\le-(w/2)^k$ there. Elsewhere a positive product $AA'$ is at most $\Delta^2/4$, and a negative product has magnitude at most $8k b_0$ outside the large negative region. It follows from the integrated sign that
$$
 \mathbb E[|AA'|^k\,1_{\{AA'<0,\ |AA'|\ge8k b_0\}}]
 \le 2^k\mathbb E(9k b_0+\Delta^2/4)^k .
$$
This bounds $\|AA'\|_k$ by $C(k b_0+\|\Delta\|_{2k}^2)$. Finally $A^2=A\Delta-AA'\le A^2/2+\Delta^2/2+|AA'|$. This proves (16b) without placing a large-order condition on the paths.

**The actual mismatch for a three-dimensional array.** Keep $H$ as before and now take $L$ dyadic of size $t^{-1/2}$. For a cube of side $s\le L$ on a single cut take the nested words of (10) all the way from its top anchor, and arbitrary deterministic scalar weights bounded by one. Use one common axis at the anchor for each coordinate calculation. Write $S_D^-,S_D^+$ for the vectors obtained in a subcube $D$ by transporting the same imaginary faces to its anchor along the lower or upper words. Their norms have the same distribution by swap symmetry, since swapping changes the sign of every imaginary face and exchanges the two word families. At a leaf the vectors agree exactly.

For $D$ of side $h\le H$, the moderate estimate gives $\|S_D^\pm\|_{4k}\le Ct h^{3/2}$. For $h>H$, group the leaves by their subcubes of side $H$. The common prefix down to such a subcube rotates its whole vector, so the triangle inequality gives $\|S_D^\pm\|_{4k}\le Ct h^3 H^{-3/2}$. Use the smallest positive odd $k$ with $2k\ge u$ for a required order $1\le u\le64q$. Then $4k\le 2u+8\le136q$, inside the budget already checked.

The two connecting words to a child of side $h$ differ in $L^{4k}$ by at most $Cht$. Indeed one step differs by $|B_e-L_e|=|B_eL_e^{-1}-1|$, also for inverse steps, and (5) and telescoping apply. Subtract the two parent recursions. In each child term there is a common lower rotation of the child difference and the difference of rotations acting on the **whole upper child sum**. Taking norms, iterating to the equal leaves, and dividing by the top volume $s^3$ gives
$$
 s^{-3}\|S_{\rm top}^- - S_{\rm top}^+\|_{2k}
 \le Ct^2\sum_{h<s}h\min(h,H)^{-3/2}
 \le Ct^2(1+L H^{-3/2})\le Ct^2 .
$$
The moment of the scalar mismatch is bounded by twice this vector estimate before division by volume. Since $b_0\le2s^3/\beta$, (16b) coordinate by coordinate yields
$$
 \|S_{\rm top}^-\|_u\le C(t s^{3/2}+t^2 s^3)\le Ct s^{3/2},
$$
where $t L^{3/2}\le C$. These estimates concern the original links before conjugating by any common starting frame.

**Conclusion.** In (10) the top cubes can now have side $s$ for all $s\le L$, with every child estimate just proved. The tree-frame conversion still costs $Ct^2\sqrt L$ and fits $Ct L^{-3/2}$ since $t L^2\le C$. Hence $v_s=s^{-3/2}$ throughout. The straight strips obey the original budget since $t^2 L^3=O(t^{1/2})$. In (15) smooth both factors up to $L$, using the improved (10). Equations (15)–(16) hold with $H$ replaced there by $L$. The closing bound becomes
$$
 C(t^2 L^{-4}+t^3 L^{-3}+t^4(1+\log L)).
$$
This proves (16a). In particular every fixed exponent strictly below 2 is available with a constant depending on that exponent. The logarithm has not been removed.


## 4. Exponential scales and the tuple onset

Put $Z_i=|A_i|$ or $|\mathcal D_i E_{h_i}|$ with the original centering and exterior, allowing different radii. If $\|Z_i\|_q\le C(q/\beta)^{2a}$ for all real $q\ge1$, $0<a<1$, set $W_i=\beta^a\sqrt{Z_i}$. For $k\ge2$ one has $\|W_i\|_k\le\sqrt C(k/2)^a$ and for $k=1$ the bound is $\sqrt C$ by order two. Thus, with $s\ge0$,
$$
 P e^{sW_i}\le 1+s\sqrt C+
 \sum_{k\ge2}(s e\sqrt C\,2^{-a} k^{a-1})^k .
$$
This converges for every fixed $s$ by the root test. For any fixed finite list, Hölder applies with $s=n t$ or with weights proportional to the separate rates. This alone does not give a uniform exponential base at this same scale.

For explicit constants let $B=2e\,2^a\sqrt C>0$, enlarging $C$ if needed, and $U_i=(W_i/B)^{1/a}$. For integer $k\ge1$, $\|W_i\|_{k/a}\le\sqrt C(k/a)^a$ (use order two if necessary). Hence
$$
 \frac{P U_i^k}{k!}\le
 \left[\frac{e}{a}(\sqrt C/B)^{1/a}\right]^k\le 2^{-k}
$$
for $a=17/20,9/10,47/50$. The factorial bound follows from $e^k\ge k^k/k!$. Thus $P e^{U_i}\le2$. With $p=1/a$ and $p'=1/(1-a)$, Young gives
$$
 \log P\exp\!\left(\tau\beta^{a-d}\sum_i\sqrt{Z_i}\right)
 \le \log 2+\frac{(B\tau n\beta^{-d})^{p'}}{p'} . \tag{17}
$$
Indeed $\tau n\beta^{-d}W_i\le U_i/p+(B\tau n\beta^{-d})^{p'}/p'$ and one applies Hölder to the $n$ exponential factors. For negative rates use absolute values. No independence or additive moment conjecture enters.

For $a=17/20$, $d=1/60$ the last power is $n^{20/3}\beta^{-1/9}$, at most $n$ when $\beta\ge n^{51}$. For $a=47/50$, $d=9/100$ it is $n^{50/3}\beta^{-3/2}$, at most $n$ when $\beta\ge n^{94/9}$. In particular
$$
 P \exp\!\left(\tau\beta^{17/20}\sum_i\sqrt{Z_i}\right)
 \le [2\exp(3(B\tau)^{50/3}/50)]^n . \tag{18}
$$
Here $B$ uses the improved constant. At the shorter chart $a=9/10$ also gives (18) with conjugate power 10 and threshold $n^{18}$, adjusting the base. The constants precede $n$, the ordered tuple with repetitions, separation and placement. On III's cold schedule the onset can include these thresholds as well as the chart and switch conditions. This is exactly the quantifier order of root 2571, lines 312–358. Its majorant is $c_i R^{-p_i}Y_i^{L_i}$ and it does not prescribe $L_i=2$. We have degree two and scale $\beta^{17/10}$ in (18), which is different from the required $R^{p_i}$.

For any $0\le B'\le1$ of mass $b>0$ and any signs the direct consequences include
$$
 |P[B'\sum_i\epsilon_i A_i]|
 \le b\min\!\left\{32n,\frac{384}{\beta}(C_*n+\log(1/b)),
 e C n\left(\frac{\max(1,\log(1/b))}{\beta}\right)^{47/25}\right\}.
$$
Use (7) and Hölder at the displayed order. For first-exterior probes the same estimate bounds the covariance with the original sum of heads by using the single-radius version. From (18) at rate one, with base $M$, for every $k\ge1$,
$$
 P|\beta^{17/10}\sum_i\epsilon_i A_i|^{2k}
 \le M^n(4k)!\le M^n256^k(k!)^4 .
$$
Indeed the absolute value is bounded by the square of the nonnegative exponent, and the last inequality is multinomial. Integrating the exponential tail from $v=\log(M^n/b)$ gives the alternative probe bound $b(v^2+2v+2)/\beta^{17/10}$. These estimates are simultaneous in signs and orders. Neither the additive estimate $C(n+q^{17/20})$ at scale $\beta^{17/20}$ nor a comparison of the tilted boundary law with the ordinary boundary law was used or proved.

**A shorter onset and scales nearer the power two.** At $\beta\ge1$ put $Y=\beta\sqrt Z/\sqrt{1+\log\beta}$. Equation (16a) at $q=k/2$ for $k\ge2$ gives $\|Y\|_k\le C_3 k$, including orders above $2\beta$ by the cap. Use order two at $k=1$, increasing $C_3$. The exponential series gives $P e^{Y/(2eC_3)}\le2$. By Hölder it follows that
$$
 P e^{\tau\beta^{17/20}\sum_i\sqrt{Z_i}}\le2
 \quad\text{if}\quad 2eC_3\tau n\sqrt{1+\log\beta}\le\beta^{3/20}.
$$
This threshold holds for all $\beta\ge C_\tau n^{20/3}(1+\log n)^{10/3}$ with sufficiently large $C_\tau$. Indeed the ratio of the right side to the square root of the log factor increases for $1+\log\beta>10/3$. At the lower endpoint its ratio to $n$ is bounded below by $C_\tau^{3/20}/\sqrt{11+\log C_\tau}$ for $C_\tau\ge1$. More generally the same eventual base works at **any** squared scale $o(\beta^2/(1+\log\beta))$, for each fixed rate, with the onset after the tuple. This still does not imply the proposed additive all-order moment estimate.

## 5. An actual physical-radius transfer

Here $a$ again denotes the spacing, $m$ the level, $n$ the tuple length. The following implication uses the **ordinary** annulus hypothesis, not the estimate (8). It identifies the price of adding reflected data on the same schedule. Use $p=4$ on the curvature rows and the auxiliary block introduced below. The scaled curvature array $T$ is centered and its raw array past the switch is $a^4 T$. Denote the operator on a local row that evaluates it at the reflected cell and the reflected configuration by $J$ (without a sign). It is an involution. Set $\theta_I=(-1)^{\#0(I)}$.

**Transfer theorem.** Suppose the root 2571 annulus bound holds for tuples of the ordinary curvature rows, with polynomial bounds on their multipliers and the stated schedule. For each slot choose a centered raw row from the finite list $a^4 T_I$, or its image under $J$, with a bounded lattice shift and either sign. Write $A_i^*$ for the annulus conditional of that row, or even a single one of its radius conditionals. There are $D\ge1$ integral, $C>0,M_*>0$, independent of tuple, signs, placement, separation and level, such that eventually
$$
 P\exp\sum_{i=1}^n (R^4 |A_i^*|/C)^{1/D}\le M_*^n . \tag{19}
$$
The same conclusion holds for bounded linear combinations with uniformly bounded coefficient sum from a fixed finite list per slot. The onset is after the tuple and $\delta$ and simultaneous over all indicated choices. There is no event left in (19). In particular one gains uniform fixed moments at physical radius, including a bound on $R^8 P|A_i^*|^2$.

**Proof.** Work first with a common orientation, ordinary or reflected. Use the smaller separation parameter $\delta/4$ so that $R'=\lfloor R/4\rfloor\ge R/8$ eventually. The centers in the smaller test are shifted and, if applicable, reflected centers. They satisfy its separation requirement since the transformations are isometries up to bounded shifts. The Wilson law is invariant under the global time reflection, by Haar inversion, relabeling the links and invariance of the action under cyclic changes of base and inversion. Thus the annular averages $A'_i$ on the smaller regions, pulled back by this one common transformation, satisfy the original bounds in distribution. This step does not reflect some balls while keeping the surrounding law fixed.

For this finite list enlarge all $c_i$ to one common $c\ge1$. Choose $D$ at least all the original degrees and strictly larger than a common polynomial growth exponent of $(R')^4\|A'_i\|_\infty$ in $R'$ at fixed $\delta$. Such an exponent is independent of $\delta$ by polynomial boundedness and $a^{-1}=O_\delta(R')$. Put $V_i=((R')^4|A'_i|/c)^{1/D}$. On the common good event $V_i\le 1+Y_i$, including degree zero. Off it, $\sum V_i=o(R')$ uniformly at each fixed tuple, so the discarded integral is at most $C_{\rm exc}\exp(-\gamma R'+o(R'))\le1$ eventually. It follows that
$$
 P\exp\sum V_i\le (eM+1)^n .
$$
This step is why a degree can be enlarged on a finite list even though the exceptional prefactor depends on that list.

For any vector of large radii let $\mathcal F$ be the common exterior. Each smaller annulus and its one-plaquette collar fit strictly in its own large ball. Reflection of a time link can change its base by a unit and is covered by this margin. Each conditional average $A'_i$ depends only on this large interior, since in its normalized integral all exterior-only face weights cancel. It follows that the $A'_i$ are conditionally independent given $\mathcal F$, by the disjoint-ball factorization. By nesting the exterior sigma fields, $P[A'_i\mid\mathcal F]$ is exactly the large conditional at slot $i$ of the transformed local field. Call it $Z_i^*$. This uses the tower property on **every** small radius separately.

For $L_i=P[e^{V_i}\mid\mathcal F]\ge1$, the conditional survival probability above $\log L_i+u$ is at most $e^{-u}$ for $u\ge0$. Layer integration and Minkowski therefore give
$$
 \big((R')^4|Z_i^*|/c\big)^{1/D}
 \le (P[V_i^D\mid\mathcal F])^{1/D}
 \le \log L_i+(D!)^{1/D}.
$$
Exponentiate, multiply and use conditional independence to replace $\prod L_i$ by $P[e^{\sum V_i}\mid\mathcal F]$. Taking $C=8^4c$ absorbs the change of radii. For the annular average use this very argument on the product with independent uniform choices of the large radius indices, or apply the following explicit averaging rule. If $W_i$ denotes the scaled root for a sampled large conditional, the root after averaging is at most the $D$-norm of $W_i$ over the radius of slot $i$. It is at most $\log\operatorname{avg}\exp W_i+(D!)^{1/D}$ by the same tail argument. The product of the radius averages is the full average of the products. Thus a base
$M_1=(eM+1)\exp(2(D!)^{1/D})$ suffices.

For mixed orientations split the slots into the two groups and apply Cauchy–Schwarz with half the exponent, enlarging $C$ by $2^D$. A finite linear combination at each slot of absolute coefficient sum at most $B_0$ has size at most $B_0$ times the largest constituent. Bound the exponential of the maximum by the sum of the exponentials, and expand the product. For at most $J_0$ choices per slot multiply the base by $J_0$ and $C$ by $\max(1,B_0)$. All uses of an onset for choices or subtuples can be intersected over finitely many cases. This proves (19).

If original channels outside this finite list are also requested, retain the original event for their subtuple. With a half exponent allocated to each of the old and new subtuples, Cauchy–Schwarz proves the full clause, with the original deletion rate and enlarged channel constants $2^{L_i}c_i$ on the old slots. Zero old degrees cause no problem. Empty groups cost one. This only transfers the ordinary annulus clause. It says nothing about joint excess variance on the enlarged system.

### 5.1 Exact application to the two heads

Write $C_{ijkl}$ for the centered bare bilinear curvature, $8\operatorname{Im}P_{ij}\cdot\operatorname{Im}P_{kl}$ less its expectation. Use its 21 independent entries, identifying the symmetric square of the six plane coordinates. For mixed electric–magnetic rows, root 758 gives the exact equality
$$
  f_{1kl}=-JC_{01kl}-C_{01kl}. \tag{20}
$$
Indeed the time face reverses, the magnetic face moves to the top and is conjugated by the time link. Centering commutes with this signed identity by translation and reflection invariance. For the electric–electric rows $JC=C$, for magnetic–magnetic rows $JC(x)=C(x+\hat0)$. Degenerate rows vanish and reversing one pair reverses the sign. These are the cases of the 256-component identity in root 758, lines 438ff.

If $a^4T=L_m C$ in these coordinates, then for any mixed coefficient row $v$ with $v=w_m L_m$ one has
$$
 v f=-w_m (a^4 T+J(a^4 T)), \tag{21}
$$
where $v$ has support only on the nine mixed components and $f$ is their vector of centered differences. Consequently (19) holds for $A(v f)/(2\|w_m\|_1)$ whenever the denominator is positive, with zero used for a zero row. This is a physical estimate with the exact inverse-row cost. In particular if $L_m$ is invertible this applies to **both** F112 and F123 with $w_m=e_h^\top L_m^{-1}$. If these inverse rows are bounded the result is an $R^4$ joint estimate with constants before the tuple. For every $q\ge1$ it gives
$$
 \|A_h\|_q\le C' R^{-4}\|e_h^\top L_m^{-1}\|_1 q^D .
$$
Use (19) for a single slot and integrate or use the integer exponential term at $\lceil Dq\rceil$ with monotonicity. For the normalized quantities the joint signed probe estimate follows by bounding the absolute scaled sum by a constant times the $D$-th power of the sum of roots. For a probe of mass $b$ put $u=\log(M_*^n/b)$, with $M_*\ge1$. Layer integration gives $C b \sum_{j=0}^D {D\choose j}u^{D-j}j!$ at the scaled normalization. These bounds involve no extra exceptional event.

For clarity, with $X=0$ the matrix in roots 2553–2554 is
$$
 L=\zeta_s P_s+\zeta_p P_p+\zeta_T P_T+\zeta_W(I-P_s-P_p-P_T).
$$
Here $P_p$ takes the cyclic mean on the four distinct indices and vanishes otherwise. Put $\rho_{jl}=\sum_i C_{ijil}$ and $r=\operatorname{tr}\rho$. The scalar term is $r(\delta_{ik}\delta_{jl}-\delta_{il}\delta_{jk})/12$. The stress term is half the four signed Kronecker insertions of $\rho-rI/4$ as in root 2553, lines 322–325. Contracting the scalar gives $rI/4$, and contracting those four terms for a traceless symmetric matrix $H_0$ gives $(4H_0-H_0-H_0+I\operatorname{tr}H_0)/2=H_0$. Both have zero alternating part, which itself has zero contraction and is fixed by the cyclic mean. This proves the complementary projector identities, also after the eight index symmetrizations. Thus for nonzero factors the inverse uses the reciprocal factors. Uniformly positive lower bounds on their absolute values suffice in this example. For free entries $X$, use the actual symmetrized matrix in (21), without presuming the same inverse.

For the cyclic choice $\zeta_p=0$ below, with $X=0$, nonzero remaining factors still control F112 and the **contrasts** of F123 with its two cyclic permutations by (21). They do not control the cyclic sum by this inversion. For general further mixing the row-span condition in (21) is essential. In particular (19) always controls the corrected row defects $(\theta_I J(a^4T_I)-a^4T_I)/2$. Applying this fact directly to an uncorrected bare component in a singular system would be invalid.

## 6. Removing a separate curvature-reflection test on a chosen tower

This implication uses the freedom of **RowData** and the general theorem of root 2908. It does not require the more restrictive tensor-seed prescription. Assume the standing schedule, growth, row signs, polynomial, switch and symmetry conditions of that root. Use $p\equiv4$, $\zeta_p=0$, and $X=0$ on four distinct output indices. Here $\zeta_p$ is the four-form coefficient of the curvature array. The primary pseudoscalar tag and its floor are separate. In particular this choice preserves the curvature difference used in the third floor by root 2554. Impose the following condition only on the even rows (an even number of time indices).

* The even rows of $a^4T$ mix only even entries of $C$. Write their matrix in the twelve independent even coordinates as $L_e$. If $P_M$ keeps just the magnetic–magnetic input coordinates, suppose that for the **purely spatial** output indices $I$ there are rows $b_I$ with
$$
 e_I^\top L_e P_M=b_I L_e,\qquad a\|b_I\|_1\longrightarrow0. \tag{22}
$$
Here $e_I$ includes the orientation sign and is zero when degenerate. For example take no further entries on even rows and nonzero $\zeta_s,\zeta_T,\zeta_W$ with maximum ratio of absolute values $o(a^{-1})$. The inverse above on the even subspace gives (22). It is enough for these ratios to grow polynomially in $\beta$. No restriction on the relative sizes of the odd repeated rows is needed. In particular the scalar entries of root 2908 may be used on those rows. With all three even factors equal the even matrix is scalar and the condition is immediate.

Reserve a rank-four auxiliary block using the division into blocks in root 2768, lines 1034–1059. Its scaled rows, in tensor coordinates $I$, are chosen to be
$$
 B_I=g_I S_I,\quad
 S_I=\tfrac12(T_I+\theta_I JT_I),\quad
 g_I=\mathrm{wickCountSignGauge}(\#0(I)).
 \tag{23}
$$
The sign $g$ is $-1$ at counts 2 and 3 modulo 4 and $+1$ otherwise. The $S_I$ are the cell partners in root 569, including the factor one half. In particular $J S_I=\theta_I S_I$. The notation $B_I$ here denotes an auxiliary row, unrelated to the averages in (10).

**Claim.** On this tower, the ordinary annulus hypothesis and the ordinary rotation conjunct of root 2769 on the selected system imply **ReflectionAtCurvatureChannelsHyp** of root 2908. The latter need not be supplied independently. In the annulus premise the auxiliary block can even be omitted by §5. The rotation premise here includes mixed tuples testing the new block. It is not a consequence in this proof of rotation on a tower which lacks that block.

**Admissibility.** A concrete implementation for each reserved loop label $p_I$ uses auxiliary factor one and first adds $(-1,p_I)$ to cancel the native monomial. Form the uncentered linear combination defining $T_I$ with the actual symmetrized coefficients, including the scale $a^{-4}$ where prescribed. Each bilinear is a sum of four single closed trace loops by the figure-eight identity of root 758, lines 438–453. Add half this list times $g_I$ and half its pulled-back list times $g_I\theta_I$. For the latter one may reflect displacements and steps with the cell offset, or use the exact remainder and lollipop lists in that root. Use the polynomial coefficients at every level, before any switches. By involutivity the resulting uncentered combination has the row reflection law with shift zero for every torus. Its centered combination is exactly (23) since the Wilson expectation commutes with cell reflection and translations. Each label has fixed finite reach and finitely many monomials of bounded length with polynomial coefficients. This gives the weighted auxiliary bound of RowData.PolyBounded as well as the reach bound. RowData.withLap in 2769, lines 1341–1345, changes only the word and ordinary loop subtractions. Consequently the construction precedes the choice of the two Laplacian coefficient families. For fixed tuples take the maximum of the finitely many switch levels needed, including all components of the sectors used. All statements below are eventual inequalities or limits.

Let $\mathscr S_m$ denote the actual lattice mixed Schwinger functional, with any fixed off-diagonal test $F$. We use its multilinearity, with separate arguments for the fields in the slots. All rotations below are **simultaneous** in the variables of $F$ and the fields of the tuple.

**Step 1, spatial insertion.** If $I$ is purely spatial, subtract $T_I$ from $S_I$. By (20) and the even-row hypothesis only the magnetic–magnetic terms change. Hence
$$
   S_I(x)-T_I(x)=\tfrac12 b_I\big[T_e(x+\hat0)-T_e(x)\big]. \tag{24}
$$
The equalities hold also for the centered fields. For any fixed list of ordinary and auxiliary spectator components the resulting insertion in $\mathscr S_m$ tends to zero. Here are the details. Root 2908, lines 580–605, gives uniform mixed site bounds on every fixed off-diagonal shell inside the growing physical torus ball from the annulus hypothesis. A test in the indicated submodule is supported on such a separated bounded region (root 2544, lines 391–410). A shift of the field by one time step is exactly transferred to the opposite translation of the test by $a\hat0$, since the lattice cell index commutes with integer steps. The union of the two test supports stays in a fixed slightly larger ball and on a shell of half the separation for large $m$, with $Na\to\infty$. The test difference in $L^1$ costs at most $a$ times the $L^1$ norm of its time derivative in that slot by integration along the segment. Multiplication by the shell bound and $\|b_I\|_1/2$ proves the limit. This argument uses no pointwise rate of convergence for the correlator.

**Step 2, matching representations.** For clarity the curvature action in root 693, lines 1100–1114, is $D(R)_{JI}=\prod_{\nu=1}^4R_{J_\nu I_\nu}$, whereas the higher rank-four action in root 575, lines 18137–18143, is $g_Jg_I D(R)_{JI}$. The tensor-coordinate bijections in the two sectors need not order components alike. Use their respective inverse bijections on the same ordered quadruple. Since $g_I^2=1$, the rows $g_I B_I=S_I$ transform in the ordinary rotation tests exactly as $T_I$ does. The reflection signs in both sectors are $\theta_I$ by root 2768 and the tag formula. The factor $g_I$ in the row data is necessary for this basis conversion.

**Step 3, rotation and polarization.** Insert the difference $D_I^*=S_I-T_I$ in one chosen slot. For fixed other sector labels record all its spectator components as a vector of correlators, varying the spectator basis indices independently. Subtract the two rotation formulas of root 2769, lines 160–194, using Step 2. Whenever the original insertion tends to zero at every test and spectator component, the rotated insertion
$$
 \sum_J D(R)_{JI} D_J^*
$$
does likewise. Indeed on the rotated-test side every coordinate tends to zero, and on the other side one can multiply by the inverse of the finite tensor product of spectator matrices. The sector matrices are invertible by the orthogonal actions and sign conjugations. The argument applies to fixed linear combinations as well. No convergence of either original family separately is used.

The arrays are antisymmetric in each pair and symmetric under exchange of the pairs by construction. For $T$ these are precisely the eight index symmetries of the centered raw rows. Their signed pullback preserves them. Also
$$
 D^*_{ijkl}+D^*_{iklj}+D^*_{iljk}=0 . \tag{25}
$$
For repetitions this follows by the pair relations. At distinct indices root 2554 gives the cyclic average coefficient $\zeta_p$ after the full row operation, and the further entries vanish there. The sign $\theta$ is the same on the three cyclic arrangements. This proves (25) without any hypothesis on the primary pseudoscalar.

Every component using at most three distinct axes is a signed proper permutation of a spatial one, so Step 1 and the rotation argument settle those components. For distinct $i,j,k,l$ put $x=D^*_{ijkl}, y=D^*_{iklj}, z=D^*_{iljk}$. Rotate the two repeated $i$ slots in $D^*_{ijil}$ by $e_i\mapsto(3e_i+4e_k)/5$, fixing $j,l$ and completing by the determinant-one rotation in the $i,k$ plane. Subtract the two repeated terms with coefficients $9/25,16/25$. The remaining insertion is
$$
 (12/25)(D^*_{ijkl}+D^*_{kjil})=(12/25)(x-z).
$$
The same argument starting at $D^*_{ijik}$ with $i,l$ gives $(12/25)(-x+y)$. Thus both contrasts vanish in the tested limit. By (25), $3x=(x-y)+(x-z)$. This settles every component. Only the indicated finite set of rotations in the comparison and their action on all spectators was needed. Without (25) this reasoning leaves a four-form.

**Step 4, arbitrary tuples.** Telescope from the ordinary tuple to the tuple in which every curvature slot is $S_I$, keeping all other slots ordinary. The spectator lists in Step 3 allow every intermediate combination since $S_I=g_I B_I$. The difference tends to zero. Now regard every $S_I$ as its signed auxiliary slot and apply reflectionAsymptotics_off_curvature of root 2908 to that tuple. It contains no curvature tag and its auxiliary slots are already fixed by taking the cell partner. It follows that replacing every remaining slot by its partner also changes the Schwinger functional by a quantity tending to zero. Constants $g_I$ factor out by multilinearity. The resulting tuple is exactly the one in lines 771–786 of root 2908. This proves the claim for all tuple lengths, repeated components, tests and noncurvature spectators. No reflection limit for a different tower has been imported.

The assumption about rotations in Step 2 makes this a reduction for a chosen set of data, not an unconditional derivation of reflection for arbitrary free rows. In particular it would be circular to justify mixed rotation of the new block by first assuming the desired comparison.

## 7. Scope of the result on the cold schedule

Root 2908 uses the ordinary annulus hypothesis in reducedTowerBounds_of_furtherMixing. Its final assembly at lines 1476–1477 obtains that hypothesis from joint excess variance. It may instead be supplied directly there, by using the direct hypothesis in place of that conversion with all its data unchanged. The present comparison applies on the resulting single system, without the exponent-five wired rows of 2769. The other end-theorem inputs, in particular the separate cover orders and stress steps, the three pair steps, the Ward, charge and expansion conditions, are unaffected. Neither the annulus nor the mixed rotation hypothesis has been established here for the bare Wilson action at physical separation.

For the old exponent-five route, even a single slot with a fixed root degree and an exponentially small exception requires $R^{10}P A_h^2=O(1)$. On the good event this follows from the exponential term of order twice the degree. On the complement use $|A_h|\le32$. The unconditional (16a) gives $P A_h^2\le C\beta^{-4}(1+\log\beta)^2$ for large $\beta$, leaving a factor $R^{10}(1+\log\beta)^2/\beta^4$ in the bound. Even (21) with bounded inverse, conditional on the ordinary physical annulus hypothesis, leaves $R^2$ in this second-moment comparison. A divergent upper bound is no disproof. The central-field note of December 26 reports a one-loop indication without a schedule-uniform remainder. It supplies no lower bound used here. Likewise neither (17) nor (19) bounds the negative tail of the exterior log likelihood under a signed core tilt of order $R$. That test is stronger than the integrated ordinary estimate.

### 7.1 A finite physical test with the tuple price removed

There is a direct use of the finite Taylor lemma in the Lean module at **physical** radius. For the two wired heads alone, a necessary and sufficient criterion at the root-2571 interface with freely chosen constants and degrees is the following one. Choose common constants $c>0$, $b\ge0$ and an integer $D>5$ before the tuple. Write
$$
 W=\sum_i (R^5|A_i|/c)^{1/D},\qquad U=(W-bn)_+,\qquad
 N_0=\left\lceil 2n(32/c)^{1/D}R^{5/D}\right\rceil .
$$
Require eventually, uniformly over the separated placements and with one onset for **all** orders in the range,
$$
  P U^k\le (k/(2e))^k,\qquad 1\le k\le N_0. \tag{26}
$$
This is a test of the positive excess above a linear tuple price. It needs no exceptional-set input. The required maximal order can be made smaller than any fixed power of $R$ by choosing a sufficiently large fixed degree at the outset.

For sufficiency $2U\le N_0+1$ by the deterministic cap. For any $x\ge0$ with $2x\le N_0+1$ the exponential remainder from order $N_0$ onward is bounded by $2x^{N_0}/N_0!$ by successive ratios. For each $k$ the integrated term is at most $2^{-k}$ by (26) and the factorial inequality, also at $k=0$. The resulting geometric sum including the doubled last term is two. Thus $P e^W\le2e^{bn}$ and the witnesses are on the whole space.

For necessity start from any allowed two-head clause. Choose $D$ at least both degrees and strictly greater than five. With a common positive $c$ dominating both constants, $W$ on the good set is bounded by $n+\sum Y_i$. On the complement $W=O_n(R^{5/D})=o(R)$. The original exponential exception therefore gives $P e^W\le M_0^n$ eventually for a uniform $M_0$. Take $b_0=\log M_0$. Then $P((W-b_0n)_+>s)\le e^{-s}$ and all positive integer moments of this excess are bounded by $k!\le k^k$ by integration. Replace $c$ by $(2e)^D c$ and $b_0$ by $b_0/(2e)$. This proves (26), including for the new cutoff. At fixed $D$ this argument does not replace $R^5$ by a weaker scale or use an onset varying with $k$.

For a whole polynomially bounded tower the identical test uses a degree per label larger than its polynomial growth exponent, a positive factor per label and $N_0$ at least twice a deterministic bound for the resulting score. In the reverse implication the same degree enlargement and factor adjustment are made label by label, keeping a single base. Alternatively insert this two-head clause with the other channels by intersecting their joint events and using half-exponents for the two groups. Neither method supplies missing bounds for other channels. Equation (26) at physical scale is still open.


### 7.2 Source and verification notes

The checked Lean module accompanying this note proves the integrated Young and exponential-mean step for general measures, both stated onset specializations, the sign-adjusted recurrence lower bound in (16b), the finite Taylor estimate used in (26), and the last cyclic implication for complex limits. In its notation use $U_i=(W_i/B)^{1/a}$ and $t=B\tau$. Integrability at a finite Wilson level follows from boundedness of the local observables and positive compact-domain normalization. The Wilson current, Hodge, physical transfer and sector comparison proofs above remain on paper. The module does not formalize the kernel differentiation or identify its coefficients with the recurrence.

The source comparison through [beb73b70](https://github.com/edwinboston1-svg/III/commit/beb73b709b5385f133e6d0223728818fc8977e0a) added root 2910 on flat filling, a second cold-box evaluation and two exterior-prediction notes. The import list used here retains that root and all subsequent entries through 2913. See the [ordinary cell calculation](III-OrdinaryWilsonCell.md) for the fixed-order window, the full terminal-frame bounds and the remaining physical interaction. The [moving-collar calculation](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/III_WilsonCube_TheMovingCollarAndTheCostOfOnePotential_20261227_23797073A7F5.md) also changes frames on dense Wilson arrays and uses a second integration, for a cube observable on a shorter window. Its finite-window lower estimate has not been extrapolated to the two electric–magnetic heads.

Key interfaces for reading this note are [the annulus quantifiers](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean), [the two-tower rotation formula](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean), [the newer one-tower theorem](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean) and [the companion Lean estimates](III-WilsonChecks.zip).
