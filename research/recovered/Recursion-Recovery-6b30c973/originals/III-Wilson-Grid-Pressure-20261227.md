# Wilson pressure on a grid and predictions in a free collar

**III · 27 December 2026 · Continuation of Free Interior, (183)–(236)**

## Results and scope

I obtain the following estimates by hand for the finite, periodic, four-dimensional SU(2) Wilson law. I keep the original noisy observations. The grid in this paper is integrated out. There is no extra pin, replacement record or change to the action. For the 192-path kernel I obtain uniform rough-face tails for a growing number of generated steps, through block sides of order $(\beta r^2)^{1/4}$ at a polylogarithmic threshold $r$. Section 9 gives the conditioning and the obstruction to continuing by total energy.

| Estimate | Free Interior | This paper |
|----------------------------------------|-----------------:|-----------------:|
| Centered ordinary prediction of either site head at every remote exterior | $C\beta^{-5/4}$ | $C\beta^{-501/400}$ |
| Log oscillation of the simultaneous source partition quotient | $C n R^3\beta^{1/4}$ | $C n R^3\beta^{11/50}$ |
| Exponent in the unconditional predictable entropy estimate | $c\beta^{-1/4}/R^3$ | $c\beta^{-11/50}/R^3$ |
| Rate of the linear bound at the signed optimizer | $\beta^{5/4}/R^5$ | $\beta^{501/400}/R^5$ |

The improvement of the site exponent is small. The mechanism is that high-frequency Wilson fluctuations have nearly the same pressure with different boundary data. Removing their common pressure makes the small-energy scale for a field of local minimizers larger than $\beta^{1/4}$. A four-dimensional small-energy gauge estimate then permits both a shorter pressure comparison and an improved strip estimate for the two heads.

The later §11 uses five separated six-staple tests to remove a branch of size $o(R^{-5})$ **inside** the site prediction. At seventeen layers even the full predictable entropy tolerates the resulting approximation. This leaves two retained-layer inequalities for the fixed rate.

I also treat the random frames of the newer §11.12 separately. The least frame on a small-energy cube is unique modulo its constant rotation and satisfies a global comparison with constants independent of side. For one of the new steps I give a two-sided energy comparison. It gives a mean-square estimate and leaves a pointwise requirement. The local and joint signed fixed-rate bounds remain open.

## 1. Setup, pins and laws

The main revision checked here is [III at a80cc304](https://github.com/edwinboston1-svg/III/commit/a80cc304ac2e77608b411aab11e5dc38f9b56d63). I use [the filling, 2911](https://github.com/edwinboston1-svg/III/blob/a80cc304ac2e77608b411aab11e5dc38f9b56d63/LEAN/aperanton/Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean), [the joint charge theorem, 1690](https://github.com/edwinboston1-svg/III/blob/a80cc304ac2e77608b411aab11e5dc38f9b56d63/LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean), [the two-loop schedule, 471](https://github.com/edwinboston1-svg/III/blob/a80cc304ac2e77608b411aab11e5dc38f9b56d63/LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean), and the actual experiments WQ916 §§1–4,7 and 6C4C54 §§2,6,7. The predecessor equations are in III-Wilson-Free-Interior-20261227.md. I distinguish the [master ledger](https://github.com/edwinboston1-svg/III/blob/a80cc304ac2e77608b411aab11e5dc38f9b56d63/DOCS/MASTER_LEDGER_OF_THE_PROOF_2026-12-27.md) route through 2908, with bounded curvature tilts and further mixing, from the present growing-source question.

Let $P$ have probability Haar reference on the positive links, density proportional to $\exp(-\beta\sum D_p)$, $D_p=f_p^2=|1-U_p|^2=2-\operatorname{ReTr} U_p$. Each square is counted once. Lengths and matrix entries use the quaternion norm. A box has **all** its faces including those on the walls. Inner links are those of 2911, excluding links on a boundary hyperface. The letter $C$ may change and is absolute in the local estimates, allowing the constant of 2911. Fixed source constants may also enter the signed bounds.

Use $a_m=\ell/(2^m M_1)$, $N=2^{1+K(m)+m}M_1$, $K(m)\ge m$, $R=\lfloor\delta/(16a_m)\rfloor$, so with the convergent two-loop remainder
$$
 \beta=c_1\log R+(51/121)c_1\log\log R+O_\delta(1).
 \tag{237}
$$
Choose the two $c_h>0$, cutoff $r_*>0$, bases and rates before $n$, head list and fixed $0<\delta\le r_*$. Onsets and ordinary failure prefactors may depend on the latter. Work uniformly over placements $a_m d_\infty(z_i,z_j)\ge\delta/3$. Use all signs on a common ordinary event. The heads $h=(1,k,l)=112,123$ and sources are
$$
\begin{aligned}
 E_h(x)&=8\operatorname{Im}U_{01}(x)\cdot
  \operatorname{Im}[U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)],\\
 \psi_h(x)&=E_h(x)-P E_h(0),\quad u_i=\epsilon_i32R/c_{h_i},\\
 Y_i&=z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4,\quad d=|Y_i|,\\
 X&=d\sum_i u_i\psi_{h_i}(z_i),\qquad
 S=\sum_i u_i\sum_{x\in Y_i}\psi_{h_i}(x).
\end{aligned}
$$
Jointly $P^o=P$, $b_*=\log P e^S$. Locally $P^o=Q_W$ holds the exterior by bases of the radius $2R+1$ ball, and $b_*=\log\sup_{W'}Q_{W'}e^S$. For analysis, the exact outer layer $Y$ at radius $2R+1$ gives the same interior kernel $P^Y$ for all $W$ by separation of face bases. The original value of $b_*$ stays in force.

Read the layers $2R+1-j$ for $1\le j\le R$ outside in. Complete each layer with $s_f=\lceil\beta^2 R^{12}\rceil$ independent signs per component conditional on the field. Its early part has $s=\lceil\beta^2 R^8\rceil$ per component in contiguous blocks on all separating links (in faces meeting the strict interior), in the original forest and closure order. The forest is included. Its fresh nonroot vertex rotations preserve both invariant insertions and all past data, hence its increments vanish. The full and nonforest charged counts are respectively $(3840+o(1))n\beta^2R^{16}$ and $(2400+o(1))n\beta^2R^{12}$ bits. Set $w=(R-j+1)/R$ on the early part and zero elsewhere. With prefix $h'$,
$$
 L_{h'}=\prod_{(e,i,\sigma)\in h'}(1+\sigma U_{e,i}/2)/2,\quad
 \nu_{t,h'}f=\frac{P^o[L_{h'}e^{tS} f]}{P^o[L_{h'}e^{tS}]},\quad
 Z_t(h')=\frac{P^o[L_{h'}e^{tS}]}{P^o L_{h'}}.
 \tag{238}
$$
A continuation $v$ has probability $P^o[L_{h'}L_v e^{tS}]/P^o[L_{h'}e^{tS}]$ and likelihood ratio $Z_t(h'v)/Z_t(h')$ against ordinary. In particular $p=1/2+\nu_{0,h'}g/4$, $q=1/2+\nu_{1,h'}g/4$ for a plus sign on component $g$. Let $r$ be the realized ratio, $k=D_{\rm KL}(p\Vert q)$ for the binary probabilities in nats, $m(h')=\nu_{0,h'}X$, $a=b_*-\log Z_1(\varnothing)$. The scores are
$$
 M=m(\varnothing)+\sum w\Delta m,\quad L=a-\sum w\log r,\quad
 H=a+\sum w k,\quad U=M+L .
 \tag{239}
$$
The prefix argument or subscript distinguishes a field $U$, a total score $U$ and a link variable. At restarts retain the incoming likelihood and mean. $a\ge0$ at the physical starts, zero jointly, possibly negative at the auxiliary start. The entropy is computed using the original laws at each prefix regardless of later optimization.

## 2. The small-box integral with its Gaussian factor

Take $B$ the largest power of two at most $\beta^{1/24}$ and write $\alpha=\beta^{-1/25}$. Use large enough $\beta$ throughout. For a vertex box $[0,B]^4$, write $E$ for its action without $\beta$, $m_B$ for the minimum at its fixed wall links and $Z_B$ for the integral over its inner links. I claim there is a **wall-independent** $G_B>0$ such that
$$
 \left|\log Z_B+\beta m_B-\log G_B\right|
       \le C\frac{\log\beta}{B}(B^4+\beta m_B).
 \tag{240}
$$
The small relative term involving $m_B$ is important for atypical boundary values.

### 2.1 Fixing the gauge and bounding the inverse

At the strictly interior vertices fix the incoming 0-links equal to those of a minimizer $V$. Keep the boundary transformations identity. The tree has $(B-1)^4$ links, one per interior vertex. Proceed up the lines in increasing time. Haar disintegration on the tree and left and right translations of remaining links leave product probability Haar on $(3B+1)(B-1)^3$ free links. The temporarily fixed links need not be one. A simultaneous gauge of all fields and the boundary can be used to simplify $V$ first.

On real three-vectors $v_e$ vanishing on the boundary and tree links, let $D$ denote the forward curl. Then
$$
                  \|v\|_2^2\le C B^3\|Dv\|_2^2 .
 \tag{241}
$$
Indeed at times $1,\ldots,B-1$ integrate transverse differences from the bottom using the $0i$ squares. The vertical edges there are zero, giving total squared cost $\le C B^2\|Dv\|_2^2$ and last transverse slice cost $\le C B\|Dv\|_2^2$. On the last vertical links the transverse gradient is controlled by the final $0i$ faces and the last transverse slice. Integrate to a side where these links vanish, paying $C B^2$ on that gradient. This proves (241). In particular
$$
 G_B=(2\pi^2)^{-(3B+1)(B-1)^3}
         \int\exp(-\beta\|Dv\|_2^2)\prod_e d^3v_e
$$
is finite and $|\log G_B|\le C B^4\log\beta$ by (241) and bounded degree.

### 2.2 Comparison near the minimizing field

Set $T=B^5/\beta$. Suppose first $m_B\le T$. Apply an ordered-path gauge from a corner to $V$ (all vertices allowed in this simultaneous change). Each link is within $4B\sqrt T$ of one, by commuting its last letter across at most $4B$ other letters. For any $U$ with $E(U)\le 2T$, after matching the tree, its transverse links differ from $V$ by at most $C B\sqrt T$ below the top. Compare each $0i$ face in order, using identical vertical edges and the bottom boundary. On the last vertical links compare the upper $0i$ faces and walk to a side. Each step adds at most the last transverse difference plus the two face chords. Thus the maximum link difference is $\le C B^2\sqrt T$. These comparisons use bi-invariance of chord distance and remain valid if a link is on a wall.

In exponential coordinates $U_e=\exp(v_e)V_e$ one therefore has $\max |v_e|\le C B^2\sqrt T$. On the whole segment to zero the Hessian of $E$ differs from $2D^*D$ in operator norm by $\le C B^2\sqrt T$. Each face term is smooth there, third derivatives are bounded, and every row has bounded support. At unit background the quadratic term is precisely $\sum |Dv|^2$ because a product of the four signed exponentials has linear term the oriented sum. At the minimum the first derivative is zero. It follows from (241) that
$$
 |E(U)-m_B-\|Dv\|_2^2|\le
 C B^5\sqrt T\,\|Dv\|_2^2,\qquad B^5\sqrt T\le B^{-9/2}.
 \tag{242}
$$
The same Taylor estimate holds on any fixed multiple of the coordinate box just used. The Haar log Jacobian relative to $(2\pi^2)^{-1}d^3v$ is $2\log(\sin |v|/|v|)$, with total absolute cost $O(B^8 T)=o(1)$ there.

For a lower integral use $\beta\|Dv\|_2^2\le C_0 B^4$ for a large fixed $C_0$. It has Gaussian probability at least $1/2$ by the mean of the quadratic form. Each transverse coordinate is bounded by $C\sqrt B\|Dv\|_2$ and each final vertical coordinate by $C B^{3/2}\|Dv\|_2$ by the preceding line integrations. Thus this ellipsoid lies in the chart, and the excess in its exponent is $O(B^{-1/2})$. For the upper integral on $E\le 2T$ use all space and coefficient $1-C B^{-9/2}$ in the Gaussian, costing $\exp(O(B^{-1/2}))$ by dimension. On the complement the raw contribution is at most $e^{-\beta m_B-B^5}$, negligible compared to $e^{-\beta m_B}G_B$. We have proved the stronger two-sided constant-factor estimate in this case. In addition on the low-energy region the gauge-fixed conditional measure is dominated by a constant times the normalized Gaussian with that decreased coefficient. This comparison is only for the cell at its own fixed wall.

If $m_B>T$, use the upper bound $e^{-\beta m_B}$ and the lower bound obtained by varying each free link within chord $\beta^{-1}$ of the minimizer. The extra log cost is $\le C B^4\log\beta$ by Haar cap volume and bounded face derivatives. Since $\beta m_B>B^5$, this and the bound on $\log G_B$ give (240). The proof did not require a unique minimizer.

### 2.3 A strip entirely inside a closed cell

Let $\mathcal R$ be a rectangle of width one and length $k\le B$ in this cell. In the above gauge, when $E(U)\le 2T$ and $m_B\le T$,
$$
 |1-U_{\partial\mathcal R}|\le
       \sum_{p\subset\mathcal R} f_p(V)
       +\left|\sum_{p\subset\mathcal R}(Dv)_p\right|
       + C k^2 B^4 T .
 \tag{243}
$$
The first term bounds the product of the minimizing boundary links by a tiled filling. Expand the difference of the two boundary products to first order at all links equal to one. There are $\le4k$ links of displacement $O(B^2\sqrt T)$ from one, so the error is at most the last term by two derivatives of products of unitaries, including the inverse orientations. The linear difference is the sum of the curls by cancellation of internal edges. Under the Gaussian of §2.2, $Dv$ has covariance the orthogonal projection onto the curl range divided by $2\beta(1-C B^{-9/2})$. Consequently the middle term restricted to the indicated event has conditional $L^2$ norm $\le C\sqrt{k/\beta}$. The remainder obeys $k^2 B^4 T\le k B^{10}/\beta\le k B^{-2}/\sqrt\beta$. This is a comparison of the signed linear sum of actual link displacements with its curl. Estimating each square separately would lose the gain.


## 3. Removing the common fluctuation pressure

Tile a box by closed vertex cells of side $B$. The grid consists of the tangential wall links of the cells, including their boundaries. Each other link is inner in exactly one cell. A face in more than one cell has only grid links. Let $U^\#$ coincide with the actual field on this grid and minimize in each cell separately. Choices may be made measurably. For example, among minimizers in the compact finite product of spheres take the first intersecting closed box of a sequence of successively refined finite covers with diameters tending to zero, retaining all previously imposed closed boxes. For any fixed finite choices the intersection test with the minimizer set is closed by compactness and continuity of the minimum. The nested selections converge. The smoothed field used at nested boxes is the **same field** on their common cells.

For a region $\Lambda$ made of these cells write $E^\#_\Lambda$ for its face sum with duplicates removed, $m_\Lambda$ the actual minimum given the boundary, $V_\Lambda=B^4$ times the number of cells. Include every shared wall just once in the energy. By disintegrating over the free grid links, (240) gives a density relative to their Haar product before normalization of the form
$$
 G_B^{V_\Lambda/B^4}
 \exp\{-\beta E^\#_\Lambda+\mathcal E\},\qquad
 |\mathcal E|\le C\alpha(V_\Lambda+\beta E^\#_\Lambda).
 \tag{244}
$$
Indeed the overcounted wall charges are restored with the opposite sign, $\sum m_B\le 4E^\#_\Lambda$ and $(\log\beta)/B=O(\alpha)$. This applies also to a closed cubical annulus between aligned walls, counting its faces as the union of cell faces. Interactions beyond either rim use no free link of the annulus. The unnormalized partition satisfies the two-sided comparison
$$
 \left|\log Z_\Lambda-\frac{V_\Lambda}{B^4}\log G_B+
                       \beta m_\Lambda\right|
       \le C\alpha(V_\Lambda+\beta m_\Lambda).
 \tag{245}
$$
For the lower estimate restrict the free grid links to $\beta^{-1}$ neighborhoods of one minimizing field. There are at most $C V_\Lambda/B$ such links. Keeping the rest of that minimizer as trial costs $\le C V_\Lambda/B$ in the exponent by bounded degree. The Haar-volume cost is $\le C V_\Lambda \log\beta/B$. For the upper estimate use $E^\#_\Lambda\ge m_\Lambda$ in (244).

Two consequences at **every** fixed boundary will be used. First, for $\epsilon=2^{-60}$ and large enough $\beta$,
$$
 \log E\exp\{\beta[(1-\epsilon) E^\#_\Lambda-m_\Lambda]\}
                  \le C\alpha V_\Lambda .
 \tag{246}
$$
Indeed after dividing by (245) the residual $-\epsilon\beta E^\#_\Lambda$ absorbs both relative errors. Second, for all $u>0$,
$$
 \Pr\{\beta(E^\#_\Lambda-m_\Lambda)>
         C\alpha(V_\Lambda+\beta E^\#_\Lambda)+u\}\le e^{-u}.
 \tag{247}
$$
Use (244) divided by (245) pointwise on the event, increasing $C$ once. The remaining reference has mass one. Both formulas hold in a free Wilson patch of any of the laws (238) when the variables changed by that integral touch no extra factors. Neither formula treats $\exp(-\beta E^\#)$ alone as the actual grid density.

### 3.1 A small energy scale larger than the thermal box

Write $L_*=\beta^{13/50}$, so $\alpha L_*^4=\beta$. For dyadic half-sides $B\le l\le L_*$ centered at a grid vertex let $S_l^\#$ denote the smoothed energy. With a free patch of radius $C(1+\beta)^{1/3}$,
$$
 \log E e^{(1-\epsilon)\beta S_l^\#}
             \le C\beta(l/L_*)^{a_0},\qquad a_0>0 .
 \tag{248}
$$
Here are details because the energy minimizing operation must commute with the boundary restriction. At radius $l$ the boundary links are original grid values. Root 2911 applies to the smoothed field, extended arbitrarily beyond that box. With $y=S_l^\#-S_{l/8}^\#$ it gives $m_l\le y+C_0\min(y,y^{4/5})$ for $C_0\ge1$. Set $T_l=(1-\epsilon)S_l^\#-m_l$. Then
$$
 (1-\epsilon) S_{l/8}^\#\le
 v(1-\epsilon) S_l^\#+(1-v)(T_l+B_v)
$$
for $v=q_0=(C_0+\epsilon)/(1+C_0)$, $B_v=0$, or $v=f=2\epsilon/(1+\epsilon)$, $B_v=C_0^5\epsilon^{-4}$. This follows from $(1-v)m_l\le(1-\epsilon)y+(1-v)B_v$ and $C_0y^{4/5}\le\epsilon y+C_0^5\epsilon^{-4}$.

For $L_*/8<l\le L_*$ use the fast choice $f$ outwards $k=\lceil\log(L_*^4)/\log(1/(8^4 f))\rceil$ times. Hölder on the weighted $T$ terms (weights sum at most one) and (246) cost $\le C\alpha 8^4l^4/(1-8^4f)$ in the log moment. The additive constants cost $\le\beta B_f$ and the last deterministic term costs $\le C\beta l^4(8^4 f)^k$. Since $8^4 f<2^{-47}$ the required radius is at most $8L_*^{1+12/47}$ and $(13/50)(1+12/47)<1/3$. For smaller $l$ take $q_0$ steps until that range. The log sum is bounded by $C\beta q_0^{k'}+C\alpha 8^4 l^4\sum_{i<k'}(8^4 q_0)^i$, which proves (248) with $a_0=-\log q_0/\log 8$. In particular a sufficiently small fixed multiple of $L_*$ has arbitrarily small fixed smoothed energy except with probability $e^{-c\beta}$. There is no union here over the exponentially many cells in a physical collar.

## 4. A small-energy gauge with constants independent of the side

I give an elementary box proof. It is also useful for the newer random frames. Norms are counting norms, without dividing by the number of sites. On a four-dimensional vertex cube of side $n$ let $d$ be the increasing-orientation coboundary and $\delta$ its counting adjoint. In this section $E=\sum f_p^2$.

**Box gauge claim.** There are absolute $\varepsilon_0,C>0$ such that if $E\le\varepsilon_0$, some vertex gauge gives links $A$ satisfying
$$
 \delta\operatorname{Im} A=0,\qquad
 \left(\sum_e |1-A_e|^4\right)^{1/4}\le C\sqrt E .
 \tag{249}
$$
All vertices, including those on the walls, are available in this lemma. An application with fixed boundary below first gauges the entire comparison and then undoes the transformation.

### 4.1 The two linear inequalities

On a cube the scalar inequality for mean-zero functions is $\|v\|_4\le C\|dv\|_2$. On one-cochains we need
$$
 \|a\|_4\le C(\|da\|_2+\|\delta a\|_2)
 \tag{250}
$$
with all divergences counted. The relative version has tangential links zero on the wall and counts divergence only at strictly interior vertices.

For a proof, on a periodic cube of side $m$ the scalar inequality with the additional term $C m^{-1}\|v\|_2$ follows by cutting off the periodic extension across a collar of width $m$ and using the finite-support lattice inequality. The latter follows by summing coordinate line differences of $|v|^3$. More explicitly for a finite-support $u$, $|u(x)|$ is bounded in each direction by the sum of its absolute differences on that line. Multiply those four bounds to power $1/3$ each and sum. The sum of the product of the four functions on coordinate projections to power $1/3$ is at most the product of their sums to power $1/3$. This follows inductively by Hölder in the last coordinate on the three factors depending on it, then Hölder separating the remaining factor with exponent three and applying the lower-dimensional inequality to the other three (the dimension-two case factors). Thus $\|u\|_{4/3}\le C\sum|du|$. With $u=|v|^3$, Cauchy and the two endpoint squares give $\|v\|_4^3\le C\|v\|_4^2\|dv\|_2$. For mean zero use the periodic Poincaré estimate by Fourier, since each nonzero frequency has at least one difference multiplier of magnitude $\ge c/m$. Scalar reflection across the half steps outside the box proves the cube version.

For (250) reflect across those same half steps to period $2(n+1)$, odd in the normal component and even tangentially, with zero normal links across the reflection planes. Divergence then reflects the box divergence and mixed squares crossing the planes have zero curl. For relative conditions reflect across boundary vertices to period $2n$, even in the normal component and odd tangentially. Divergence is zero on a wall by cancellation of the two normal values and vanishing of tangential links, and the squares are reflected copies. Each component in either extension has mean zero by an odd reflection. The periodic identity $\sum|\nabla a|^2=\|da\|_2^2+\|\delta a\|_2^2$ follows by expanding or by the Fourier exterior product and contraction. Multiplicities are bounded, giving both assertions. Vector-valued versions follow componentwise in fixed dimension.

### 4.2 A continuous path in the small-energy region

A problem with contracting arbitrary tree-gauge logarithms is that the intermediate energies need not be small. Instead I construct continuous lattice fields from the unit field to a gauge copy of the given field with energy $\le C E$ throughout. I detail the interpolation since the power in (249) is critical in dimension four.

For $x$ in the real cube take in each coordinate the two weights $\cos(\pi t/2),\sin(\pi t/2)$ at the ends of the unit interval with fractional position $t$. Use their products $w_i(x)$ at the corresponding lattice vertices $i$, zero elsewhere. Thus $\sum w_i(x)^2=1$. They agree at common endpoints. For every pair $i,j$ choose a shortest coordinate path in their rectangle with transport $U_{ij}$, using the inverse for the reverse pair and $U_{ii}=1$. Write
$$
 H(x,y)_{ij}=w_i(x)U_{ij}w_j(y),\qquad H(x)=H(x,x).
$$
This is a matrix on quaternion columns, acting by left multiplication and commuting with right scalars. Only nearby entries will be used. For points within a box of side at most one choose a common enclosing lattice rectangle of bounded side containing their supports and the joining paths. In an ordered-path gauge from its corner every needed link and $U_{ij}$ differs from one by at most $C e$, where $e$ is the sum of the face chords there. This is just the bounded strip comparison. Hence $H(x)$ is Hermitian and within $C e$ of the rank-one projection $w(x)w(x)^*$. Take $\varepsilon_0$ small throughout. The spectral projection $P(x)$ for eigenvalues above $1/2$ has quaternion rank one. Indeed in the real representation the matrix is symmetric, four eigenvalues lie close to one and the rest close to zero, and the eigenspace is closed under right quaternion multiplication.

In this local gauge set $u(x)=P(x)w(x)/|P(x)w(x)|$. It satisfies
$$
             \|u-w\|_\infty+\operatorname{Lip}(u-w)\le C e
$$
on the patch. To check the Lipschitz bound, use the contour of radius $1/2$ about one for the complexified real symmetric matrix. The projection difference is the contour integral divided by $2\pi i$ of the resolvent difference, with the resolvents of the matrix and the rank-one projection on either side of $H-ww^*$. Each resolvent is bounded and Lipschitz there by the resolvent identity, while the middle factor has supremum and Lipschitz norm $\le C e$ from the products of weights. Normalize using $|Pw|\ge1/2$. This proof uses only the finite-dimensional spectral decomposition. All local unit sections differ by a right unit scalar at each point.

For two points define the transported link by
$$
        K(x,y)=\frac{u(x)^*H(x,y)u(y)}{|u(x)^*H(x,y)u(y)|}.
$$
Changing sections gauges the links at their endpoints. This construction is also covariant under the simultaneous lattice gauge since $H$ transforms by block diagonal unitaries. In the local section its numerator is $1+O(e)$. Its separate Lipschitz constants and its mixed difference divided by the two displacements are $O(e)$. Indeed subtract the constant expression with $u=w$ and $U_{ij}=1$. Each remaining product has a small Lipschitz factor in one variable or a small constant coefficient, and bounded Lipschitz factors in the other. Normalization preserves these estimates by bounded first and second derivatives away from zero (integrate along the two first differences, or use a bilinear interpolant of the four values). Thus the triangle difference
$$
             K(x,y)K(y,z)-K(x,z)
$$
has mixed bound $C e$ in $x,z$ and vanishes for $x=y$ or $z=y$, using $K(y,y)=1$. Its norm is at most $C e |x-y||z-y|$. Two triangles bound a side-$t$ square chord by $C e t^2$ for $0\le t\le1$.

Map each lattice vertex $v$ to $tv$ with origin at a corner, using links $K(tv,tv')$. Choose sections continuous along each vertex trajectory, starting with the same section at the origin. This is possible by projecting the last unit vector and renormalizing on successive short intervals, since $P$ is continuous. At $t=1$ one has the original field up to gauge. At $t>0$ each original face occurs in at most $C t^{-4}$ of the bounded rectangles above, since the contracted grid has spacing $t$. The squared factor $t^4$ cancels this multiplicity. This proves the required continuous path and its energy bound.

### 4.3 Continuity of the Coulomb gauge

For links near one let $a=\operatorname{Im} A$ and $u=\|1-A\|_4$. Then $\|da\|_2\le \sqrt E+C u^2$ by the product expansion of a face and bounded incidences. Also $u\le2\|a\|_4$ when $u$ is sufficiently small. At a zero of $\delta a$, (250) implies $u\le C(\sqrt E+u^2)$. Choose a small fixed open radius $u_0$ so this implies $u\le2C\sqrt E<u_0/2$ throughout the path when $E$ at the original endpoint is small enough.

At such a gauge the derivative of $\delta\operatorname{Im} A$ under vertex rotations, on the mean-zero Lie algebra, is invertible onto the mean-zero space. In the pairing against the infinitesimal rotation $v$ it equals, up to a global sign, $\|dv\|_2^2$ plus an error $\le C\|dv\|_2 u\|v\|_4$. This follows from differentiating either endpoint multiplication and summing by parts. Use the scalar inequality and decrease $u_0$ to get invertibility. The implicit function theorem therefore gives openness of the times admitting such a gauge. Closedness follows by compactness of the finite vertex gauge group and the strict improved radius. Starting at zero proves (249). This argument never fixes a gauge on the entire configuration space.


## 5. Energy decay and the signed site prediction

### 5.1 Decay for a nearly minimizing box

For a box of half-side $l$ with $E\le\varepsilon_0$, let $m$ be the minimum for its actual wall. For $0<\theta\le1/4$ and $\theta l\ge2$,
$$
 E_{\theta l}\le C\theta^4 E+C E^{3/2}+C(E-m).
 \tag{251}
$$
Use (249). Let $b$ minimize $\|db\|_2^2$ with the same tangential boundary as $a=\operatorname{Im} A$. Fix its gradient freedom by requiring $\delta(a-b)=0$ at the strictly interior vertices, solving the scalar Dirichlet problem there. This is possible by positivity of the Dirichlet Laplacian. Orthogonality gives $\|d(a-b)\|_2^2=\|da\|_2^2-\|db\|_2^2$. By relative (250) and (249), $\|b\|_4\le C\sqrt E$. Complete $b$ to unit quaternions with positive scalar part. This is an admissible trial after undoing the gauge since all boundary links stay in that hemisphere. Its energy differs from $\|db\|_2^2$ by at most $C E^{3/2}$, and the same estimate holds for $a$ versus the original energy, by the quadratic product remainder in $\ell^2$. Hence $\|d(a-b)\|_2^2\le E-m+C E^{3/2}$.

On the interior $db$ is closed and coclosed, so its components are discrete harmonic. A harmonic scalar $F$ in this box satisfies $|F(x)|\le C l^{-2}\|F\|_2$ in the middle half, allowing a fixed margin for difference stencils. To verify, multiply the lattice inverse of the positive Laplacian at $x$ by a bump of radius $l/4$ equal to one near $x$. The defect after applying the Laplacian and subtracting the unit mass is supported in its outer annulus with size $C l^{-4}$ and $\ell^2$ norm $C l^{-2}$. Sum by parts and use harmonicity. For the bounded smaller sides increase the constant. The kernel estimates used here and below follow by writing the inverse as the Fourier integral of $(\sum_i(2-2\cos k_i))^{-1}$. A derivative of order $j$ in frequency of the integrand after $m$ spatial differences and dyadic localization at frequency $u$ costs $C_j u^{m-2-j}$. Integrating by parts eight times or zero times gives $C u^{2+m}\min(1,(u|x|_\infty)^{-8})$. Sum the dyadic bounds for $m\le3$, treating the periodic smooth remainder separately. This gives the requisite decay $C(1+|x|_\infty)^{-2-m}$. Apply the middle-half estimate to $db$ and sum on the smaller box. Comparing with $da$ and the actual products proves (251).

Fix a sufficiently small dyadic $\theta$ that $C\theta^4\le\theta^{15/4}/6$. Then fix the initial energy ceiling so small that $C\sqrt E\le\theta^{15/4}/6$ below it. Start the smoothed field at a dyadic half-side $l_0\asymp c_0 L_*$, with $c_0$ small enough for (248) to give that ceiling outside $e^{-c\beta}$. At successive half-sides $l_j=l_0\theta^j$ use (247) with $u=A\log\beta$ and all radii still aligned to the grid. On this event,
$$
 S^\#_{l_{j+1}}\le \tfrac12\theta^{15/4} S^\#_{l_j}
            +C(l_j/L_*)^4+C A\log\beta/\beta .
$$
Here $C\alpha S^\#_{l_j}$ has been absorbed, and $m_{l_j}$ is the minimum for the same boundary as the restriction of $U^\#$. Take $c_0$ smaller if needed so the errors preserve the initial ceiling. Iterate, using $\theta^4<\theta^{15/4}$ and a summable geometric series after dividing by $\theta^{15j/4}$. The coefficient $1/2$ also permits bounding the constant input $C A\log\beta/\beta$ by a fixed multiple of itself without rescaling. There are $O(\log\beta)$ stages. With $A$ sufficiently large the failure makes a negligible contribution even with the deterministic $C l_0^4$ ceiling. By inclusion between successive radii we obtain
$$
       E S_l^\#\le C\big[(l/L_*)^{15/4}+(\log\beta)/\beta\big],
           \qquad B\le l\le l_0 .
 \tag{252}
$$
The estimate covers the interval down to $B$ by using the last radius in $[B,B/\theta)$. In what follows the grid is chosen to have a vertex at the target. It need not be periodic beyond the embedded patch.

### 5.2 The thermal input used for the actual field

We use the bare-law estimate (185) of Free Interior, with its stated clearance, at every point needed below. In particular we use the bounds
$$
 \|f_p\|_q\le C\sqrt{q/\beta}\ (q\ge2),\qquad
                 E e^{c\beta f_p^2}\le2 .
 \tag{253}
$$
This is a preceding paper input, not a declaration of 2927. For clarity here is a check of its proof and the dependence on the exterior. The elementary box pressure bracket for a box of side $d_0$ is
$e^{-\beta m}z(6\beta)^s\le Z\le z(\beta)^s$ with $s=(3d_0+1)(d_0-1)^3$ and $z(b)=\int e^{-b|1-g|^2}dg$. Fix incoming time links at strictly interior vertices. Pivot each transverse interior link on its preceding time face, then the last time links by the final 01 faces from one side. Each step is a translation and possible inversion of Haar. For the lower bound use independent central perturbations about the minimizer of density $e^{-6\beta D}/z(6\beta)$ on the remaining links. If their mean is $\rho I$, $0\le\rho\le1$, the expected face increment is $\le2j(1-\rho)$ for $j$ such incidences. Each perturbed link occurs six times, so Jensen cancels this against the entropy term. The semicircle density gives monotonicity of $b^{3/2}z(b)$ by scaling $b(1-\operatorname{Re}g)$. Comparing $\epsilon\beta$ with $\beta$ proves (246) for the original field with $C V_\Lambda$ in place of $C\alpha V_\Lambda$ on a box. Thus (248) holds for the original field with $L_*=\beta^{1/4}$ in that calculation.

Here is how to pass to local moments, independently of the new grid estimates. In an ordered-path frame from the center write $A_e=g_x U_e g_{x+\mu}^{-1}$, $F_p=\operatorname{Im}(g_x U_p g_x^{-1})$. Each link chord is bounded by the sum of $O(r)$ face chords in a strip at distance $O(r)$ for $1+|x|_\infty\asymp r$. For a unit imaginary color $a$ let $V_e$ rotate $U_e$ on the left with generator $g_x^{-1}a g_x$. This is divergence-free. If the path to $x$ uses $e$ it does so as its final inverse step, so the rotation is equivalently on the right with an independent generator. Write $2\beta J_e$ for the negative log-weight derivative, i.e. $\beta V_e\sum D_p$. Then
$$
 |(\delta F^a)_e-J_e|,\quad |(dF^a)_{\rm cube}|
 \le C\sum_{\rm local} f_p
              \left(\sum_{\rm local}|1-A_{e'}|+\sum_{\rm local}f_{p'}\right).
 \tag{254}
$$
The two local neighborhoods correspond to the indicated stencils. For the force, move each insertion to the face base by conjugation, which costs at most twice the transport chord times the imaginary norm. For the cube, reverse the three coordinate letters using the two reduced sequences of adjacent swaps. The two products of the three transported squares are equal by cancellation of paths. The linear parts on subtraction give the six oriented faces. Removing their short conjugations costs the first product on the right. The product expansion remainder costs at most the sum of pair products of face chords by telescoping. This gives (254).

Use a unit face test $h$ or its first difference, indexed by $j=0,1$. Truncate the inverse convolution with $h$ using a smooth cutoff on radius $L$, writing $v$ for that cochain, $K=\delta v$, $B'=dv$, $D'=h-\Delta v$. The Fourier bounds in §5.1 give
$$
 \langle h,F^a\rangle=\langle K,\delta F^a\rangle+
             \langle B',dF^a\rangle+\langle D',F^a\rangle,\qquad
 |K|+|B'|\le C r^{-3-j},\quad
 \|D'\|_2\le C L^{-2-j},\quad \|D'\|_1\le C L^{-j}.
 \tag{255}
$$
This follows from $d\delta+\delta d=\Delta$ and the two product-rule errors on the cutoff annulus. In the $j=0$ case, let $\mathcal V=\sum K_e V_e$, $\mathcal J=\sum K_e J_e$. Integration by parts on a single link gives $2\beta E J_e^{2k}=(2k-1)E[J_e^{2k-2} V_e J_e]$, $|V_e J_e|\le6$. Hence each of the three force components has $L^{2k}$ norm $\le C\sqrt{k/\beta}$. With fixed generators the derivative of $\mathcal J$ costs $C\sum |K_e|^2$ by bounded face degree. Differentiating generators costs at most
$2\sum_e |K_e|\,|\mathbf J_e|\sum_{u\in{\rm path}(x_e)}|K_u|$
by the commutator, with $\mathbf J_e$ the whole vector force. The path sum is bounded by monotonicity of path distance and the $r^{-3}$ decay. Since $\sum |K_e|\le C L$, we have $\|\mathcal V\mathcal J\|_k\le C(1+L\sqrt{k/\beta})$. Integration by parts and Hölder now give $\|\mathcal J\|_{2k}^2\le (2k-1)\|\mathcal V\mathcal J\|_k/(2\beta)$.

For even $q$ take the largest dyadic $L\le\delta_1(\beta/q)^{1/4}$ with $\delta_1$ small. Below $L=16$ the chord ceiling suffices with enlarged constant. For all dyadic $r\le L$, (248) in its bare version gives $S_{32r}\le C(32\delta_1 r/L)^{a_0}$ off failure of probability $\le\exp[-c\beta(32\delta_1 r/L)^{a_0}]$ by Markov with a sufficiently large $C$. After the union the $L^q$ norm of failure is $O_N((q/\beta)^N)$ for each fixed $N$, by $\beta(32\delta_1/L)^{a_0}/q\ge c(\beta/q)^{1-a_0/4}$. On success the central chord is bounded by twice its imaginary norm. If $M_q$ is the largest $L^q$ chord norm within $32L$, the bracket in (254) has norm $\le C r M_q$. Cauchy on a shell uses its $O(r^4)$ points and the bound on $S_{32r}$ for the first factor. Thus its contribution to (255) is at most $C(32\delta_1 r/L)^{a_0/2} M_q$. The cutoff term costs $C L^{-2}$ and the force $C\sqrt{q/\beta}$. Choose $\delta_1$ so the shell sum including colors costs at most $M_q/2$. This gives the central bound $C\sqrt{q/\beta}+M_q/2$. Iterate on expanding boxes $O(1+\log\beta)$ times, ending with the chord ceiling. The extra clearance $O(L(1+\log\beta))$ fits alongside the bare pressure radius in $C(1+\beta)^{1/3}$. This proves the moment assertion by even rounding, and summing the series using $k!\ge(k/e)^k$ proves the exponential. All integrations by parts were in the ordinary free region.

### 5.3 Averaging strips with the true walls

Use
$$
 D_0=\lfloor\beta^{247/1000}\rfloor,\qquad
 L=\lfloor\beta^{253/1000}\rfloor .
$$
Choose an auxiliary root $w$ uniformly on $[-D_0,D_0]^4$ around the target zero. Use ordered paths from $w$ with direction 0 **last**. Then $A_{(0,0)}=1$ exactly for the edge from zero to $\hat0$, even when it cancels an inverse step. This choice preserves the original transported difference of the heads. The random root is only a test average for (255).

For every dyadic shell $1+|x|_\infty\asymp r$ up to the cutoff, including its bounded halo, I get
$$
 \left(\frac1{r^4}\sum_{x\ {\rm in\ shell}}
       E_{w,U}|1-A_{(x,\mu)}|^2\right)^{1/2}
                  \le C\beta^{-253/1000}.
 \tag{256}
$$
For $r\le D_0$, use the direct path sum and (253), at most $C D_0/\sqrt\beta$. For $r>D_0$, commuting the last edge to its position costs at most three rectangles of width one and total length $O(r)$. Split these at grid walls into at most $C(1+r/B)$ closed-cell rectangles. A width-one interval in the other direction always fits some cell. Choose consistently on tangential walls. The chord is bounded by the sum of the rectangle chords by telescoping. In the whole patch of radius $C L$, every cell has actual energy $\le T$ except on probability $O(\operatorname{poly}(\beta)e^{-c B})$. A larger sum forces one face above $c B/\beta$ in squared chord by counting, and (253) applies. On failure use the ceiling for the original chord. In using (243) for a given rectangle remove all other good tests, keep the cell test, and condition on its actual boundary. No independence of the rectangles is required. The linear contributions sum in $L^2$ to at most $C r/\sqrt{\beta B}$ by Cauchy on the lengths. The remainders sum to $C r B^{-2}/\sqrt\beta$.

It remains to bound the first term of (243). Each visited plaquette in a strip has three coordinates selected from the corresponding coordinates of $x,w$, up to a fixed unit shift. The fourth runs in an interval of length at most $C r$, with no repetitions on that strip. For each specified face the fraction of pairs $(x,w)$ using it is bounded by $C D_0^{-3}$, since the three fixed coordinates constrain three independent coordinate choices in the enclosing product boxes. This bound also holds with counting on $x$ divided by $r^4$ instead of the exact shell cardinality. In particular it is at most $C r D_0^{-4}$. Cauchy for the sum over the $O(r)$ faces and (252) bound its joint root-mean-square by
$$
 C r D_0^{-2}
    \left[(C r/L_*)^{15/8}+\sqrt{\log\beta/\beta}\right].
$$
For the leading term the worst exponent is
$253/1000-494/1000-(7/1000)(15/8)=-0.254125$.
The fluctuation exponent $253/1000-1/2-1/48$ is smaller. For all these shells $C r\le l_0$ eventually. This proves (256). In particular the argument did not replace an actual field by its grid minimizer in a Wilson expectation.

### 5.4 Centering before taking the error

Apply (255) with $j=1$ to the test $h$ equal to the $kl$ face at $\hat0$ minus the one at zero. Multiply by $P_a=F_{01}^a(0)$, then sum over three colors and multiply by eight. The chosen transport makes the left side exactly $E_h(0)$, with $h$ now denoting the head on that side. In (254), $P_a$ and each local face chord have $L^4$ norm $O(\beta^{-1/2})$ by (253). The link factor is estimated by (256), averaging over the shell and $w$. The shell kernel is at most $C r^{-4}$. Hence the nonlinear errors sum in absolute expectation to at most $C\beta^{-1-253/1000}\log(2\beta)$. The cutoff error costs $C/(\beta L)$.

For the force term integration by parts gives $(2\beta)^{-1}\sum K_e E V_e P_a$. The derivative directly on the central square gives its signed incidence plus error bounded by the sum of its four framed link chords, by telescoping. Their mean is $O(D_0/\sqrt\beta)$ by the short-strip bound. Differentiating its base frame now contributes an extra commutator, at most $2|F_{01}(0)|$ for each occurrence along the path from $w$ to zero. The sum of $|K_e|$ on that path is bounded by a constant since its distance to zero decreases by one in the 1-norm. Thus the additional expected error after the factor is $O(\beta^{-3/2})$. With $G$ the infinite-lattice inverse kernel and $p_*$ the unit 01 face at zero, we obtain
$$
 E E_h(0)=\frac{12}{\beta}\langle\delta(G*h),\delta p_*\rangle
                   +O(\beta^{-1.253}\log(2\beta)).
$$
The cutoff agrees with the untruncated kernel at the tested incidences. The 123 contact vanishes by disjoint edge directions. The 112 contact is identical at the ordinary and conditional starts. Subtract the original centering to obtain
$$
       |E\psi_h(0)|\le C\beta^{-501/400}
 \tag{257}
$$
at every ordinary exterior with the free clearance, using $\log(2\beta)\le C\beta^{1/2000}$. This includes every ordinary annular prefix, shell trial and fixed annular charge cut with a defined posterior. It does not estimate the site under the large source inside its own support.


## 6. Joining two actual boundary laws after integrating the small boxes

Let $t,t'\in[0,1]$. The new estimate is
$$
       \operatorname{osc}_{o,h'}\log\frac{Z_t(h')}{Z_{t'}(h')}
       \le A_\beta=C n R^3 \beta^{11/50}.
 \tag{258}
$$
The oscillation holds for the same core and sources with arbitrary remote evidence and exteriors, including the ordinary and tilted likelihoods of extremely rare histories. In particular the constant does not contain a reciprocal record probability. All evidence changes and extra factors must miss a padded free slab. Here that slab is strictly between the support through $R/2+O(1)$ and readings starting at $R+1$. The argument does not approximate a partition by its value at a typical source field.

### 6.1 Local frames for the smoothed field

Take $l$ dyadic, comparable to a sufficiently small fixed multiple of $L_*$ and divisible by $B$. In the region of radii $.6R$ through $.9R$ about one core, take the smoothed field from §3. At every grid vertex in this region (248) makes the energy of a half-side $8l$ patch smaller than $\varepsilon_0$ outside probability $e^{-c\beta}$, by the choice of multiplier. It applies to the field drawn **before** holding the slab boundaries, with either tilt. Its test boxes lie in ordinary free space.

Take a mesh of spacing $l$ on the same grid, and for each mesh point $i$ use a vertex gauge $g_i$ on its patch from (249). On failure use the identity gauge. The gauges can be chosen measurably by compact selection as in §3, using the closed constraints in (249) on the successful patches. Write $V=U^\#$. Then
$$
 E\sum_{e=(x,y)\ {\rm in\ patch}}
        |g_i(x)V_e-g_i(y)|^4\le C
$$
by (249) and the fourth-power ceiling on failure. The estimate is per patch. No union over all patches is taken.

Use real tent weights on the mesh with support at most $2l$ and normalized sum of squares one at each vertex (divide by the local square-sum norm, bounded above and below). Their successive differences are $\le C/l$ and overlap is bounded. With independent standard Gaussian quaternions $\eta_i$ put
$$
 G_x=\sum_i w_i(x)\eta_i g_i(x),\quad
 \rho_x=\min(1,|G_x|),\quad g_x=G_x/|G_x|,\quad
 \Delta_e=G_x V_e-G_y,\quad v_e=E_\eta|\Delta_e|^2 .
$$
Null zero values may be assigned arbitrarily. The cut below stays well inside the region of definition. Conditional on the field each $G_x$ is standard Gaussian in four real coordinates. By the weight bounds and the fourth-power estimate, over the working region
$$
 \sum_e E v_e^2\le C R^4/l^4,\qquad
 \sum_p E D_p(V)\le C R^4/l^4 .
 \tag{259}
$$
For the first bound each $v_e^2$ is at most $C l^{-4}$ plus $C$ times the sum of local fourth powers, by bounded overlap. For the second cover by the mesh patches and integrate (248), or use the energy ceiling on each successful patch and $O(l^4)$ on failure. Restrict both sums to a fixed internal subannulus with all its needed patches, for example $.64R$ through $.86R$.

### 6.2 The taper and its price on a grid-aligned rim

Choose the inner radius $r_0$ uniformly among multiples of $B$ from $.69R$ through $.78R$ and the outer radius $r_0+4l$. Use the cubical annulus made of the closed grid cells between them. For a trial from the inside use $n_x=(|x|_\infty-r_0)_+$, and from the outside $n_x=(r_0+4l-|x|_\infty)_+$. Each trial uses its own smoothed field and frame. On its side, in the chosen gauge take
$$
       A_e=g_x V_e g_y^{-1},\quad
       t_x=(1-n_x/(l\rho_x))_+,\quad
       W_e=\exp(t_x\log A_e).
 \tag{260}
$$
Use any measurable shortest logarithm. Beyond $l$ layers the field is one in these coordinates. There is a full middle region of unit links. Undo the two gauges by a single assignment of vertex rotations matching both wall gauges and arbitrary in the middle. This preserves all face chords and matches both actual boundaries exactly, since the tangential wall links belong to the original grid. The rotation assignment need only match on the walls. It is not required to be smooth in the middle. The trial is for a partition lower bound, so it needs no Jacobian.

Here is the cost of this construction with only the summed estimate (259). For a square let $Q=l^{-1}+\max_{e\in p}|\Delta_e|$. If all taper coefficients at the four link bases vanish it costs zero. Otherwise choose a maximizing base $x$. We have
$$
       |1-W_p|^2\le C(D_p(V)+Q^4/\rho_x^4).
$$
For large $Q/\rho_x$ use the ceiling. Otherwise all four $\rho$ are comparable since neighboring lengths differ by at most $|\Delta_e|$. All link logs have norm $\le C Q/\rho_x$ by $|1-A_e|\le2|\Delta_e|/\rho_{\rm base}$. Comparison to the maximizing base, using $n_x<l\rho_x$ and layer differences at most two, gives changes of $t$ at most $C Q/\rho_x$, even at truncation. The new linear part is the old one times $t_x$ up to $C Q^2/\rho_x^2$, with the same bound for the product errors. This proves the inequality.

For any corner $x$ and $0<u<1$, conditional Gaussian regression gives
$$
 E_\eta[1_{\rho_x>u} Q^4/\rho_x^4]
          \le C\left(l^{-4}+\sum_{e\in p} v_e^2\right)(1+\log(1/u)).
 \tag{261}
$$
The regression of $\Delta_e$ on $G_x$ has matrix squared Frobenius norm and independent residual trace each at most $v_e$. Its conditional fourth moment is bounded by $C v_e^2(1+|G_x|^4)$. Integrate the standard radial density proportional to $s^3e^{-s^2/2}$. This explains the logarithm and why a fourth inverse moment without any cutoff cannot be used.

For the minimum layer number $n$ of the bases on that side, use $u=n/l$ when $1\le n<l$. When $n=0$, split at $u=1/l$ and use the chord ceiling with probability $O(l^{-4})$ on its lower part. Sum over the bounded number of possible maximizing bases. For a fixed square the sum of these logarithmic weights over the possible $r_0$ is at most
$$
 C\left(1+\log l+\frac{1}{B}\int_0^l(1+\log(l/s))\,ds\right)
                       \le C l/B .
$$
This uses monotonicity, agreement of the grid periods, and $B\log l=o(l)$. Averaging over $r_0$ therefore gives the factor $C l/R$ for each square, including the $n=0$ cost and the original $D_p(V)$ term when used. From (259) the expected trial energy is at most
$$
                         C R^3/l^3 .
 \tag{262}
$$
This analysis is under the actual field, auxiliary Gaussians and an independent radius. It avoids any deterministic assumption that a particular slab has no rough place.

### 6.3 The four partition functions

Fix arbitrary exteriors $x,x'$ of the radius-$\lfloor.96 R\rfloor$ box. Write $I_t^x$ for the raw Wilson integral inside it with full core source $tS$ and its actual crossing factors. Draw two independent fields from the normalized laws of $I_t^x$ and $I_{t'}^{x'}$. Build both crossed trials using the **same** chosen pair of radii. By (262) and averaging, there is a fixed radius, allowed to depend on these two laws, for which at least half of the probability of the two pairs of wall data admits crossed minima of total energy $\le C R^3/l^3$. Indeed use Markov on the nonnegative sum of trial energies and then project to the walls. The condition on the two minima is measurable by compactness. This choice is internal to a pairwise numerical inequality. It does not select different ordinary deletion events.

On that set the ratio of the product of the two original slab integrals to the product of the two crossed slab integrals is at most
$$
  \exp\{ C R^3(\alpha l+\beta/l^3)\}.
$$
Use (245), dropping the nonpositive original minimum terms after absorbing $C\alpha$, and retaining the crossed minimum terms with coefficient $(1+C\alpha)\beta$. The two identical powers of $G_B$ cancel exactly. All faces on a shared wall can be assigned to the slab, leaving no duplicate factors. Inside and outside Haar coordinates remain unchanged. Swap the two inner parts, taking their sources with them, integrate, and drop the restriction on the right. This gives
$$
 I_t^x I_{t'}^{x'}\le
 2\exp\{ C R^3(\alpha l+\beta/l^3)\} I_{t'}^x I_t^{x'}.
$$
The terms scale as $\beta^{-1/25+13/50}=\beta^{11/50}$ and $\beta^{1-39/50}=\beta^{11/50}$. Reverse the two parameters, and multiply at separated boxes after fixing the exterior of their union. Finally every ratio $Z_t/Z_{t'}$ is an average of the interior ratios under its **own normalized $t'$ law** outside those interiors. This proves (258), including arbitrary remote observations, held values, and annular indicators on supported data. There is no change to any likelihood normalization at the join.


## 7. The optimizer and the common-event test

### 7.1 Rates on the actual tree

Put $c_u=u(1-u)3^{-u}$, $0<u<1$, $c=c_{1/2}=1/(4\sqrt3)$ and $d_t=t(1+t)3^t$ for $t>0$. At each bit $r\in[1/3,3]$, $E_i r=1$, $E_i(r-1-\log r)=k$. The functions $1+uw(r-1)-r^{uw}$ and $r^{-tw}-1+tw(r-1)$ vanish with their first derivatives at one. Their second derivative ratios to $r-1-\log r$ are $uw(1-uw)r^{uw}\ge w c_u$ and $tw(1+tw)r^{-tw}\le w d_t$. Multiply the resulting conditional bounds through all bits. At genuine starts this yields $E e^{-uL+c_u H}\le1$ and $E e^{tL-d_t H}\le1$ since $a\ge0$. At restarts use zero new slack for the future and retain the actual incoming score separately.

Apply the first inequality with all weights one, zero slack and $u=1/2$. The realized log increments telescope to the difference of terminal and incoming log partitions, bounded by (258). Decrease the nonnegative entropy weights, restore the actual slack $\le A_\beta$ and then apply the entropy inequality. This gives
$$
 \log E e^{c H}\le(c+1/2)A_\beta,\qquad
 E_{\mathcal H} H\le (1+2\sqrt3)A_\beta+
               4\sqrt3\,D(\mathcal H\Vert P_{\rm start}).
 \tag{263}
$$
The law $\mathcal H$ must be compared to the ordinary law on the **same** record at that start. Jointly the initial slack vanishes. For
$$
 \eta_R=\frac{1}{4\sqrt3\,R^3\beta^{11/50}},\qquad
 \lambda_R=\frac{\beta^{501/400}}{R^5}
 \tag{264}
$$
we have $\log E e^{\eta_R H}\le Cn$. Under the true joint optimizer of cap $B_c=e^{\kappa R}$ at any rate the same holds, by Hölder with added log cost $\kappa R\,\eta_R/c$. This uses a cap on its own base. Each held ordinary moment follows independently, without a global-to-held cap transfer.

By (257), every ordinary prediction is bounded by $C_c nR^5\beta^{-501/400}$. With all bits included, summation by parts gives the convex average of completed predictions. The $R$ early log increments cost at most $R A_\beta$, plus the initial slack. For late site differences use the interface estimate of Free Interior §7.3. At an early entrance the direct product reference has centered log moment bound $t^2 v(f)$ with $v(f)=C\sum_e{\rm Lip}_e(f)^2/s$. Indeed, when twice the empirical sign means are within $1/256$ of the sphere on each link, the per-round negative log has Hessian between $1/9$ and 1 on the ball and radial gradient below $1/32$ at its spherical minimum. These follow from the gradient $(x_i-z_i)/(4-x_i^2)$ for twice-sign means $z$ and strong convexity from a nearest sphere point. Thus the rise on the sphere is between $1/32$ and one times squared chord. Cap integration gives a bounded moment of the exponential of a small multiple of $s$ times squared chord. Symmetrize by a second draw, use $(2k)!\ge(k!)^2$ in the even series, then expose independent coordinates successively.

The log tilt $V$ from this product to the ordinary posterior costs $v(V)\le C n R^{-5}$ and the interior prediction costs $v(f)\le C_c n R^5$. Use six faces, $O(nR^3)$ links, per-link chord constants $12\beta,C_c\beta R^5$ and factorization of disjoint insides at the exact interfaces. Cauchy against the log tilt and Jensen on later evidence give the conditional centered late log moment bound $C_c nR^{-5}(1+t^2R^{10})$. For the centering, the tilt entropy is $\le4v(V)$ by the log moment secant at one and two, so the mean shift costs $\le4\sqrt{v(V)v(f)}$ by the entropy inequality. Use zero auxiliary increments at irregular entrances. At $2\lambda_R$ the $R$-layer log cost is $O_c(nR^{-4}(1+\beta^{501/200}))$. Irregularity has probability $O(nR^4)e^{-c's}$ by conditional sign concentration, absorbing the scaled absolute late ceiling $O_c(nR\beta^{501/400})$ in the exponent. At an arbitrary incoming history keep the first incomplete layer separately by (257), using fresh concentration only for subsequent layers. Since $\lambda_R (R+1) A_\beta=O(n\beta^{589/400}/R)$,
$$
                      E e^{\lambda_R U}\le D^n .
 \tag{265}
$$
This holds also at any fixed multiple of the rate with changed base, including under $P^Y$ with its original $b_*$. A future score uses its actual incoming mean and partition, and any separately carried preceding score multiplies the bound by its exponential.

### 7.2 The signed integral and the optimizer's shift

For a charged fresh block use the actual ordinary and tilted link laws $\mu,\mu_1$ at its parent and ordinary posterior $\sigma$ after its early word. For raw trial $g$,
$$
\begin{aligned}
 l(g)&=\log(d\mu_1/d\mu)(g)=\log\nu_{0,h',g} e^S-\log Z_1(h'),\\
 F(g)&=w(\nu_{0,h',g} X-m(h')-l(g)),\\
 \Delta&=\sigma F-w(\log\sigma e^l-\sigma l).
\end{aligned}\tag{266}
$$
The last line is the actual word increment, by the ratio of the two integrated direct likelihoods. With $T_g$ the six-face log-weight derivative, $|T_g|\le12\beta$, the uncut derivative is
$$
 \partial F=w\left(\operatorname{Cov}_{0,h',g}(X,T_g)
                 -\int_0^1\operatorname{Cov}_{t,h',g}(S,T_g)\,dt\right).
$$
Both terms use the same trial, evidence and simultaneous path, including on short closures.

Write $T_B$ for the exponential to $\log B$ continued by its tangent. Jointly put $Z=\lambda_R U$ and $h_*=\min(B_c,e^{Z-c_*})$, $E_0h_*=1$. The actual shift occurs at **every** parent $z=\lambda_R U_{\rm prev}-c_*$. With $\Phi=E_0h_*(Z-\log h_*)$, pointwise maximization and (265) give
$$
 E_0 T_{B_c}(Z-c_*)=1+\Phi-c_*,\quad
 \Phi\le n\log D,\qquad -2\|Z\|_\infty/B_c\le c_*\le\Phi .
$$
For the lower shift bound use $E_0Z\ge0$, $E_0\log h_*\le0$, $|c_*|\le\|Z\|_\infty$ and saturation probability at most $1/B_c$. The raw price is
$$
\begin{aligned}
 \mathcal R(z)&=\int[T_{B_c}(z+\lambda_R F)-T_{B_c}(z)]d\mu\\
 &=\lambda_R T'_{B_c}(z)wD(\mu\Vert\mu_1)\\
 &\quad+\int[T_{B_c}(z+\lambda_R F)-T_{B_c}(z)
                        -\lambda_R T'_{B_c}(z)F]d\mu .
\end{aligned}\tag{267}
$$
The word price is nonnegative and no larger by conditional Jensen. Conversely on regular signs $\log\sigma\exp[\lambda_R(F-\Delta)]\le C_c[\lambda_R^2\beta^2(nR^5+1)^2+\lambda_R\beta^2]/s$ by the one-link bound including its ordinary prior, the six-face derivatives and (266). Concavity of $v\mapsto T_B(\log v)$ and $T_B(z+a)\le e^a T_B(z)$ for $a\ge0$ bound each expected raw child by this exponential factor times the word child. Each expected word child is bounded by the terminal tangent expectation by submartingality. Summing over $O(nR^4)$ blocks incurs relative cost $O_c(nR^{-4}(1+n^2\beta^{501/200}))$, plus cap times polynomial times $e^{-c's}$ for irregularities. Telescope and drop the initial tangent to obtain
$$
          \sum_i E_0\mathcal R(\lambda_R U_{i-1}-c_*)
                      \le1+n\log D+o(1).
 \tag{268}
$$
The parent slope is not being identified with $E_0[h_*\mid h']$. The true optimizer's plus probability is $p E_0[h_*\mid h',+]/E_0[h_*\mid h']$ and it pays KL to $p$ on every bit, including the late ones. For the local zero-shift budget of (126) take $z=\log D_\pi(Y)+\lambda_R U_{\rm prev}^Y$, where $D_\pi$ is the exterior-prior mixture density of $Y$ relative to its ordinary marginal. Integrate (265) conditionally on $Y$ then use $E_0D_\pi=1$. Since $|\log D_\pi|\le C\beta R^3$ by the crossing faces and both normalizations, the irregularity estimate still applies. This gives a uniform local constant. The rate in (268) still vanishes.


### 7.3 An equivalent first-passage test using only the exact-layer likelihoods

This reduction of (231) needs **no site bound**. At one origin let $\mathcal L_j$ be the exact chronological layers through $j$ and put
$$
 A_j=e^{-b_*}Q_{2R-j,\mathrm{inside}} e^S,\qquad
 A_0=e^{-b_*}Q_W e^S .
$$
Here the kernel at $j\ge1$ is the normalized ordinary conditional inside the ball of radius $2R-j$, evaluated at its actual first exterior layer. Thus $A_j$ for $j\ge1$ is a function of the read layers only. Under each $Q_W$ this sequence is a positive martingale with $A_0\le1$ by the tower rule. At this step $Y$ is integrated out, since an initial value conditional on $Y$ need not be at most one.

For each integer $k\ge1$, let $\tau_k$ be the first $j\ge1$ with $A_j\le e^{-k}$, or $R+1$ if none. Set
$$
 D_{\rm hit}=\sum_{k\ge1}\frac{R+1-\tau_k}{R},\qquad
 L_{\rm ex}=-R^{-1}\sum_{j=1}^R\log A_j .
 \tag{269}
$$
The first sum is finite by (258). It averages the integer parts of the running maximum positive log deficits. Consequently $L_{\rm ex}\le D_{\rm hit}+1$. For the other direction there is a variable $J_*$ with
$$
 D_{\rm hit}\le 2L_{\rm ex}+J_*,\qquad
 \sup_W Q_W(J_*>s)\le C e^{-s/4}\quad(s\ge4).
 \tag{270}
$$
After a hit of $k$, the conditional probability of ever returning to $A_j\ge e^{-k/2}$ is at most $e^{-k/2}$ by the maximal inequality, including any overshoot. Let $K_*$ be one plus the largest hit level followed by such a recovery, using zero as maximum for no recovery. Then $\Pr(K_*>s)\le C e^{-s/2}$ by summing a geometric series. Also $Z_*=\max_{j\ge1}(\log A_j)_+$ satisfies $\Pr(Z_*>s)\le e^{-s}$. Whenever the integer running deficit is at least $K_*$, it is bounded by twice the current log deficit. Otherwise it is at most $K_*$. Take $J_*=K_*+2Z_*$ and split the tail at halves. This incurs no factor $R$ and needs no exterior net.

Here are the rate and record conversions, for a single common ordinary deletion and the already normalized held laws.

1. On the same event, a restricted moment of $H$ at $\eta$ gives one of $L$ at $t\eta/(\eta+d_t)$ for any $t>0$. Conversely a restricted moment of $L$ at $\lambda$ gives one of $H$ at $c_u\lambda/(\lambda+u)$. Use Hölder with the two supermartingales of §7.1.
2. Compare $L$ to $\widehat L=b_*-R^{-1}\sum_j\log Z_1(h_j^f)$ at full noisy completions. For the log interior integral $f$ on an exact interface, separate chord constants are $24\beta$ by the six faces. Its proxy and the log tilt proxy at $s$ are $C R^{-5}$. On each regular entrance Jensen for positive and negative powers of the later conditional exponential gives conditional log moments of $\pm t(\log Z_1(h_j^f)-\pi f)$ bounded by $C(1+t^2)R^{-5}$ for $t\ge1$, with $\pi$ the direct product reference. The early endpoint differs from $\pi f$ by $O(R^{-5})$. Use $t=R^3$ and threshold $C_A R^{-2}$ for failure $O(e^{-A R})$ for arbitrary fixed $A$ with sufficiently large $C_A$. Do the selection first under $P^Y$ and integrate ordinary $Y$. For all $W$ the first early log compares to the same reference within $C R^{-5}$. At subsequent endpoints condition on the completed first interface. The inside evidence then has the same conditional kernel for all starts. Integrating all the other links gives the first-interface posterior a log tilt of separate constants $\le12\beta$ over its direct likelihood, since every bit on that interface has been included directly. The conditional interior log quotient still has constants $\le24\beta$ with all subsequent evidence included. At $s_f$ the comparison is $O(R^{-9})$ per later endpoint. Thus on a single event the accumulated difference is $O_A(1/R)$ uniformly. We have only changed which increments are summed.
3. At the terminal record, on full regularity, compare $L_{\rm ex}$ to $\widehat L$ under the posterior of the field, also when $Y$ is additionally given. The direct product proxy for the averaged exact log function is $O(R^{-10})$ since each link occurs once with coefficient $1/R$. The log tilt of this product costs $O(R^{-8})$. The reference mean differs from $\widehat L$ by $O(R^{-9})$. This proves bounded conditional exponential moments of either sign of the difference at every fixed rate. From a field event retain regular records where its ordinary probability conditional on $Y$ and the word is at least half. The conditional inside law is common to all $W$. Conditional Cauchy costs four times the negative-error exponential bound. Conversely retain fields where the successful regular record has channel probability at least half and use the positive-error bound with factor two. Ordinary loss at most doubles plus irregularity each way. To keep just $Y,\mathcal L_R$ condition an outer-local field event onto them and retain conditional probability at least half. This is again a common kernel and costs factors two.
4. By (270) and Cauchy, a restricted moment of $L_{\rm ex}$ at $\lambda$ gives one of $D_{\rm hit}$ at $4\theta\le\lambda$, $2\theta<1/4$. In reverse use $L_{\rm ex}\le D_{\rm hit}+1$. These implications are for existence of a fixed positive rate. No fixed unit-rate transfer is asserted.

Let $P_0$ now be the ordinary law of $Y,\mathcal L_R$ and $D_W$ the normalized density of $Y$ at $Q_W$ against its ordinary marginal. The density on this entire selection space is $D_W(Y)$ by conditional independence. At one fixed label set
$$
 u_s(Y)=P(D_{\rm hit}>s\mid Y),\qquad
 \mathfrak D_R(s)=\sup_\pi E_0\!\left[u_s(Y)
                         \min(e^{\gamma R},D_\pi(Y))\right] ,
 \tag{271}
$$
where $D_\pi=\int D_W\,d\pi$ for a prior on actual exteriors. The required tail test, up to strict rate slack, is
$$
     \mathfrak D_R(k)\le C e^{-\zeta k}
        \qquad (k=0,\ldots,R).
 \tag{272}
$$
Use fixed $C,\gamma,\zeta>0$ and the same order of onsets as in §1. For necessity split on a common event with ordinary loss $C_\delta e^{-\gamma_0R}$ and restricted moment at $\theta>0$. The two costs are $D_0 e^{-\theta k}$ and $C_\delta e^{-(\gamma_0-\gamma)R}$. Choose $\gamma<\gamma_0$, $\zeta<\min(\theta,\gamma_0-\gamma)$. The clipping here is applied to the **mixture density**. In particular one must take the supremum after forming the expectation.

For sufficiency let $A_k'=\{D_{\rm hit}>k\}$. Minimize over $0\le g\le1$ the functional
$$
 e^{\gamma R}P_0[1_{A_k'}(1-g)]+\sup_W E_0[1_{A_k'}gD_W].
$$
Its minimum is exactly (271). For fixed prior minimize pointwise. For the interchange use weak-star compactness of the unit order interval in $L^\infty(P_0)$ and finite-dimensional separation. Each affine test is continuous since its density is integrable. An impossible simultaneous bound is excluded by some finite family by compactness. Separate its compact convex image from the orthant of simultaneous upper bounds. The separating weights are nonnegative and can be normalized to a prior. The objective attains its infimum by lower semicontinuity.

On $A_k'$ retain $g\ge1/2$, and retain all outside. This deterministic threshold costs at most twice each allowance, even with atoms and no independent coin. Intersect over the finite labels and $k\le R$. Delete $A_R'$ entirely, since its ordinary probability is at most $C e^{-\zeta R}$ using the ordinary exterior prior. The total ordinary loss is $O(e^{-\gamma R}+e^{-\zeta R})$. Under every actual exterior the surviving tails are bounded by $2C e^{-\zeta k}$ for $k<R$ and vanish thereafter. Summing gives a restricted exponential at $0<\theta<\zeta$ with base at most $1+2Ce^\theta/(1-e^{\theta-\zeta})$. This proves sufficiency. The construction preserves no prescribed finite atom budget exactly. It pays an explicit factor two.

The entropy input of (231) can therefore be tested via (272), using only the ordinary first-passage probabilities and the real sampling law of the outer layer. The equivalence to the original $H$ in that equation uses the $O(\beta^2 R^{12-M})$ uniform proxy error of (226)–(227) at any **fixed** blocking depth and $M>20$. Alternatively the argument here starts directly at (239) and needs no block insertion. The clipped quantity would detect a failure from any sequence of priors with overlap $e^{-o(k)}$ for $k\to\infty$, $k\le R$, for every positive permissible $\gamma$. A large KL alone supplies no such sequence. Equation (258) gives $D_{\rm hit}\le A_\beta$ at one origin, which is still larger than the test range.


### 7.4 Stopping, the hard charge cut and survival denominators

Use the original fixed cut in the base annuli $R+1,\ldots,2R-1$. For all contained closed side-$k_c$ vertex cubes, $k_c=\lfloor R/8\rfloor$, sum the six $D$ per base in their lower $k_c^4$ boxes. Put $v=6k_c^4$, $T_c=48((8+6\log50)/6+4)v/\beta$ and $J=\prod_C1_{D_C\le2T_c}$. Root 1690 gives ordinary lower failure $\Pr(D_C>T_c)\le e^{-4v}$ using $4\mid N$ and $\beta\le N$. With identical internal data held, changing a cube exterior costs at most $a_c=48\beta[(k_c+3)^4-(k_c-1)^4]$ in log normalized density by crossing incidences. Stop when the ordinary conditional expected count of lower failures exceeds $e^{-v-a_c}$. The maximum inequality gives common loss $\le n(4R+1)^4 e^{-3v+a_c}$ per chronology, allowing the finite union for the exact, noisy and augmented records. Conditional comparison at fixed outer data and then mixing gives probability $\le e^{-v}$ of failing the upper cut for every $t,W$ on the retained histories. The source misses the charge box. In the exact comparison keep pins in that box identical and integrate over the remaining links. The additional exterior pins at radius $2R+1$ and beyond miss the tested cubes. The estimates of §§2–6 are made in free patches missing the cut. They do not require differentiating through the stopping rule.

At a cut prefix the correction to $\log Z_t(h')$ is $\log\nu_{t,h'}J-\log\nu_{0,h'}J$. Subtract also the incoming correction for continuations. Recompute $b_*$ at the changed starts, with the local supremum. The word sampling factor is $\nu_{0,h'}J/P^o J$ and the mean changes by at most $\operatorname{osc}(X)e^{-v}$ on success. There is a similar conditional factor with $Y$ held. Bit KL changes by $O(e^{-v})$ on the compact probability range. Polynomial counts and the actual cap fit these errors, including the failure cost for capped tangents. Restricted moments are compared after intersection with the stop. This permits the incoming calculations and (269)–(272) on the original uncut law followed by return to the physical cut, without assuming that the cut factorizes at each intermediate radius.

For a bounded number $m_0$ of moving shell trials, remove their direct likelihoods only inside the conditioned quotient. Comparing all fixed values before mixing costs $\le e^{48m_0\beta}$. The derivative of a normalized cut mean has the additional term
$$
 -\frac1{\nu_z J}\sum_C \nu_z\left[
 \left(f-\frac{\nu_z(fJ)}{\nu_z J}\right)
    \delta(D_C-2T_c)(\partial D_C)J_{\ne C}\right]
 \tag{273}
$$
besides the inside derivative and centered log-score covariance. Here $\nu_z$ is the uncut normalized conditional. Use the difference of the two normalized fluxes for a log quotient. To recall the density bound, choose two free outgoing interior links $x,y$ of a cube sharing one plaquette. Its charge conditional on the rest has form $d-2(x\cdot Oy+a\cdot x+b'\cdot y)$ with $O$ orthogonal. The pair density is $\le C(1+\beta+s_f)^3$ by integrating at a maximum using the Hessian bound of its log on a six-dimensional ball. At the surface put $d_y=|Oy+a|$, $u=(d-2b'\cdot y-2T_c)/(2d_y)$. The angular slice factor for $x$ is
$1_{|u|<1}\sqrt{1-u^2}/(\pi d_y)$ by the Haar semicircle and the slope $2d_y$. The integral of $1/d_y$ is bounded uniformly in $a$ by inverse-chord integrability in dimension three. If the surface is reachable within one by changing the trials and this pair, the lower failure holds for all these values since $T_c>1+24(m_0+2)$ eventually. Thus the slice costs at most $C\|f\|_\infty(1+\beta+s_f)^3 e^{48m_0\beta-v}$ and $|\partial D_C|\le12$ per unit trial rotation. Distinct translates have ties of zero slice mass. In a protruding base layer of the second take two parallel normal links one transverse unit apart and absent from the first, away from the first slicing pair. The second equality has a nonzero linear coefficient in one of them almost everywhere in the other. Telescope the indicators and use the polar displacement bound $C|\Delta z|/d_y$ to justify (273). No interval mass has been interpreted as boundary density.

Both physical tests use **restricted** integrals. For a requested conditional integral given success one must divide by $Q_W(G)$ on the correct augmented experiment. The boundary comparison gives
$$
 e^{-C\beta R^3}\le dP_W/dP_0\le e^{C\beta R^3}
$$
on the record by counting the intersecting boundary faces, paying the normalization and mixing. The prefix chain KL is the expectation of the sum of its actual transition KLs, or just the initial $Y$ KL if $Y$ is included. The example (206) already attains order $\beta R^3$ on noisy words at the second full layer. Binary projection only gives $Q_W(G^c)\le (D(P_W\Vert P_0)+\log2)/\log(1/P_0(G^c))$ or its binary-inverse refinement. At the worst exteriors this is vacuous for loss $e^{-\gamma R}$. The hard stop above is different since $v$ has order $R^4$, dominating even the boundary comparison twice. If a score has ceiling $C_R$, deletion of mass $v'$ under a particular law costs up to $v'e^{\lambda C_R}$ in its exponential, or $(E e^{tU})^{\lambda/t}(v')^{1-\lambda/t}$ at a proved $t>\lambda$. No such fixed higher moment is supplied by (265).


## 8. The newer one-step random frames

This section concerns [§11.12 of the revised recursion](https://github.com/edwinboston1-svg/III/blob/a80cc304ac2e77608b411aab11e5dc38f9b56d63/DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md). It is a **separate** blocking kernel. Equations (257)–(272) were proved without inserting it. Use side $L$ a power of two, coarse sites $y$ in $L\mathbb Z^4$, embedded patches $B_y$ of sup radius $3L/2$, and inner patches $b_y$ of radius $L/2$. The frame law on each patch is proportional to
$$
 e^{-\mu Q_y(U,s)},\quad Q_y(U,s)=\sum_{e=(x,x')\subset B_y}
                |s(x)^{-1}U_e s(x')-1|^2 .
$$
For $\ell=(y,y+L\hat\nu)$ take the weighted straight transports $s_y(z)^{-1}U(z\to z+L\hat\nu)s_{y+L\hat\nu}(z+L\hat\nu)$ for $z\in b_y$. Their mean is $M_\ell$, with product weights half at ends normalized to sum one. The row density is
$$
 \frac{\exp(2a M_\ell\cdot V_\ell)}{\int\exp(2a M_\ell\cdot v)\,dv}
 =\frac{\exp[-2a(|M_\ell|-M_\ell\cdot V_\ell)]}{z(a|M_\ell|)}
 \tag{274}
$$
with $z$ of §5.2. These two denominator conventions differ by $e^{2a|M_\ell|}$. They cannot be interchanged with the numerator unchanged.

### 8.1 Global stability of the least frame

For **any** cube with $E\le\varepsilon_0$ after decreasing the absolute ceiling, a minimizing frame $s_*$ is unique up to right multiplication by a single unit quaternion. In fact for every unit-valued $r$ on its vertices
$$
 \frac34\|dr\|_2^2\le Q(U,s_*r)-Q(U,s_*)\le \frac54\|dr\|_2^2 .
 \tag{275}
$$
To prove it take the frame from (249), so $A=s_*^{-1}U s_*'$ in edge notation. For $A_e=a_e+v_e$ with $v_e$ imaginary the exact difference is
$$
 \sum_{e=(x,x')} a_e |r(x')-r(x)|^2-
  2\sum_e \operatorname{Re}\left(\overline{r(x)}\,v_e
                                      (r(x')-r(x))\right).
$$
The second term allows subtraction of the arithmetic mean of $r$ in the first slot by $\delta v=0$. It costs at most $2\|r-\overline r_{\rm av}\|_4\|v\|_4\|dr\|_2\le C\sqrt E\|dr\|_2^2$ by §4.1. Here the mean symbol denotes the vector average, while the bar in the displayed product is quaternion conjugation. Also $\max |1-a_e|\le C E$. This proves (275), including minimality and the equality criterion on a connected graph. The Hessian at this frame is between $3/2$ and $5/2$ times the Dirichlet quadratic form, with precisely the constant-rotation null space. The linear variation of the Coulomb equation under infinitesimal link rotations $\dot U$ has right-hand side a divergence of a field of norm $\le\|\dot U\|_2$. Testing the linear equation on the mean-zero infinitesimal frame and using the coercive pairing in §4.3 gives $\|d\dot r\|_2\le C\|\dot U\|_2$. The constants in these comparisons are independent of side. This does not bound the pointwise derivative of the minimizing **fine field** at fixed coarse values.

The gap also gives a frame-law estimate with cancellation of its minimum. Let $m_e$ be the number of edges of the frame cube and $F(r)=\sum |dr|^2$. For the genuine frame law
$$
        \Pr(F(r)>u\mid U)\le C^{m_e} e^{-3\mu u/8}.
 \tag{276}
$$
Indeed sandwich the numerator and denominator by (275). For the numerator drop to a spanning tree at stiffness $3\mu/8$, gaining $e^{-3\mu u/8}$. For the denominator integrate independent small rotations at each vertex about the identity with radii $c(1+\mu)^{-1/2}$. To avoid charging a spurious constant mode, first fix one root by right translation, leaving $n_v-1$ free vertices. The lower bound is $(c'(1+\mu)^{-3/2})^{n_v-1} e^{-C m_e}$. The tree integral is $z(3\mu/8)^{n_v-1}$, bounded by $(C'(1+\mu)^{-3/2})^{n_v-1}$ by the semicircle integral. This proves (276) with the actual frame partition. It applies on small-total-energy patches. A pointwise polylogarithmic face threshold alone does not imply that premise on the growing patch.

### 8.2 A two-sided energy estimate for the first classical step

Assume the coarse torus is large enough to embed all fixed neighborhoods below, for instance sides at least 32 in coarse cells. For the first step over the bare action define the deterministic quantity
$$
 \mathcal S_L(V)=
 \inf_{U,\ s_y\in\arg\min Q_y(U,\cdot)}
  \left[\sum_p f_p(U)^2+
       2\sum_\ell(|M_\ell|-M_\ell\cdot V_\ell)\right].
$$
The minimum is attained by compactness and continuity of the minima in $U$. I obtain for uniform small **coarse face** ceiling $\max f_P(V)\le t_0$ with an absolute $t_0$,
$$
        c\sum_P f_P(V)^2\le\mathcal S_L(V)
                             \le C\sum_P f_P(V)^2 .
 \tag{277}
$$
The lower bound holds for arbitrary $V$. Here the starting energy is Wilson's own. An arbitrary effective input cannot be inserted in the right side of its definition without a separate comparison.

For the lower bound an ordered path frame from a uniformly chosen vertex of a patch of $n$ vertices per side has expected energy $\le 3 n^2\sum f_p^2$. Indeed the strip for a final edge contains at most $3n$ squares. A square in the plane $i,k$, $i<k$, fixes the last $4-k$ start coordinates (axes labeled 1 through 4). It occurs for at most $n\cdot n^{4-k}$ edges at those starts. Averaging gives multiplicity $\le n$. Use the **inverse** of the transport from the start for $s$ in the displayed convention for $Q$. This gives the same upper bound for the least frame.

For a coarse square take the common intersection of the four frame boxes. It contains the four inner patches. The relative functions $r_{ij}=s_i^{-1}s_j$ on it have link differences bounded by the sum of the two frame residual chords. Thus each differs from its own mean in normalized $L^2$ by at most $C L^{-1}(\sqrt{Q_i}+\sqrt{Q_j})$, by Poincaré and volume $\asymp L^4$. On the straight lines from $b_i$ to $b_j$, the mean transport in frame $i$ differs from one by at most $C L^{-3}\sum_{e\subset B_i}|1-A_e|\le C L^{-1}\sqrt{Q_i}$. Each edge is used by at most $L$ starts of weight $\le L^{-4}$. Consequently $M_{ij}$ differs from $r_{ij}$ at a uniformly sampled common vertex in mean norm by at most $C L^{-1}(\sqrt{Q_i}+\sqrt{Q_j})$. The four relative values telescope at that vertex, with reverse edges inverted. The radial loss $1-|M|$ is bounded by the same comparison to a unit value, and
$|V-M|^2=(1-|M|)^2+2(|M|-M\cdot V)$.
Telescoping all four sides, squaring and summing over coarse squares proves the lower bound by bounded overlap of the patches and the least-frame estimate.

For the upper bound apply the construction of §4.2 to **coarse** $V$ on its real interpolating torus and set the fine links equal to $K(x,x')$ at spacing $1/L$ in coarse units. Choose unit sections at the fine vertices, the canonical ones at the coarse vertices. On the uniformly bounded coarse neighborhoods used here the same proof works with a bounded larger rectangle. Fix the paths there by shortest coordinate moves with reversal for reverse pairs. Distances involved are strictly below half the side. For the uses of $K$ at a distance greater than one, include all these paths in the rectangle for its local gauge. Let $e_y$ sum the coarse face chords within a fixed enlargement around $y$, for example sup radius 6. Every needed transport on that patch is within $C e_y$ of one in a common gauge. The gap and all triangle bounds follow locally when $t_0$ is sufficiently small. Changing sections transforms fine and coarse endpoints together, so global triviality of torus holonomies is unnecessary.

Every fine face in the patch has chord $\le C e_y/L^2$ by the two-triangle bound. This gives the required upper bound for the fine energy. For the reference frame $s_y^0(x)=K(x,y)$ the triangle with third vertex $y$ bounds each frame link chord by $C e_y/L$. Hence $Q_y(U,s_y^0)\le C L^2 e_y^2$, and the actual least frame has at most that energy. Let $r=(s_y^0)^{-1}s_y$. Its gradient has squared sum $\le C L^2 e_y^2$ by the two frame residuals. Poincaré implies normalized mean-square deviation from its mean $\le C e_y^2$. The arithmetic mean is within that root-mean-square distance of a unit value, so one permitted constant right rotation makes the normalized distance from $s_y^0$ at most $C e_y$ in $L^2$. Choose this rotation once per site, using the same choice for all incident rows.

In those reference frames a straight line from $z$ to $z+\hat\nu$ differs from the transport $K(y,y+\hat\nu)=V_\ell$ by $C e_y$ after fixed enlargement. To see this, join the successive steps from the common start with triangles of defect $C e_y/L$, and use two more bounded triangles for the endpoints. The actual aligned least frames change each mean by $\le C(e_y+e_{y+\hat\nu})$ by the preceding normalized $L^2$ estimate and the bounded weight ratio. Finally $2(|M|-M\cdot V)\le |V-M|^2$. Sum using $\sum_y e_y^2\le C\sum_P f_P(V)^2$ by bounded overlap. This proves (277).

In particular on a fixed-size coarse torus with $\max f_P(V)\le t$, every minimizer has fine root-mean-square chord $\le C t/L^2$. The same global mean-square bound holds on larger embedded tori by dividing (277) by the actual number of fine faces. The **constructed trial** has a pointwise $C t/L^2$ bound. The inequality for the **minimizer** is only mean square. Concentration into a small set of fine squares would be consistent with (277). Nor does minimality of each separate frame imply uniqueness of the minimizing fine field.


### 8.3 Probabilities at the actual bare end

First a statement for the original **unsmoothed** energy. Let $x=\log\beta$, $x^{-P}\le r\le 1$ for a fixed $P>0$, and $u>0$ fixed. Let $E_l$ be the entire original energy in a cube of half-side $l$. For a sufficiently small $b(u)>0$ and $l\le b(u)(\beta r^2)^{1/4}$,
$$
 \Pr(E_l>u r^2)\le \exp(-u\beta r^2/4).
 \tag{278}
$$
We require a surrounding free patch of radius $C(1+\beta)^{1/3}$ as in (248). The estimate is conditional on its arbitrary exterior and holds eventually uniformly in the indicated $r,l$. Its application below is in the free collar with all past evidence, held exterior, cut and any source $tS$ left where they were.

Enlarge $l$ to the next grid dyadic half-side, at least $B$, taking the center to be a grid vertex. Conditional on the grid, the ratio of cell integrals at $\beta/2$ and $\beta$ bounds the exponential moment of $\beta E_l/2$. Use (240) at both temperatures **with the same $B$**. All its proofs work with $\beta/2\ge B^{24}/2$ and a fixed factor in the error estimates. The Gaussian ratio costs $2^{3(3B+1)(B-1)^3/2}$ per cell. Shared faces must be subtracted once for each excess copy, also in the moment. With $l'$ the enlarged radius this gives
$$
 \log E[\exp(\beta E_{l'}/2)\mid\text{grid}]
  \le C(l')^4+(1/2+C\alpha)\beta S^\#_{l'} .
$$
Use (248) after averaging. Its cost is $\le C\beta^{1-a_0/100}$ since $l'=O(\beta^{1/4})$. This is $o(\beta r^2)$ even for the smallest admissible $r$, with a possibly very large onset. The volume term is $\le C'(b(u)^4\beta r^2+B^4)$. Choose $b(u)$ small, then apply Markov. This proves (278). Using the unsmoothed (248) alone at $l\asymp(\beta r^2)^{1/4}$ would give an error of order $\beta r^{a_0/2}$, which does not give this conclusion for $r\downarrow0$.

Now draw the §11.12 frames and rows. If $\mu L^2\ge\beta$, $a=\beta$ and $L$ is a fixed power of $x$ up to constants, a specified coarse square obeys
$$
 \Pr(f_V(P)\ge r)\le
 e^{-c\beta r^2}+4e^{C L^4-c\mu L^2 r^2}
                            +4\cdot 2^{3/2}e^{-c a r^2}.
 \tag{279}
$$
Use (278) at a small enough $u$ on a box containing the four frame patches. The least frames there have $Q\le C L^2 u r^2$ by the comb argument. By (275)–(276) deviations to $Q>2C L^2 u r^2$ cost the middle term, changing constants. For the individual $N_\ell=|M_\ell|-M_\ell\cdot V_\ell$, the moment of $a N_\ell$ is $z(a|M_\ell|/2)/z(a|M_\ell|)\le2^{3/2}$, including $M_\ell=0$. The square comparison of §8.2 forces one of the four $N_\ell\ge c r^2$ on the remaining event. This proves (279).

One may instead take the smaller clearance required in §11.12. Here are the details for $r=x^{-P_r}$. At dyadic $l=8L$, iterate the **bare** version of §3.1 first $j$ slow then $j'$ fast steps with
$$
 q_0^j(B_f+1)\le (1-\epsilon)u r^2/2,\qquad
 (8^4 f)^{j'} C_6(8^j l)^4\le1 ,
$$
using the smallest such nonnegative integers, $C_6=6\cdot4\cdot3^4$. The deterministic endpoint plus the constants cost at most $(1-\epsilon)u\beta r^2/2$. The log cost of the random terms is at most $C_\epsilon(8^{j+j'}l)^4$ by Hölder and the bare pressure. The radius is at most $C(l r^{-2/a_0})^{1+12/47}$ in fine units. This gives the first term of (279) with a changed constant since any such polylogarithmic volume is $o(\beta r^2)$. In coarse units the exponent of $x$ in the radius is at most
$(12/47)C_5+(2P_r/a_0)(1+12/47)$ if $L\asymp x^{C_5}$. To avoid putting $C_5$ into the choice of the clearance radius, decrease $\epsilon$ **for this bare argument alone** after $C_5$ is fixed. Then $12/47$ can be replaced by $4\log8/\log(1/(8^4 f))$, as small as desired. The exponent $a_0$ stays bounded below by its original value. Thus a coarse radius with power $2+4P_r/a_0$ suffices eventually even for side up to $x^{2C_5}$. Constants and onset may depend on the chosen exponents.

This calculation permits **all fixed coarse outputs outside** that enlarged region with a further fixed number of cells of buffer. Indeed integrate the unused rows to one. The held row factors and their frame laws depend only on bare links outside the working patch by their support. Their conditional densities are strictly positive. The four tested frames are fresh. Disintegrating over all exterior bare links gives the same bound for every value of those distant outputs. A fixed value of a tested frame, or of other rows whose generating patches overlap the working patch, is a different conditioning.

In the other direction, hold every frame and every $V$ and test one **fine** face. For changes of the links in a ball of radius $d_0\le L$, the full log kernel oscillates by $C[\mu d_0^4+a(d_0/L)^3]$. Each changed link is in at most $4^4$ patches and moves each term by at most four, paying the same amount for the log frame normalizer. Of the starts in any affected row a fraction at most $C(d_0/L)^3$ can hit the ball, by the three transverse coordinates. Only boundedly many rows meet it, and the derivative of the raw log row including its log integral has norm $\le4a$. Combine with (232) of Free Interior (the preceding two-stage calculation with $l=1$) at $r=T_r$, taking $d_0$ at least that clearance. For $\mu=\beta T_r^3/d_0^4$ and $L\ge C d_0^4/T_r^3$ the surcharge is $O(\beta T_r^3)$ and the upper probability is $\exp[-\Omega(\beta T_r^2)]$. This also gives $\mu L^2\ge\beta$ eventually. Multiplication for several specified faces follows by successive conditioning when each other test misses the free ball being used. No step assumes independence of the conditioned bare law. These first-step proofs do not identify the higher effective laws with the Wilson action.


## 9. A growing group with the original 192-path rows

The previous paragraph used the newer kernel. Return now to (220) of Free Interior. Write $U^0,\dots,U^d$ from top to bare within the appended group, $b=2^d$, $b\mid N$. Let $a_{i,e}/\beta\in[\alpha_-,\alpha_+]$ with fixed positive endpoints. Assume this interval at the rows being used. It is an explicit assumption on the generator, not a conclusion about a running physical coupling. Set
$$
 h_{i,e}=2(a_{i,e}/\beta)(|A_{i,e}|-A_{i,e}\cdot U_e^i).
$$
The row is exactly $e^{-\beta h_{i,e}}/z(a_{i,e}|A_{i,e}|)$.

**Claim.** At every ordinary or tilted prefix (238) and any actual exterior, choose a specified top face in the free collar. With $x^{-P}\le r\le1$, for all
$$
  2^d\le c_0(\beta r^2)^{1/4},\qquad
  \Pr\{f_{P}(U^0)\ge r\mid\text{remote data}\}\le
                                      2e^{-c\beta r^2}.
 \tag{280}
$$
Here and in this section the constants can depend on the sharpness interval. Take a free bare margin $C(1+\beta)^{1/3}$ around the cone. More precisely one can condition on the exterior bare field of that patch and all random seeds outside the dependency cone for the target. The values or extra evidence on generated rows can be held if their full cones miss this patch and the tested seeds. A uniform extra margin $C 2^d$ suffices for the dependency of those rows in bare units. The statement therefore allows every exterior of the generated top field beyond the stated enlarged region. The event is charged inside the posterior integral, not to a single ordinary exceptional event.

### 9.1 Check of the deterministic signed estimate

For clarity I give the details of the earlier Projected Wilson estimate used here, since replacing it by a one-step absolute transfer would give a much smaller range. For each $\mu$-link start at the doubled corner, take a mask with $\mu$ bit zero and one of the 24 orders, traverse the indicated positive transverse letters in that order, take two $\mu$-steps, then undo the transverse letters. There are 192 labels and $1+3+6+6=16$ words with multiplicity $24/k!$ per order on $k$ letters. The inverse transverse path is at the translated endpoint. All identities below hold on the cover with common lifted endpoints, including at periodic seams.

Take $D_0$ a single top base. Let $D_{i+1}$ contain the sup radius 256 neighborhood of $2D_i$, and $D_i^+$ enlarge $D_i$ by 32. Use the minimal such sets for costs. Write $p_i^2$ for the sum of all plane charges based in $D_i$ and $h_i$ for the sum of the row costs on $D_i^+$. Then
$$
       p_0^2\le C_*\left(p_d^2+\sum_{i<d}h_i\right)
                           = C_* E_{\rm cone}.
 \tag{281}
$$
The constants are independent of $d$. The supports in this proof have slack. One fine patch of radius 16 and the parent patch of radius 8 suffice for an individual expansion or one gradient comparison.

Here are the finite identities used to verify the linear part. With $B'$ the signed average on real links, $dB'=T d$ for a face mask $t_{ik}(s)$ acting by $F_k(2x+s)$, where $i,k$ are planes. Its support lies in $\{0,1,2\}^4$. For every bit vector $r'$ and the ordinary face differences $\nabla$,
$$
\begin{aligned}
 \sum_{s\equiv r'\bmod2} t_{ik}(s)&=\tfrac14\,1_{i=k},&
 \|\nabla T^*f\|_2^2&\le (15/16)\|\nabla f\|_2^2,\\
 \|T^*\|_{\infty\to\infty}&\le 19/12,&
 \|(T^*)^2\|_{\infty\to\infty}&\le19/48.
\end{aligned}
$$
Here $d$ in $dB'$ is the coboundary. The review archive supplies the exact integer inputs and a fresh replay. The first array is $24t_{01,k}$ in lexicographic pair and four-coordinate order padded to side 4. Permute with both orientation signs. Taking its boundary and multiplying by eight gives the four signed sums over 192 paths, and the parity sums are six in the matching plane, zero otherwise. Folding the adjoint coefficients at each fine bit gives absolute row sum at most 38 in units of $1/24$. Composing with displacement $2s+t$ and summing the middle label before absolute values gives 228 in units of $1/576$. For the gradient, subtract the squared fine differences from $15/16$ times the coarse ones. Group products by endpoint planes and displacement. Joining each even bit to its two odd neighbors gives exactly the coefficients of
$\sum_x v(x)^*G v(x)$ where $v(x)=(f_i(x-r'))_{r',i}$ and the second integer array is $115200000\,G$. The six constant-in-bit vectors lie in its kernel. Subtract the last six coordinates across all bits, then use positivity of the first 90 leading minors by fraction-free elimination. This proves the identity and sign with the finite tables. It is computer-assisted integer arithmetic outside Lean.

For the nonlinear comparison let $P_i$ be imaginary face vectors in the frame of the base. In $T_i$ carry fine vectors to the doubled base by a fixed shortest ordered path. In the covariant curl $d_i$ replace each translated value by the value transported back with the parent link. Its adjoint is bounded by $C$ times the covariant gradient in counting norm by shifting indices. On small patches put $w_e=\operatorname{Im}(U_e^i(A_e/|A_e|)^{-1})$. If $\sigma_i(x)^2$ sums fine charges and row costs in the enlarged local stencil, then
$$
 P_i=T_iP_{i+1}+d_iw+R_i,\quad
 |R_i(x)|\le C\sigma_i(x)^2,\quad
 |w_e|^2\le C h_{i,e}.
$$
Indeed in a local ordered-path gauge of the fine field every relevant link is within $C\sigma_i(x)$ of one by commuting letters with a bounded number of faces. Use those vertex frames at the doubled corners. Every word and its mean satisfy the same bound. Thus $|A|\ge1/2$ and the receiving chord from its unit direction is bounded by $(2h_{i,e}/\alpha_-)^{1/2}$. To first order the imaginary parts add with orientation, normalization has no effect and the receiving increment is $w_e$. The bounded product remainders and replacing flat by covariant transport each cost $C\sigma_i^2$. This also bounds each parent chord by $C\sigma_i$. Bounded overlap gives $\sum_x\sigma_i(x)^2\le C e_i^2$, $e_i^2=p_{i+1}^2+h_i$ on the supports used.

Starting at any level with a unit test supported on $D_i$, propagate $f_{j+1}=T_j^*f_j$. Put $u_j=\|f_j\|_2$, $v_j=\|\nabla_j f_j\|_2$ with covariant differences and $w_j'=\|f_j\|_\infty$ over sites and planes. While $e_j\le\varepsilon$,
$$
\begin{aligned}
 w'_{j+1}&\le(19/12)w'_j,\quad
 w'_{j+2}\le(19/48+C(e_j+e_{j+1}))w'_j,\\
 u_{j+1}&\le u_j+C v_j+C e_jw'_j,\\
 v_{j+1}^2&\le(15/16)v_j^2+C e_jw'_j u_j.
\end{aligned}
$$
The first inequality uses isometry. For two steps gauge the bounded finest patch first and induce its frames twice. Each product of transports differs from identity by $C(e_j+e_{j+1})$ in these frames, so one can use the folded two-step coefficients with that error. For $u$ compare at $2x+r'$ to the transported copy of $f_j(x)/4$. Its replication is isometric. The parity identities leave only bounded neighbor differences plus $C\sigma_j w'_j$ in a common local frame. Sum by bounded overlap. For $v$ use the Gram sum with its parent entries moved to $x$ by shortest paths. It is still nonnegative. Expand that sum and both actual difference sums. Group by planes and displacement of the two parent entries, translating each group to its first endpoint. Changing all paths between those endpoints to one reference path gives exact cancellation by the translated Gram identity. The error per pair is at most $C\sigma_j$ times the two lengths by the local gauge. Take one supremum and Cauchy on the other length and $\sigma_j$. This proves the last inequality without assuming a termwise Gram identity. The displacement ranges, including one extra fine difference, fit the margins of the nested sets.

Choose $\varepsilon$ so the two-step factor is at most $1/2$. Then $\sum w'_j\le31/6$ and $\sum\sqrt{w'_j}\le(1+\sqrt{19/12})/(1-1/\sqrt2)$. With $M=\max u_j$, summing square roots of the last inequality gives $\sum v_j\le C(1+\sqrt{\varepsilon M})$ since $v_i\le4$. Hence $M\le C(1+\sqrt{\varepsilon M})$ and all these sums are bounded independently of the prefix. Induct from the bare level that $p_i\le K\sqrt{E_{\rm cone}}$ when $E_{\rm cone}\le E_0$. At step $i$ all needed $e_j\le(K+1)\sqrt{E_{\rm cone}}$ by the finer steps. Against each such test, telescoping the actual nonlinear expansion gives
$$
 |\langle f_i,P_i\rangle|\le C_1\sqrt{E_{\rm cone}}
                      +C_2(K+1)^2 E_{\rm cone}.
$$
The noise uses $\sum v_j\sqrt{h_j}$ and the quadratic error uses $\sum w'_j e_j^2$. Each chord at this step is small by the local comparison, hence $p_i\le2\|P_i\|_2$ on $D_i$. Choose $K>4 C_1+2$ then $E_0$ small enough to preserve this bound and the $\varepsilon$ requirement. For larger cone energy $p_0^2\le24\le24 E_{\rm cone}/E_0$. This proves (281).

### 9.2 Pricing the cone and checking the endpoint

The bare set is contained in a box of half-side $C 2^d$ with the face margin, and the number of generated rows charged is $\le C\sum_{j<d}16^j\le C'16^d$. Conditional on the previous field every participating row satisfies
$$
 E[\exp(\beta h_{i,e}/2)\mid U^{i+1}]
   =\frac{z(a_{i,e}|A|/2)}{z(a_{i,e}|A|)}\le2^{3/2}.
$$
The rows are generated independently given the field at that step. Successive integration bounds the total log moment by $C16^d$ even though the means depend on the preceding rows. All physical evidence is on the bare field. Conditioning on independent seeds outside the actual cone here means outside the **enlarged** charged cone and its ancestors. Distant held row values have disjoint dependencies as stated above, so the same disintegration as in §8.3 applies. By (281) one needs $p_d^2$ or $\sum h_i$ at least $r^2/(2C_*)$. Apply (278) to the first and the displayed moment to the second. For $c_0$ small enough to absorb $C16^d$ this proves (280), for instance with $c=1/(8C_*)$ after increasing $C_*$ if needed.

This improves (233) even for polylogarithmic grouping. For $r=x^{-P}$ and $d$ growing as permitted, the exponent is proportional to $\beta/x^{2P}$, with no $56^{-2d}$. For a prescribed polylogarithmic $2^d$, the shorter bare margin of §8.3 also works by the same proof with $l=C2^d$ for a sufficiently large dyadic constant. For the larger sides in (280), the $O(\beta^{1/3})$ margin is still $o(\log R)$ in bare units. To bound a crossing of the type in (225), take separation width $w_0=D_2\log R$ in top units. For a shortest chain of $k$ rough cells with steps of length at most $w_0$, alternate vertices have disjoint enlarged dependencies for large $R$, since nonconsecutive vertices of a shortest chain cannot be adjacent. Summing choices costs at most
$$
 C n R^4(C w_0^4)^k(C'e^{-c\beta r^2})^{\lceil k/2\rceil}.
$$
Every other event is measurable outside the tested enlarged patch and tested seeds, so multiplication follows by conditioning, also for each tilted history. For large $R$ the exponential beats the per-step count with at least $c\beta r^2/4$ left. A width $(H x^{2P}+2)w_0$ therefore costs $O(R^{-M})$ for fixed $M$ by geometric summation if $H c c_1/4>M+6$. It fits in the actual free band since $2^d x^{2P}\log R=o(R)$. This controls the probability of a connected crossing. Conditional comparison **inside the remaining clean region** still requires an estimate uniform in $d$.

There is also a quantitative limit to this particular total-energy argument. In an embedded free bare subcube choose $m\asymp b^4$ separated faces and one distinct link per face, separated enough that no plaquette contains two pivots. Conditional on all other bare links the pivot rows factor under (238), including the hard cut when it misses the patch. At a maximum each six-face log density has zero first derivative and Hessian bounded by $C\beta$. A radius $(1+\beta)^{-1/2}$ cap gives normalized upper density $C(1+\beta)^{3/2}$, improving the Lipschitz price in (9) of Projected Wilson. Each face chord is an isometric distance of its pivot from a prescribed center. If the sum is at most $u$, at least half have chord $\le\sqrt{2u/m}$. Thus, when the bracket is below one,
$$
 \Pr(E_{\rm cone}\le u)\le
 2^m\left[C\left(\frac{(1+\beta)u}{m}\right)^{3/2}\right]^{m/2}.
 \tag{282}
$$
Use a subcube included in $D_d$, integrating away generated rows. On a cone at physical scale one may take a fixed small fraction of that scale within the free collar, even if the full cone reaches other factors. For $b^4/(\beta r^2)\to\infty$ the event $E_{\rm cone}\le C' r^2$ is exponentially scarce. In particular the useful total-energy depth for the shrinking threshold ends on the scale
$$
 d=\tfrac14\log_2\beta-\tfrac P2\log_2\log\beta+O(1),
$$
far short of $J=\log_2 R+O(1)$. This is a limitation of a sufficient condition. It is neither a lower bound on the rough chance nor a failure of a signed score inequality.


## 10. What is still required at fixed rate

### 10.1 A static test at logarithmically many radii

The exact entropy test (272) still uses a path maximum. Here is a further way of attacking it with **single-interface** Wilson integrals. The price between the sufficient and necessary exponents below is only a power of the dyadic index. There is no sum over all $R$ radii in either test.

Use the subprobability
$d\mu_\pi=\min(e^{\gamma R},D_\pi(Y))dP_0$ for each prior. It is dominated by the mixture and has mass at most one. Put $d_0'=0$, $d_{h+1}'=\lceil R(1-2^{-h-1})\rceil$ until the first endpoint equal to $R$. Equivalently the remaining counts are $m_h=\lfloor R2^{-h}\rfloor$. Write $j_h=d_{h+1}'$, $p_h=(m_h-m_{h+1})/R$, $t_h=(1+m_{h+1})/R$. Then $t_h\ge p_h>0$, $p_h\le 2^{-h}$ and $\sum p_h=1$. For the link bases $B_j$ of the single layer $j$, define
$$
 T_h(s)=\sup_\pi\int
       P\left(\left.\log\frac{e^{b_*}}{Q_{2R-j_h,\mathrm{inside}}e^S}
                   >s\ \right|\ Y\right)
           \min(e^{\gamma R},D_\pi(Y))\,dP_Y .
 \tag{283}
$$
The event inside depends just on $B_{j_h}$ by the nearest-base property. $P_Y$ here is the ordinary marginal. The exact law of the pair $(Y,B_j)$ is the ordinary two-layer Wilson marginal, with the intervening links integrated. In particular the factors in (283) are computable from the ordinary law, the source partition with a single shell held, and the exterior incidence at $Y$.

* Necessary under (272) is $T_h(s)\le C' e^{-c'\min(t_h s,R)}$ at all $s>0$.
* Sufficient for (272) is $T_h(s)\le C' e^{-c'\min((h+1)^2p_h s,R)}$ at all $s>0$.

All constants in each statement are fixed and positive. For necessity, once the deficit exceeds $s$, the contribution to $D_{\rm hit}$ is at least $t_h\lfloor s\rfloor$ even if the process recovers. Use the preceding integer if needed for the strict inequality in (272) and absorb the rounding loss in the constant.

For sufficiency let $M_h$ be the maximum positive log deficit on that block. Under any mixture the event $M_h>s$ followed by deficit at $j_h$ at most $s/2$ has mass $\le e^{-s/2}$ by the first crossing and the positive martingale, first under each actual $W$ with $Y$ integrated. Thus $\mu_\pi(M_h>s)\le T_h(s/2)+e^{-s/2}$. To bound the original $D_{\rm hit}$ one needs a running maximum. A block record can persist for at most $m_h$ layers, and $m_h/R\le2p_h$. Consequently $D_{\rm hit}\le 2\sum p_h M_h$. The choice $s=k/(8p_h(h+1)^2)$ alone would give a logarithmic loss from counting the blocks. Instead take
$$
 s_h=\frac{k}{C_7 p_h(h+1)^{3/2}},\qquad
 C_7=2\sum_{h\ge0}(h+1)^{-3/2}.
$$
If $D_{\rm hit}>k$, some block exceeds $s_h$. For $1\le k\le R$ the sum of the bounds is at most
$$
 C\sum_{h\ge0} e^{-c k\sqrt{h+1}}
           +C(1+\log R)e^{-cR}\le C''e^{-c'' k}.
$$
Here $2^h/(h+1)^2$ has a positive infimum, so the recovery cost fits the same sum. This proves sufficiency. More generally any power $1+\nu$ in place of $2$, $\nu>0$, works with $1+\nu/2$ in $s_h$. It would be incorrect to infer sufficiency of the necessary estimate by summing a divergent harmonic allocation.

A further exact decomposition can be useful for attacking this test. Set $Z=P e^S$, $g_*=b_*-\log Z\ge0$, and take $P_1=e^S P/Z$ at one origin. Then the inner deficit is
$$
              g_*-\log\frac{dP_1^{B_j}}{dP^{B_j}} .
$$
Indeed integrate all other bases conditional on $B_j$ and use separation. Thus both laws in the likelihood ratio have the same projection. A fixed upper bound on $g_*$ is necessary by mixing the local test over ordinary exteriors and Jensen, as in (230). More explicitly the ordinary expectation of $L_{\rm ex}$ equals
$g_*+R^{-1}\sum_j D(P^{B_j}\Vert P_1^{B_j})$.
If a restricted moment holds at $\lambda$, the upper bound for this sum is $\lambda^{-1}\log D_0+o(1)$, using the signed local score with ordinary site mean zero and deletion cost $O(R^5)e^{-\gamma R}$. If $g_*$ is bounded, (283) requires control of the **lower** tail of the actual tilted density on these interfaces under the clipped sampling mixtures. The bounded shift is harmless since $\sup_h (h+1)^2p_h<\infty$. The positive density's mean being one bounds the other tail. The pressure theorem here gives only $g_*\le C R^3\beta^{11/50}$.

### 10.2 The other input and the implication to the optimizer

The second test needed alongside (272) is
$$
        \xi\{|Q_W X|>C_s\}\le C_{h,\delta}e^{-\gamma_s R}
 \tag{284}
$$
for each single origin and both heads. Here $\xi$ is the ordinary exterior marginal. Use fixed constants before every $0<\delta\le r_*$ as in §1. It suffices to test the first exterior layer outside the radius $2R+1$ ball, since $Q_W X$ depends only on it. In dual form one can test ordinary conditional means of $X$ given any event on this layer of probability at least $e^{-\gamma'R}$. A uniform bound on the absolute signed means implies (284) by taking the two sign exceedance sets separately, with factor two in probability. Conversely (284) gives $C_s+O_c(R^5 e^{-(\gamma_s-\gamma')R})$ on these events for any $0<\gamma'<\gamma_s$, absorbing the allowed prefactor. This tests actual signed subensemble means without assigning a uniform cap to a held conditional. The desired ceiling in head units is $C_s c_h/(32R d)\sim C_s c_h/(2R^5)$. Equation (257) reaches only $(\log R)^{-501/400}$ up to a constant.

Here is a check of necessity and sufficiency for **existence** of rates, to specify what would count as a counterexample. Work first on exact layers. At one origin write $M_{\rm ex}=R^{-1}\sum_j Q_{2R-j,\mathrm{inside}}X$, and $D_u=M_{\rm ex}+L_{\rm ex}$ as in 6C4C54 (18). If the restricted bound (19) holds, averaging the exteriors shows $Q_W(G)\ge1-R^{-12}$ except on $\xi$-mass at most $C R^{12}e^{-\gamma R}$. Before deletion the mean of $D_u$ under $Q_W$ is $Q_W X+E_W L_{\rm ex}$, with $E_W L_{\rm ex}\ge0$ by Jensen on the martingale. The absolute score ceiling is $O_c(R^5)$. Choose the sign of $Q_W X$ and apply Jensen on the retained mass to obtain $|Q_W X|\le\lambda^{-1}\log D_0+o(1)$ on the remaining exteriors. This proves necessity of (284) with slack.

The two signs have opposite $M_{\rm ex}$, and $E_W e^{-L_{\rm ex}}\le1$ by arithmetic-geometric mean and $A_0\le1$. Thus Cauchy on the two signed moments gives a restricted moment at $\lambda/2$ of $L_++L_-$, and Hölder with the other sign's negative exponential gives a restricted moment of either $L$ at $\lambda/(2+\lambda)$. Condition the successful exact field event on $(Y,\mathcal L_R)$ and retain conditional mass at least half, which is common to the exteriors. Now (270)–(272) apply. This proof does not require a bound on $Q_W(G^c)$ at every exterior.

For sufficiency choose $0<\rho<1/2$, $r'=\lfloor\rho\delta/(16a_m)\rfloor$. Every exact layer being used is exterior to the smaller outer ball. In every **ordinary conditional site mean** one may therefore replace $X$ by its conditional expectation on the exterior of that smaller ball. It equals the smaller projection times $R d_R/(r'd_{r'})\le K_\rho$ as a multiplier, for any fixed $K_\rho>\rho^{-5}$ eventually. The source itself and the likelihoods have not changed. Clip that expectation at $K_\rho C_s$ in absolute value. By (284) applied at the smaller fixed separation the change event has ordinary mass $O(e^{-\rho\gamma_sR})$. For each actual exact layer the conditional chance of change depends just on the layer, by separation, even given $W$. Exclude layers where that chance exceeds $e^{-a'R}$, $0<a'<\rho\gamma_s$. The union costs $O(R e^{-(\rho\gamma_s-a')R})$ under the ordinary law and makes all the mean errors $\le C_c R^5 e^{-a'R}$. The exact site part is now bounded on this **common** event, simultaneously at every held exterior. Use (272) and $L_{\rm ex}\le D_{\rm hit}+1$ there. This proves (19) at any smaller positive moment rate than $\zeta$, and any deletion exponent strictly below $\min(\gamma,\zeta,\rho\gamma_s-a')$. All sign and head intersections here are finite. No lower bound on every $Q_W(G)$ has been posited.

For $n$ sites multiply the local bounds by successively conditioning on the exteriors of the disjoint outer balls. First use the factors $e^{S_i-b_i}$ to obtain $\log P e^S\le\sum b_i$, then use the actual signed local exponentials on their translated common good events. The exact layer interiors factor after their boundaries are held, so the joint score is at most the sum of the local scores. The bound is $D_0^n$ and the ordinary exceptional prefactor adds. It uses the simultaneous source, not a product of separately normalized tilted laws.

For the original noisy scores use the transfers of §7 and the following error bookkeeping. On the local analysis law with $Y$ given, stop if the conditional chance of the same clipping change ever exceeds $e^{-a'R}$. Doob's inequality integrated over ordinary $Y$ costs $O(e^{-(\rho\gamma_s-a')R})$. At a fresh shell trial the chance rises by at most $e^{48\beta}$ by six faces and the conditional density versus its mixture. The smaller exterior predictor and the clipping event are functions of the smaller first collar and do not depend directly on that trial. At a common regular word the original $W$-score and the $Y$-score differ by $O_c(1)$ at the first early endpoint and $O_c(R^{-4})$ at later endpoints, by the reference comparison of §7.1 at $s$ and $s_f$ respectively. The incoming site mean cancels at weight one. For the clipped mean the late log moment is bounded by $C_c R^{-5}(1+t^2)$ per layer on regular entrances. Iterating and optimizing gives an $O_A(R^{-3/2})$ total error outside $O(e^{-AR})$ for any fixed $A$, including irregularity. Regular full words allow the selection in §7.3. Jointly one can use the smaller predictions at each site, summed with total clip range $O_c(n)$, and stop under the ordinary joint law. The conditional inside clipped means factor at the exact interfaces. The ordinary failures are still exponentially small for each fixed list. Equivalently transfer the exact joint score by the full-word reference of WQ916 §2 and then remove the late terms by the same clipped argument. This deals with all incoming evidence on the successful event. It does not assert that every incoming history is successful.

For the raw integral (267) at fixed rate, keep its **original preceding argument**. In a successful trial replace only the site term of the increment, at cost $O_{n,c,\lambda}(R^5e^{48\beta-a'R})$ in its argument. The regular one-link factor summed over fresh blocks is then $O_{n,c,\lambda}(R^4\beta^2/s)=O_{n,c,\lambda}(R^{-4})$ with the fixed clip, and the failed-parent tangent costs at most cap times polynomial times ordinary failure. Use $\kappa$ strictly smaller than the deletion exponent. A local prior stays inside the tangent as in §7.2, using only a polynomial ceiling on its log on failures. In the joint version the actual optimizer obeys $c_*\le\Phi\le n\log D$ at this reduced cap, by the restricted integral and the cap on the deleted mass. In detail split $\Phi$ into the two sets. On mass $p$ of success under $h_*$ use $p\log(D^n/p)$, and bound the failed contribution by cap times polynomial times failure using $|c_*|\le\|\lambda U\|_\infty$. Absorb $o(1)$ in the base. This gives the linear budget of (268) at the resulting fixed rate, conditionally on (272) and (284).

At any smaller positive rate $a_1<\lambda$ the optimizing density satisfies $D(h_{a_1}P_0\Vert P_0)\le a_1 n\log D/(\lambda-a_1)$ by testing it at both rates and using the nonnegative unrestricted ordinary mean. If the ordinary common event has restricted $H$ moment at $\eta$, the same event has optimizer moment for $\eta'<(1-a_1/\lambda)\eta$ by Hölder using $h_{a_1}\le e^{a_1 U-c_{a_1}}$ and the lower shift bound. The ordinary $H$ bound follows from the two signed noisy moments at a genuine start by Cauchy and the first supermartingale in §7.1, with $\eta=\lambda c_u/[2(\lambda+u)]$. No exponential moment is thereby paid off the event. Conversely if the required optimizer moment is given independently, the test law, rate and cap still matter. Nothing here transfers a joint cap to $Q_W$.

This leaves two explicit one-origin problems, (272) and (284). For (272) the more accessible static upper test is (283) with the sufficient weights. Either a divergence of the ordinary projected lower-tail cost at the necessary rates or a violation of (284) for all possible constants would obstruct the local route. The scales (257), (258), (264), (280) and (282) do not establish such a divergence. The joint-only problem could still pass even if the stronger local route failed.


## 11. Subsequent source check and a fixed number of retained layers

While finishing this paper I found the newer [six-staple calculation at dddda8d6](https://github.com/edwinboston1-svg/III/blob/dddda8d65aaadaa1052a399ab97504f51bcfffc4/LEAN/aperanton/SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md). Its §5 iterates a convex excess at $O(R/\log R)$ contacts to pay exponential precision. There is another option. Keep the charge for the last unresolved branch **inside each predicted mean**, prior to testing the exterior exceptional set. This allows a fixed number of contacts. I use a different retained prediction, specified below. This change does not prove the unresolved clean estimate of that paper.

### 11.1 Checking the fixed patch and the exponent

For a positive link $i$, identify the six unit detours $u_l$ in a single frame as in the source's §2. Put $\rho_i=|\sum_l u_l|$. When $\rho_i\le s$ the unhalved charge on the distinct star patch is at least
$$
              g(s)=1089/50-2s-(26/25)s^2 .
 \tag{285}
$$
I checked the following inputs in the source files (names and hashes in the archive). This is an extension by hand of the calculation behind the $1/16$ theorem. In AnOctahedralEnergyBoundForTheSixWilsonStaples4D, write $Z=\sum_i|\mathrm{rim}_i|^2$. By rim_pair the paired inner product sum is $2\rho_i^2-Z/2$, using the central radius on the right. Combine floor_sum, edges, rows, frame_shift and row_le before rounding. There are 24 oriented pairs. The extension frame in rows is a single linear isometry for all four neighbors at that vertex. With $k=(19/12)(152/465)$ the noncentral bill is bounded below by
$$
 24(2\cdot19/12-5/4-(19/12)(437/465))-12/45-6/25
          -2k\rho_i^2+(k/2-1/6)Z.
$$
The constant is $9.78150\ldots$, $2k<1.04$ and $k/2-1/6>0$. The six central charges sum to $12-2U_i\cdot\sum u_l\ge12-2\rho_i$. Use face_comparison, eval_patch and patch_to_box to compare the total to distinct Wilson charges. The fixed_staples and six_faces identities allow any direction by permutation. In particular this argument does not extend a hypothesis of the already rounded theorem by monotonicity in the wrong direction.

Here is a separate price computation using the bare pressure in §5.2. Fix $\xi_0=.01$, $s=1/10$ or $1/4$. With a sufficiently large **fixed** free patch, the chance of $\rho_i\le s$ is at most $C e^{-(g(s)-\xi_0)\beta}$ given every exterior. In fact start at half-side eight covering the patch. If $E_l-m_l<g(s)-\xi_0/2$ at all tested radii, apply 2911 to the next box of radius $8l$. With $v_l=E_l-g(s)+\xi_0/2\ge\xi_0/2$ it gives
$v_l\le C\min(E_{8l}-E_l,(E_{8l}-E_l)^{4/5})$.
First $v_l$ grows by a fixed factor, then $v_{8l}/C^5\ge(v_l/C^5)^{5/4}$, impossible beyond a fixed number of steps under the deterministic $C_6 l^4$ ceiling. At some tested radius the excess above its own boundary minimum is therefore at least $g(s)-\xi_0/2$. Fix the boundary at each candidate. Its normalized probability is at most $z(6\beta)^{-m'} e^{-\beta(g(s)-\xi_0/2)}$ by §5.2, $m'$ the fixed free rank. A finite union and the polynomial price from $z$ give the claim. No crossing weight missing from the free integral depends on the varied links.

Use a fixed spacing $D$ greater than twice this patch radius plus eight. From the outside in take $k$ single layers of bases at radii $a_j=\lfloor3R/5\rfloor-jD$, $0\le j<k$. Here $k$ is fixed, and these all have the required clearance eventually. Call a layer acceptable if every link on it has $\rho_i>s$. Write $\Gamma_k$ for at least one acceptable layer. Every layer has $\le640R^3$ links. At the SU(2) value $c_1=11/(6\pi^2)$, put
$$
 \eta=640 C R^3 e^{-(g(s)-.01)\beta}
  =O_\delta(R^{3-\alpha_s}(\log R)^{-51\alpha_s/121}),
 \quad \alpha_s=(g(s)-.01)c_1 .
$$
Then at every prefix and every $t$,
$$
                  \nu_{t,h'}(\Gamma_k^c)\le\eta^k .
 \tag{286}
$$
The same holds after the actual hard cut on supported data, a raw shell trial, an exact interface, or the extra analysis layer. Indeed all failure flags at the other tested radii are measurable off each link's fixed free patch. Multiply the preceding bound by the indicator of those failures, integrate, sum over links on the chosen shell, and repeat. No independence is needed. The estimate does not hold as stated after disclosing arbitrary links **in** the patch. The constants are uniform in all signs and the simultaneous source by disjointness. For $n$ separated sites take the intersection of their $\Gamma_k$, paying at most $n\eta^k$.

Numerically $\alpha_{.1}=4.00481434\ldots$ and $\alpha_{.25}=3.93894544\ldots$. In particular $R^5\eta^5=o(1)$ at $.1$ and $R^5\eta^6=o(1)$ at $.25$. This is an amplitude calculation. Even $\eta^{17}$ is only a polynomial-scale allowance here, far too large to delete as an ordinary record event at the required rate.

### 11.2 One retained prediction handles both exact tests

Let $C$ be **all** link bases at radius $a_0+1$ in this construction (here $a_0$ denotes the first radius). This extra layer is essential. Every staple used by a flag has bases at distances at most one from its center. Thus $\Gamma_k$ is measurable on $C$ and its interior. For the ordinary periodic law form the two functions
$$
       X_k(c)=P[X1_{\Gamma_k}\mid C=c],\qquad
       B_k(c)=P[e^S1_{\Gamma_k}\mid C=c] .
 \tag{287}
$$
These are unnormalized retained integrals under a **normalized** ordinary inner kernel. For instance $X_k(c)$ includes the probability of the flag at $c$. It is not an unweighted conditional mean given the flag. One can evaluate them by splitting disjointly according to the first acceptable layer and retaining all earlier failures. Equivalently, for that term condition on all bases at radius $a_j+1$ and beyond. Earlier failures are now fixed. The interior integral includes the current flag in both the site and source tests. A row after this restriction must integrate the actual restricted indicator, including neighboring stars it moves. Substituting a free six-staple heat bath for that row need not be valid.

Write $\Pi_W$ for the ordinary law of $C$ under $Q_W$, and $\Pi_{j,z}$ for its ordinary law with the exact layer $B_j=z$ of §10.1 held. On this section's single-origin test, separation and (286) imply, with $v=\eta^k$,
$$
\begin{aligned}
 |Q_W X-\Pi_W X_k|&\le \|X\|_\infty v,\\
 (1-v)A_j&\le A_j^{(k)}:=e^{-b_*}\Pi_{j,B_j}B_k\le A_j.
\end{aligned}\tag{288}
$$
The second estimate uses the **tilted** failure bound at every $B_j$. The supremum $b_*$ is still the original one. Both estimates hold before any common event is selected. They require no small conditional failure at a prescribed $c$. In particular (284) is equivalent up to changing its constant to the same exterior tail for $\Pi_W X_k$ at $k=5,s=.1$. Replacing $A_j$ by $A_j^{(k)}$ in the running-max definition of (269) changes the resulting $D_{\rm hit}$ by at most one, since every log changes by at most $-\log(1-v)<1$. Thus (272) is equivalent up to constants to the very same overlap test on these retained single-interface integrals. Use (270) for the original martingale. One need not assume the substituted functions form a martingale with the original initial value. The densities $D_W$ in the mixture have not changed.

There is a useful sufficient clean site inequality requiring only **five** ordinary integrals. With $G_j$ denoting acceptability at $a_j$ and $C_j'$ the full bases at $a_j+1$, let
$m_j^g=P[\psi_h(z)\mid C_j',G_j]$ on supported values. Write $I_j=G_j\cap\bigcap_{i<j}G_i^c$. If
$$
 \sum_{j<5} P[1_{I_j}(|m_j^g|-K R^{-5})_+]\le C_{h,\delta}e^{-\gamma R},
 \tag{289}
$$
then (284) holds with any smaller exponent. Indeed by conditioning on the exterior including $C_j'$ and using the previous flags there,
$$
 |Q_W\psi_h(z)|\le K R^{-5}+32\eta^5+
           \sum_{j<5}Q_W[1_{I_j}(|m_j^g|-K R^{-5})_+] .
$$
The first coefficient is one since the $I_j$ are disjoint. Markov on the exterior mixture at threshold $R^{-5}$ proves the assertion. This differs from the newer paper's (11) in both the flag geometry and the projected law. The input (289) is sufficient and may discard useful cancellations. The equivalent signed site test in (288) retains them. In neither test does an ordinary polynomial error have to be upgraded to an exponentially small exceptional probability by fiat.

### 11.3 Original words, optimizer and likelihoods

For an ordinary prefix distribution $\Pi_{h'}$ of $C$ with remote evidence the unnormalized predictions $\Pi_{h'}X_k,\Pi_{h'}B_k$ obey the same absolute and relative bounds as (288), with $m(h')$ and $Z_1(h')$. Include all $n$ contacts for the joint version using the one simultaneous exponential. If one uses normalized conditioning on $\Gamma_k$ within a computation, put $v=n\eta^k$ and $p_{t,h'}=\nu_{t,h'}(\Gamma_k)$. Its quotient is $Z_t(h')p_{t,h'}/p_{0,h'}$, with both probabilities in $[1-v,1]$. Its record law has factor $p_{0,h'}/p_{0,\varnothing}$, and the corresponding tilted factor is $p_{1,h'}/p_{1,\varnothing}$. At restarts divide by the incoming factors again. The change of each log quotient and of the initial supremum is at most $-\log(1-v)$. No optimizer or exterior sampling law is changed by using (287) as an integrand inside the original experiment.

For example at $s=.1$, use $k=17$. Uniform changes of ordinary and tilted bit probabilities under this conditioning are at most $v$, by disintegration over the success flag. The binary probabilities stay in $[1/4,3/4]$, so the per-bit KL error is $\le 8v$ by the two partial derivatives. Even $O_n(\beta^2R^{16})v=o(1)$ with the actual full count. The $R$ contiguous early intervals give a uniform score error $O_{n,c}(R^6 v)$ including any partial interval. For (267) one may evaluate the fresh-trial predictions by (287) **inside the original link integral**, with the original shift and previous argument. This incurs argument error $O_{n,c,\lambda}(R^5v)$ per trial. If also evaluating the preceding score by these endpoint approximations, the larger $O_{n,c,\lambda}(R^6v)$ error works. The elementary inequality $e^{-|a|}T_B(z)\le T_B(z+a)\le e^{|a|}T_B(z)$ applies at any cap. At zero or fixed true optimizing shift, letting $T_{\rm end}$ denote the actual expected terminal tangent, each parent expectation is at most $T_{\rm end}$ by submartingality. The raw child expectations have in addition the nonnegative **total** excess $\mathcal P$ of (267) over their parent expectations. Sum the multiplicative errors over the $O_n(R^4)$ blocks, bounding the error of each difference by the errors in its two terms. For the total expected absolute comparison error in the differences of tangents, the unconditional bound is
$$
        O_{n,c,\lambda}(R^{10}v) T_{\rm end}
                   +O_{n,c,\lambda}(R^6v)\mathcal P .
 \tag{290}
$$
The second term is absorbable in a proposed upper bound on $\mathcal P$ since its coefficient vanishes. The first cost alone suffices when the raw sum is already $O(R^4 T_{\rm end})$. This is why a cap times a polynomially small probability was never used to price a dropped record. All derivatives through the physical sharp cut continue to use (273). The new flags have no direct dependence on the moving outer trial, and none has been used to replace a surface density.


### 11.4 A one-sided overlap test with a single retained factor

There is a shorter sufficient entropy comparison than iterating the clean KL bound for the whole projected experiment. Choose $W_*$ attaining $b_*$, and take the ordinary layer law $\mu=\Pi_{W_*}$. Let $p_*$ be the probability of $\Gamma_k$ under the full source at $W_*$. It is at least $1-v$. The contact law $P_*^g$ under that tilted, retained experiment has density $e^{-b_*}B_k/p_*$ against $\mu$. Put $Q=\Pi_{j,z}$, the **ordinary uncut** contact law at the read shell $z$. Then exactly
$$
 A_j^{(k)}=p_*\int\frac{dP_*^g}{d\mu}\frac{dQ}{d\mu}\,d\mu
 \ \ge\ p_*\left(\int\sqrt{dP_*^g\,dQ}\right)^2
 \ \ge\ p_*e^{-D(P_*^g\Vert Q)}.
 \tag{291}
$$
The inequalities are Cauchy on probability $\mu$ and Jensen under $P_*^g$. These are densities of the same layer. The tilted law uses the true ordinary anchor before retention and its success normalization. The other factor can also be restricted by an event of $Q$-probability $q$, multiplying the lower bound by $q$ and using its conditional law in the affinity. It is only a lower bound after this further restriction, since a positive contribution was dropped. No relative entropy between unrelated supports is required for the first inequality.

Consequently in the sufficient test (283) one may bound the upper tail of the negative log squared affinity in (291) with the same clipped weights, absorbing $-\log p_*$. Even a single layer at the tilted anchor has this sufficient property, since $v=o(1)$ for $k=1$. For an **equivalent** test one must keep the product integral in (291), including its reference density, and the signed site in (288). Neither the KL nor the affinity lower bound is necessary. In particular a large lifted KL or an expensive pair of independent arcs cannot on its own obstruct (272).

## 12. Physical propagation and verification boundary

The above estimates used no seam moves. The newer all-level exchange requires a clean top region and two tests on each finer level. The first integrates finer fields in the test ball at arbitrary outside. The second conditions on cleanliness with common clean pins. Equations (279)–(280) concern generation, and (286) concerns a bare free patch. These laws do not supply the second test. In particular a held strip with crossings approaching a simple lift from opposite sides of the same face threshold can be rough throughout. In the repeated-crossing lift put direction-2 links, isolated along direction 1, at chord $s-\delta'$ with all other held coarse links trivial. At the corresponding repeated crossings change those links to chord $s+\delta'$ on the same meridian. Each corner square adjoining an unchanged parallel neighbor now has chord $s+\delta'$, with per-link changes tending to zero. The line can be arbitrarily long. A uniform repair tolerance $\tau$ on a simple lift requires at least the allowance of four link deviations per square in the elementary telescoping bound. Summed over levels, $4\sum_j\tau_j$ must fit the threshold increase if using this bound without a contraction. This construction does not test the integrated finer-ball hypothesis.

For clarity, the quantitative propagation requirements from Free Interior §§10.3–4 remain as follows.

* At spacing ratio $b'\ge22$, interaction range $r_0$ and larger test radius $S_0$, set $h=8(S_0+r_0)$, $g=2h+2S_0+2r_0+3$, $N_1=N(g)$ for the local cell count and $\Theta=\max(\sqrt p,\sqrt2\,q^{1/4})$ for the two certified error bounds of the exchange theorem. Require $8(b')^4N_1\Theta\le1$ and the separation of the two finer marks after all promotions. The displacement through successive promotions costs up to the final spacing times $b'/(b'-1)$. For the normalized mixed error at most $\varepsilon_j/8$, require
$$
 (w_j/g-2)\log(1/(4N_1\Theta))
       \ge \log(8C|\mathcal A|^2N(2g)/\varepsilon_j)
$$
on the actual path with boundary set $\mathcal A$. This is the mixed bound of (235), with all extra source and evidence derivatives still charged.
* For common fixed boundary and a relative gauge on side $l_j$, use $18l_j^2s_j\le1$ for the face ceiling $s_j$. The corrected link arc has speed at most $4.1l_js_j$ and intermediate face bound $3s_j$. The normalized expense is $16.4\,\eta_j l_j^5s_j+\mathrm{cut}_j/\kappa_j$ for error slope $\kappa_j\eta_j$ along the path. For an admissible diagonal fold pay
$$
 64\pi\eta_j s_j(l_j+8)^4(l_j+w_j+4)
                  +(E_j+\mathrm{cut}_j)/\kappa_j .
$$
Here $E_j$ is the exchange cost in action units. Require side at least $100(l_j+w_j+4)$ and slopes through $9s_j$. The counts are at most $16(l_j+8)^4$ moves per step, $4(l_j+w_j+4)$ steps, speed $\pi s_j$, two copies and the exchange half. The 192 paths have coordinate permutation symmetry. Reflection of an individual coordinate, arbitrary repair maps and the two signed source functionals do not automatically have every symmetry used for a fold. These are conditional charges. No path of this kind has been used to identify held readings for free.
* For each index require its total $e_j\le\varepsilon_j/2$ in the receiving normalized bound, adding the actual cutoff and any resampling losses. For propagation multipliers $a_i'$ in that order the accumulated error is $\sum_j e_j\prod_{i>j}a_i'$, obtained by expanding the linear recursion, with $\kappa_j e_j$ in action units. A change by $\pm d_j$ in log unnormalized weight costs up to $2d_j$ on normalization. Charge both endpoint laws and subtract the incoming log change at each continuation. The preceding posterior estimates cannot be iterated by identifying the effective field with the bare field.
* On the physical schedule $J=\log_2 R+O(1)$, $\kappa_J=\beta$. A gain floor $b_0$ through groups of $d_1$ successive binary steps must satisfy $\kappa_{J-q d_1}+q b_0\le\beta$, $q=\lfloor J/d_1\rfloor$, on that chain and the corresponding inequalities on each residue. For fixed $d_1$ nonnegativity forces $b_0\le d_1 c_1\log2$ asymptotically. Equality leaves only $(51/121)c_1\log\log R+O_\delta(1)$ for the far end. At unit multipliers and fixed box parameters even a $\kappa_j^{-1/4}$ allowance with $\kappa_j\asymp\beta$ has order $\beta^{3/4}$ in the sum over fixed-size groups. Moreover
$$
 J\beta^p e^{-\sigma\beta}\asymp_\delta
 R^{-\sigma c_1}(\log R)^{1+p-(51/121)\sigma c_1}.
$$
This does not pay an $e^{-\gamma R}$ ordinary loss. At depth $d$ the geometric width available is $O(R/2^d)$ cells, so even a logarithmic belt fails to fit at the endpoint. The fixed-layer argument of §11 is inside the original physical collar. It is not a claim that a clean belt of that width remains at every level.

**Source status.** At the subsequent [dddda8d6 comparison](https://github.com/edwinboston1-svg/III/commit/dddda8d65aaadaa1052a399ab97504f51bcfffc4) I also checked the [relative-action report](https://github.com/edwinboston1-svg/III/blob/dddda8d65aaadaa1052a399ab97504f51bcfffc4/reports/Wilson-relative-b3549811-61485ce/README.md) and [rare-pair calculation](https://github.com/edwinboston1-svg/III/blob/dddda8d65aaadaa1052a399ab97504f51bcfffc4/DOCS/WILSON_RARE_PAIRS_AND_THE_COST_HIDDEN_BY_THE_OPPOSITE_SLICE_20261227_6E906F_6F42.md). The first imposes a matched display, aligned collar, retained tree data and additional conditions on supported displays for the relative savings. The second charges a lift retaining two arcs. Neither supplies a bound for (291) on the actual clipped exterior mixtures. I found no later import entry in that comparison. The inspected registry ends at 2927. The ledger's 2908 uses a different tower with further mixing and dimension-four curvature channels, unlike the growing-source estimates here. Its H1–H11 include a cold schedule, annulus orders and pair steps, the joint signed estimate on one tower, reflection, rotations, Ward and charge identities and product expansions. None is inferred in full here.

**Evidence.** The paper arguments are finite-dimensional estimates, with the integer mask and Gram certificate of §9.1 checked computationally. The new independent tests cover the actual wall and tree, counting curl and strip variances on sides 2–5, a noncommuting divergence-free frame, covariance and refinement of the quaternion interpolation, radial integrals, the dyadic counts, scheduled staple exponents and all six orientations around periodic corner links. Eigenvectors in the interpolation have a free right unit quaternion. A first vertex check used arbitrary eigenvectors and compared raw links. The corrected check fixes the identity section at vertices and tests covariance modulo the measured section rotations elsewhere. Replays of the path and nonlinear seam tests are supplied separately. Numerical checks do not prove uniform analytic estimates.

WilsonGridPressure4D.lean proves eighteen isolated scalar and finite-sum results, including absorption, box iteration, clipping, frame-gap arithmetic and the last four comparisons for (285)–(288). The exponent declaration assumes a numerical upper bound on its positive argument. It does not itself prove a value of $\pi$. The isolated Lean 4.35.0 run used prebuilt dependencies, a direct axiom report and a second importing client, then rejected eighteen altered conclusions with the unchanged proofs. This is not a formalization of the Wilson integrals, gauge construction, exterior recursion or all-level exchange. No root or shared build was changed, and no earlier shared build or outstanding probes have been certified by this run. The fixed-rate inputs (272), (284), equivalently the retained tests (288) with the **full** product in (291), are open. There is no construction of a continuum theory, verification of its Osterwalder–Schrader hypotheses or spectral mass-gap conclusion here.
