# The Wilson cell at fixed boundary and its electric–magnetic contact

27 December 2026. Paper proof. Recursion continuation, seat rec973.

## 1. Estimates and assumptions

Use **III-Wilson-Grid-Pressure-20261227**, here GP, SHA256
`fb942846d1f12e5095bce3ccd5630c1047a676edc55582d87f1def8d4bd82a7c`.
Use its small-energy absolute gauge (249), scalar and cochain estimates (250), the filling inequality in §3.1, and the geometric join of §6. This paper replaces the cell integration of GP §2 and the site estimate of §5. It gives two improvements on the actual *uniform* predictions. The estimates of GP used as inputs have the status of their source proofs. In particular this paper has no Lean certification of the gauge slice. For the distinct ordinary projected norm result see [Two integrations by parts](TwoIntegrationsByPartsForTheWilsonElectricMagneticSite4D.md) at b5e59ea47f. The cancellation below takes place in a fixed-wall integral.

Use probability Haar on unit quaternion links, and $E=\sum_p |1-U_p|^2$ with increasing faces. The action weight is $e^{-\beta E}$. Use the exact sources, centerings, held and joint starts and readings of GP (237)–(239), also defined in [Five interior layers](FiveInteriorLayersAndTheCappedWilsonPrediction4D.md) at ef1218c1b2. In particular the two uncentered sites are
$$
 P_h=8\,{\rm Im}\,U_{01}(0)\cdot{\rm Im}
 \left(U_0(0) U_{kl}(\hat0) U_0(0)^{-1}-U_{kl}(0)\right)
$$
for $(k,l)=(1,2),(2,3)$. Write $\psi_h=P_h-\mathbb E_{\rm per}P_h$ with ordinary periodic centering. Let $B$ be the largest dyadic integer at most $\beta^{1/5}$, $\alpha=\log(2\beta)/B$, $L=(\beta/\alpha)^{1/4}$. For sufficiently large $\beta$ the following hold.

* For the ordinary field in a free neighborhood of the site, at **every** exterior, for each fixed $\nu>0$,
$$
             |\mathbb E\psi_h|\le C_\nu\beta^{-7/5+\nu}.                    \tag{1}
$$
It suffices to have a free embedded cube of radius $C_\nu\beta^{2/5}$, also available periodically. This includes supported ordinary prefixes and fresh trials outside it. The growing source itself is excluded in this assertion.
* On the physical schedule, with $n$ separated sites, $0\le t,t'\le1$, the oscillation over all remote evidence and exteriors of the **normalized** $\log(Z_t/Z_{t'})$ is bounded by
$$
          A=Cn R^3\beta^{1/10}\log^{3/4}(2\beta).                         \tag{2}
$$
The extra factors must miss the slab used below with its padding. The arbitrary core sources of GP are included. The law in the slab before holding its walls need only have the ordinary Wilson conditional probabilities in free patches there.

These replace $\beta^{-501/400}$ and $nR^3\beta^{11/50}$ in those uniform bounds. The prescribed loss in (284) still asks for order $R^{-5}$ in head units. The common-event test needs an entropy rate bounded below by a positive constant. Section 9 gives the rates resulting here, both tending to zero.

## 2. Making the gauge relative

Take the vertex cube $[0,B]^4$, fixing exactly its tangential boundary links. A wall square is counted once locally. With these links given let $m$ be the minimum of $E$, $V$ a minimizer. A simultaneous vertex transformation, including the wall, changes prescribed values bijectively and preserves the integral. When $m$ is small use GP (249) to gauge $V$ so that, with $v={\rm Im}\,V$, one has $\delta v=0$ and
$$
       \|1-V\|_4+\|dv\|_2+\|\nabla v\|_2\le C\sqrt m.
$$
All norms count, without volume division. The curl bound follows by expanding products and the gradient bound by the reflection proof of (250). Here $d$ is the increasing coboundary, $\delta$ its counting adjoint. For relative variations, wall links are zero and divergence is required only at strictly interior vertices. Put
$$
 {\cal T}=\{x:x_{\rm wall}=0,\ \delta_{\rm int}x=0\},\qquad
 |x|_D=\|dx\|_2 .
$$
By reflection, $\|x\|_4+\|\nabla x\|_2\le C|x|_D$, $\|x\|_2\le C B |x|_D$ on this space. For scalar vertex fields zero on the boundary, $\|q\|_4\le C\|dq\|_2$. The last assertion follows directly by zero extension.

### Extending a wall rotation

For a unit quaternion function $k$ on the wall, if $s=\|dk\|_{3,\rm wall}$ is sufficiently small it extends to the vertices with $\|dk_{\rm ext}\|_4\le Cs$. Here are the uniform details.

At depth $j\ge1$ take the weighted average over wall sites $z$ with weights $(3-|x-z|_\infty/j)_+$, normalized. Keep the given boundary values. The weight sum is comparable to $j^3$. For adjacent interior sites the normalized weights differ by at most $Cj^{-4}$ and have union of support in a wall patch of diameter $Cj$. Such a patch can be enlarged by a constant factor to have the estimate
$$
 \sum_{\rm patch}|k-c|\le C j\sum_{\rm enlarged}|dk|
$$
for a single constant vector $c$. For detail, for $j<B/40$ take a nearest wall point and intersect the wall with a sup box of radius $10j$ around it. On the participating faces use rectangular patches each with side lengths between $10j$ and $20j$ up to unit rounding. On a rectangle the estimate with its mean follows by averaging telescoping coordinate paths between pairs. Two participating faces meet in a common rectangle of area comparable to $j^2$. The distance of either mean from the common seam mean is at most $Cj^{-2}$ times the sum of differences on that face, by averaging normal line paths. Use a chain of adjacent faces on the full wall when $j\ge B/40$, with $B\le40j$. The same estimates cover a neighboring boundary site at depth zero by taking $j=1$ and enlarging by a fixed constant.

Consequently the mean oscillation on these patches is at most $Cs$ by Hölder. The average of unit vectors has norm at least $1-Cs$ by averaging distances to that average. Normalize to unit length. Its link differences are bounded by a constant times
$$
 {\cal M}f(x)=j^{-3}\sum_{|z-x|_\infty\le Cj} f(z),\qquad
 f(z)=\sum_{e\ni z,\ {\rm wall}}|dk(e)|.
$$
Use depth one on the first edges. At each depth a fixed wall point is counted at most $Cj^3$ times. Thus the weak estimate $\#\{{\cal M}f>\lambda\}\le C(\|f\|_1/\lambda)^{4/3}$ follows by summing the first-moment bound only up to $j\le(C\|f\|_1/\lambda)^{1/3}$. Since the operator is bounded on supremum norms, apply this estimate to $f1_{f>c\lambda}$. Integrating the level counts gives at most
$$
 C\int_0^\infty \lambda^{5/3}
       \left(\sum_z f(z)1_{f(z)>c\lambda}\right)^{4/3}d\lambda
 \le C\left(\sum_z f(z)^3\right)^{4/3}
$$
for the fourth power. The last inequality is the triangle inequality in $L^{4/3}(\lambda^{5/3}d\lambda)$. This proves the extension bound without a logarithm.

For a small absolute gauge $A$ from (249), its tangential trace satisfies $\|1-A\|_{3,\rm wall}\le C\sqrt{E(A)}$. Indeed compare $|1-A_e|^3$ along each inward normal to its line average. The average terms sum to at most $C B^{-1}\|1-A\|_3^3$. The increments sum to at most $C\|1-A\|_4^2\|\nabla A\|_2$. Both have the claimed order by the gradient estimate above, since positive-hemisphere coordinates have bounded derivative. For two such gauges of fields agreeing before gauging on the wall, the relative rotation $k$ there consequently has $\|dk\|_3\le C(\sqrt E+\sqrt m)$ by bi-invariance. Applying the extension yields a gauge of the second field agreeing with $V$ on the wall, through a total change equal to identity at boundary vertices after the simultaneous transformation. Its link distance from one in $\ell^4$ is at most $C\sqrt E$, since $m\le E$.

### The section and its multiplicity

Write $U(a)=\sqrt{1-|a|^2}+a$ link by link with imaginary $a$. Interpolate linearly in $a$ from $v$ to the last field. The whole path has $\|a\|_4+\|da\|_2\le C\sqrt E$ by expanding face words at its ends. Thus the action along it is at most $CE$. Solve $\delta_{\rm int} a=0$ on its gauge orbits using rotations equal to identity on the wall. At a small solution the derivative paired against the vertex generator $q$ has the sign-adjusted principal term $\|dq\|_2^2$ and error at most $C\|dq\|_2\|a\|_4\|q\|_4$. It is invertible. Relative (250) for $a-v$ gives
$$
       \|a\|_4\le C(\sqrt E+\|a\|_4^2).
$$
Open and closed continuation in a small fixed ball follows as in GP §4.3 by the implicit function theorem and compactness. Thus all sufficiently low energies are represented with $a=v+x$, $x\in{\cal T}$, $|x|_D\le C\sqrt E$.

There is at most one such small representative. If $g_x U(a)_e=U(b)_e g_y$ on $e=(x,y)$, $g$ identity on the wall, then
$$
 \|dg-(a-b)\|_2\le C(\|a\|_4+\|b\|_4)\|dg\|_2 .
$$
To see this, subtract the constant parts on the two sides. In the imaginary linear terms the extra factors $g-1$ cost at most $C\|dg\|_2$ in $\ell^4$. In the real parts the difference of the square roots is bounded by $C(|a|+|b|)|a-b|$, with $|a-b|\le |dg|+C(|a|+|b|)(|g_x-1|+|g_y-1|)$. The same product estimate applies. Since $a-b$ is orthogonal to $dg$ componentwise, the asserted uniqueness follows, including trivial stabilizer.

## 3. Volume and curvature of the slice

Choose a small fixed $r>0$, then $m_0>0$ sufficiently small. For $m\le m_0$ integrate first on $|x|_D<r$ with all interior gauge rotations. Its complement has $E\ge c_r>2m_0$ by §2. Let $\mathcal E(a)=E(U(a))$. Let $H_0$ be the Hessian at zero, the form $2\langle dx,dy\rangle$ on $\mathcal T$. The following estimates are uniform.

Write the Haar volume factor after integrating the gauge rotations as $J(a)\,dx$ with Euclidean counting volume on $\mathcal T$. Let $D_a q$ be the derivative of the imaginary coordinates under endpoint rotations, with sign chosen to give $D_0=d$. With $L_0=d^*d$ on interior vertex functions with zero boundary,
$$
 \frac{J(a)}{J(0)}=
 \prod_{e\ {\rm free}}(1-|a_e|^2)^{-1/2}
 \left|\det\big(L_0^{-1/2}d^*D_a L_0^{-1/2}\big)\right| .              \tag{3}
$$
Indeed the coordinate map has the identity on the tangent space $\mathcal T$. Projection of the other columns on its orthogonal complement is read in the orthonormal gradient frame $d L_0^{-1/2}$. Divide by the same projection determinant at zero. Each quaternion chart has the indicated hemisphere volume, times the constant probability normalization. Invariance transports the differential calculation from identity rotations to any rotations using Haar on the group of interior vertices. This proves (3) by ordinary change of variables with the multiplicity proved in §2. $J(0)$ is independent of the wall and includes the volume convention for rotations. Its logarithm is $O(B^4\log(2B))$ by the scalar Poincaré estimate and bounded degree for $L_0$, including three colors. In (3) evaluation at zero denotes the ambient all-one background.

The normalized matrix in (3) differs from identity by operator norm $\le C\|a\|_4$ as in §2. At a single edge the matrix derivative is of bounded rank and bounded norm, since evaluation of $q$ costs at most $C\|dq\|_2$. Thus
$$
  |\partial_e\log J|\le C,\quad
  |D^2\log J[h,h]|\le C\|h\|_2^2,\quad
  |\log(J(a)/J(0))|\le C B^3\|a\|_4 .                                \tag{4}
$$
For the second assertion the trace of the second matrix derivative against the inverse costs $C\sum |h_e|^2$ by the same local bound. The first matrix derivative in direction $h$ has squared Hilbert–Schmidt norm $\le C\sum |h_e|^2$. Drop the left orthogonal projection and sum the squared rows, using the endpoint evaluation bound on $L_0^{-1/2}$. This controls the product of two first derivatives in the second log derivative. The chart terms satisfy the same estimates.

For $t(a)=\|a\|_4+\|da\|_2$ small the action satisfies
$$
  |D^2\mathcal E(a)[h,k]-H_0[h,k]|
               \le C t(a)|h|_D |k|_D,\qquad h,k\in{\cal T}.             \tag{5}
$$
Indeed write the face word minus one as $F(a)=da+O_{\rm loc}(a^2)$, where the bound uses the sum of squares on its four links. For the first derivative the difference from $dh$ has $\ell^2$ norm at most $C\|a\|_4\|h\|_4$. The second derivative costs $C\|h\|_4\|k\|_4$ in the same norm, by bounded degree. Differentiate $\sum |F|^2$ twice. All higher derivatives used below are bounded stencils in link coordinates up to any fixed order on this small set. On $v+\{|x|_D\le r\}$ the action is therefore strictly convex, with Hessian between $H_0/2$ and $2H_0$ for sufficiently small $r,m_0$. At $v$ its free gradient vanishes.

## 4. The cell integral

Let $Z_B$ be the prescribed-wall integral. With $G_B=J(0)\int_{\mathcal T}\exp(-\beta|x|_D^2)\,dx$ we have for **all** walls
$$
       |\log Z_B+\beta m-\log G_B|
           \le C\alpha(B^4+\beta m).                                   \tag{6}
$$
Here $G_B$ need only be independent of the wall. Its log magnitude is $O(B^4\log(2\beta))$ by the bounds on $H_0$ and $J(0)$. For $m>m_0$ use $Z_B\le e^{-\beta m}$ and the lower bound by Haar caps of chord radius $\beta^{-1}$ around a minimizer, which costs $C B^4\log(2\beta)$ by bounded face derivatives. Since $B^5\le\beta$, this is absorbed by the right hand side.

For smaller $m$ first replace $H_0$ in the Gaussian by $H_v=D^2\mathcal E(v)$. The log cost is $O(B^3)$, even for $m$ fixed. Indeed every coordinate evaluation has bounded norm dual to $|\cdot|_D$. In a $D$-orthonormal frame the trace norm of the Hessian difference is at most $C\sum |v_e|\le C B^3\sqrt m$, by expanding the difference into its finite local matrix entries and using the rank-one trace norm. The operator norm is small by (5), giving the log determinant estimate.

Taylor expansion on the slice gives
$$
 \left|\mathcal E(v+x)-m-\tfrac12H_v[x,x]\right|
                 \le C|x|_D\|x\|_4^2 .                                  \tag{7}
$$
For detail, the cubic contribution from $DF\,D^2F$ has that bound. The other contribution is bounded by $C\|F\|_2\|x\|_6^3\le C\|x\|_4^3$ on the segment. Now use (4) and (7) on the ball. For the centered Gaussian of precision $\beta H_v$, $\mathbb E\|x\|_4^2\le C B^2/\beta$ by the coordinate variances, and
$$
       \mathbb E\exp(c\beta\|x\|_4^2)\le\exp(C B^2)
$$
for some absolute $c>0$. Here is an elementary check of concentration. As a function of standard Gaussian coordinates the norm is $C/\sqrt\beta$-Lipschitz by (5) and relative (250). Subtract its value at an independent Gaussian by Jensen, and integrate the derivative on the rotation $X\cos t+Y\sin t$, $0\le t\le\pi/2$. Jensen in $t$ in the exponential and independence of the Gaussian velocity give the centered log moment bound $C s^2/\beta$ at parameter $s$. Smooth by regularizing the norm at zero if needed. Integration of the two tails gives the display.

Choose $r$ small enough for $Cr<c$ in the upper comparison. For the lower comparison use the event $|x|_D\le r$, $\beta\|x\|_4^2\le C' B^2$ of probability at least half by the preceding mean bound and $\mathbb E |x|_D^2\le C B^4/\beta$. The relative log cost including the Jacobian is $O(B^3)$. The omitted field region contributes at most $e^{-\beta c_r}$ before normalization and hence exponentially little relatively. This proves (6). In particular the actual small-cell law is not replaced by its value at the minimum.

## 5. The pressure and the energy of a cell minimum

For clarity we propagate the powers through GP. Tile closed cells on the grid of spacing $B$. At fixed wall links choose a minimizer in each cell with those links. The resulting field is $U^\#$, and $S_l^\#$ its energy with duplicates removed in a grid box of half-side $l$. The same choices work at all nested aligned radii by finite compact selection. For any union of cells as in GP §3, writing $V_\Lambda$ for the number of cells times $B^4$, the unnormalized density on its free grid links has form
$$
    G_B^{V_\Lambda/B^4}\exp(-\beta E^\#_\Lambda+\mathcal R),\qquad
    |\mathcal R|\le C\alpha(V_\Lambda+\beta E^\#_\Lambda).
$$
Correct the shared wall faces exactly. Each is counted at most four times before correction. Integrating gives the same estimate for the log partition with $E^\#_\Lambda$ replaced by its minimum for the held walls. For the lower bound spend $O(V_\Lambda\log(2\beta)/B)$ on caps about the minimizing grid links, using a fixed minimizing extension as trial. Thus (244)–(247) of GP hold with this $\alpha$. Both terms in the relative error are necessary.

In GP §3.1 use $L=(\beta/\alpha)^{1/4}$ instead of $L_*$. The fast weight $f=2\epsilon/(1+\epsilon)$, $\epsilon=2^{-60}$, has $8^4 f<2^{-47}$. The largest radius needed there is at most $C L^{1+12/47}=o(\beta^{2/5})$ since $L=O(\beta^{3/10})$. For clarity the filling estimate with $y=S_l^\#-S_{l/8}^\#$ gives $m_l\le y+C_0\min(y,y^{4/5})$. Use the fast inequality $C_0y^{4/5}\le\epsilon y+C_0^5\epsilon^{-4}$ outwards from $l\asymp L$, and $C_0 y$ inwards. Hölder with the resulting geometric weights on $(1-\epsilon)S_l^\#-m_l$ uses the log bound $C\alpha l^4$ from (246). The fast weighted sum is $O(\alpha L^4)=O(\beta)$, including the additive constants times $\beta$ and terminal deterministic ceiling as in GP. Inwards the weight is $(C_0+\epsilon)/(1+C_0)<1$, so at a sufficiently small fixed multiple of $L$ the energy is below any prescribed small fixed ceiling except with probability $e^{-c\beta}$.

For any fixed $0<\sigma<1$ use the interior harmonic comparison GP (251) with a small dyadic $\theta$ such that $C\theta^4<\theta^{4-\sigma}/6$. Decrease the initial ceiling and use (247) with $u=A_0\log\beta$ at the aligned scales $l_j=\theta^j l_0$. As long as $l_{j+1}\ge B$,
$$
 S^\#_{l_{j+1}}\le \tfrac12\theta^{4-\sigma} S^\#_{l_j}
             + C(l_j/L)^4+C A_0\log\beta/\beta.
$$
The relative $C\alpha$ error is absorbed for sufficiently large $\beta$. Sum this geometric inequality down to the last such scale, within a fixed factor of $B$. For any fixed $D>0$ take $A_0$ large enough for all failures to sum to $O_D(\beta^{-D})$. Centering this grid box at a vertex of any chosen cell in the patch shows that its minimum obeys
$$
       m\le C_{\sigma,D}\big[(B/L)^{4-\sigma}+\log\beta/\beta\big]
         \le C_{\sigma,D} B^{-2+\sigma}                                   \tag{8}
$$
outside that loss, since $L\asymp B^{3/2}(\log(2B))^{-1/4}$. The use of a box centered at a grid vertex permits a *site at the center of its cell*.

For (2) apply the two crossed trials of GP §§6.1–6.3 to these smoothed fields with $l$ dyadic comparable to a sufficiently small fixed multiple of $L$. In particular $B\log l=o(l)$, $4l=o(R)$ and the patch clearance is $o(R)$. The fourth-power gauge cost is bounded in expectation on each $8l$ patch using the preceding initial energy estimate. GP (259)–(262) then give a crossed minimum cost $C R^3/l^3$ per site on a set of pairs of walls of probability at least half for a common radius. That argument uses the truncated inverse fourth moment in the taper and averages the radius over grid walls. There is no simultaneous good-patch requirement on the whole annulus. Apply the partition bound after (6) to the four slab integrals with their original boundary links. The powers of $G_B$ cancel, the original minimum terms can be discarded after absorbing $C\alpha$, and the cost is
$$
     C R^3(\alpha l+\beta/l^3)
      \le C R^3\beta^{1/10}\log^{3/4}(2\beta).
$$
A bounded factor from dropping the good set is absorbed. Swapping the interiors includes their sources. Reversing the two source parameters gives the opposite inequality. Condition first off the disjoint interiors and mix on each actual denominator as in GP. This proves (2).

## 6. The conditional field on a good cell

Now take an ordinary cell satisfying (8), $a=v+x$. For invariant observables use the normalized probability on $|x|_D<r$ with potential
$$
       W(x)=\beta\mathcal E(v+x)-\log J(v+x).
$$
It differs in expectations of bounded invariant observables from the prescribed-wall law by $O(\|\cdot\|_\infty e^{-c\beta})$. By (4)–(5) its Hessian is bounded below by $c\beta$ in the $D$ metric. Integrations by parts on this ball below cost only $O(e^{-c'\beta})$ in the normalized formulas. Indeed on $|x|_D\ge r/2$ the action exceeds $m$ by a fixed constant by (5). The ratio to the lower integral of §4 costs at most $\exp(C B^4\log(2\beta))$ in addition to that saving. The boundary area in $D$ coordinates also fits this allowance. All factors and their derivatives used on the sphere are polynomial in $B,\beta$ by the preceding estimates, including the norm conversions. We suppress these exponentially small errors in identities from integration by parts.

For any smooth real function $F$ on the closed slice ball we use
$$
             {\rm Var}(F)\le (c\beta)^{-1}\mathbb E |DF|_{D,*}^2.       \tag{9}
$$
Here and below $(D,*)$ indicates the dual norm. One proof works directly on the ball. For endpoints $z\pm y$, strong convexity bounds the mean of the two potentials below by $W(z)+c\beta |y|_D^2/2$. The mean of the two opposite perturbations $\pm sF(z\pm y)$ is bounded above by $s DF(z)y+C_F |s||y|_D^2$. Thus the geometric mean of the two perturbed densities is bounded by
$e^{-W(z)}\exp(s^2|DF(z)|_{D,*}^2/(2(c\beta-2C_F |s|)))$
at the midpoint. The integral of the midpoint majorant is at least the geometric mean of the integrals. In one variable this follows by pairing equal quantiles of the two normalized densities. The midpoint derivative is at least the geometric mean of the two quantile derivatives. Integrate over quantiles and use the derivative of the inverse distribution. For several variables apply the one-variable assertion in the last direction at each pair of fixed projected endpoints, then induct on the resulting marginals. Zero slices can be discarded. This covers continuous positive densities on a ball with zero outside. Compare log integrals to second order at $s=0$ to get (9). It holds with any further linear tilt, giving subgaussian centered coordinates of scale $C/\sqrt\beta$ by integrating their tilted variance twice.

Set $y=\mathbb E a$, $z=a-y$. At every free coordinate,
$$
 \|z_e\|_{L^p}\le C_p/\sqrt\beta,\qquad
 |\mathbb E \partial_e\mathcal E(a)-\partial_e\mathcal E(y)|\le C/\beta .
$$
The second inequality uses the bounded local third derivatives and the vanishing linear mean. Use integration by parts and (4) for a tangent vector $h$ to conclude
$$
     |D\mathcal E(y)[h]|\le C\|h\|_1/\beta,\quad h\in\mathcal T.
                                                                            \tag{10}
$$
Taking $h=y-v$, using (5) along the segment and $\|h\|_1\le C B^3 |h|_D$, yields
$$
 |y-v|_D\le C B^3/\beta,\qquad
 t(y)\le t=C_{\sigma,D} B^{-1+\sigma/2} .                                \tag{11}
$$
Here $y$ retains the prescribed wall. The mean is in the *linear* slice. The field $U(y)$ need not minimize the action.

### From the projected equation to the local equation

For later use we detail two finite-box kernel bounds.

1. For a free unit edge $h$, write $h=h_T+dq$ with $q=L_0^{-1}d^*h$ zero on the wall. Then $\|dq\|_1+\|q\|_{4/3}\le C\log(2B)$.
2. For any free unit component $i$ let $u_i$ represent coordinate evaluation in the metric $H_0$ on $\mathcal T$, so $H_0[u_i,h]=h_i$. Then $|u_i|_D\le C$ and $\|u_i\|_2\le C\sqrt{\log(2B)}$.

For the first, reflect the scalar Dirichlet equation oddly across boundary vertices to the torus of side $2B$. The dipole becomes a bounded number of adjacent dipoles. At a boundary endpoint the two images cancel at the wall. The periodic inverse with constant removed has first and second differences at distance $s$ bounded by $C(1+s)^{-3}$ and $C(1+s)^{-4}$. For a direct verification split the nonzero symbols by smooth dyadic cutoffs at frequency $b\gtrsim 1/B$ and include the smooth high frequency remainder. With $j$ differences, the localized symbol is bounded by $C b^{j-2}$, its order-eight discrete differences by $C b^{j-2}(B b)^{-8}$, on $O((Bb)^4)$ modes including the shifted supports. The bottom finitely many modes obey the same estimates by size. Summation by parts in the maximal distance coordinate on this torus gives $C b^{2+j}\min(1,(bs)^{-8})$. Sum in $b$ and then in position to get the asserted norms. For the second, $\delta d+d\delta$ on relative one-forms acts componentwise by the reflected scalar Laplacian, odd tangentially and even normally as in (250). It preserves $\mathcal T$ and its orthogonal complement since $d^2=0$. Each component has zero periodic mean. Before orthogonal projection the squared $\ell^2$ norm of the inverse applied to a unit impulse is bounded by
$C B^{-4}\sum_{k\ne0}(B/|k|)^4\le C\log(2B)$
with frequencies represented in a centered box. The reflected impulse has bounded multiplicity. Projecting and dividing by two yields the claim. The energy norm bound follows already from (250).

For the full free gradient $F=D\mathcal E(y)$, gauge invariance gives $F[D_y q]=0$ for every such $q$ since the wall stays fixed. By (10) and the first kernel bound,
$$
 |F[h]|\le C\log(2B)/\beta
          + C\|F\|_\infty \|y\|_4\log(2B).
$$
In fact the error on each endpoint is at most $C|y_e|$ times the generator there. By (11) the last coefficient is eventually below $1/2$. Hence $\|F\|_\infty\le C\log(2B)/\beta=:\epsilon_1$.

### Interior derivatives of the mean

Since $\delta_{\rm int} y=0$, on interior stencils
$$
 |\mathcal L y|\le C\big(\epsilon_1+
        |y|_{\rm loc}|\nabla y|_{\rm loc}+|y|_{\rm loc}^3\big),\qquad
         \mathcal L=\delta d+d\delta.                                   \tag{12}
$$
Here the local maxima are on a fixed neighborhood with all component directions. The linear part of the gradient is $2\delta d y$. Its quadratic term vanishes on a directionwise constant field. To check this, all plaquettes on such a periodic field are commutators, their energy starts at fourth order, and translation invariance equates each gradient component to the derivative in that constant direction divided by the volume. Subtract the constant extension from the local quadratic polynomial and use bounded degree. This proves (12) with no loss of a derivative.

If $\mathcal L b=f$ on a box of radius $s\ge8$, its central first three bounds for $j=0,1,2$ are
$$
 |\nabla^j b|\le C s^{-1-j}\|b\|_{4,\rm box}
 + C\|f\|_{\infty,\rm box}
     \begin{cases}s^2 &j=0,\\ s &j=1,\\ \log(2s)&j=2.\end{cases}
$$
Use the infinite-lattice inverse with $j$ test differences and a cutoff at radius $s/2$. The kernel bounds follow as above by frequency integration. The cutoff error, after applying the Laplacian, is $O(s^{-4-j})$ on a shell of $O(s^4)$ sites and is paired against $b$. This gives the displayed exponents by Hölder.

For detail on absorbing (12), put $d_x$ equal to distance to the boundary of a fixed interior cube of side comparable to $B$ (zero outside), $A_x=|y(x)|+|\nabla y(x)|^{1/2}$, using all components. The maximum of $d_x A_x$ tends to zero. Indeed fix small $b_0>0$. If this maximum exceeds $10 b_0$, at a maximizing point take $s=\lfloor b_0/A_x\rfloor$. The radius tends to infinity by (11) and bounded differences, and on the needed patch $A\le2A_x$. Apply the two central bounds to obtain
$$
 1\le C\left(t/b_0+\sqrt t/b_0
   +b_0^2(1+\epsilon_1/A_x^3)
   +\sqrt{b_0(1+\epsilon_1/A_x^3)}\right).
$$
But $\epsilon_1/A_x^3=O(B^3\epsilon_1/b_0^3)=o(1)$, a contradiction for each sufficiently small $b_0$. Now $M=\sup_x(d_x|y|+d_x^2|\nabla y|)$ is small. Reapply the bounds with radius a fixed fraction of $d_x$ to see $M\le C(t+B^3\epsilon_1+M^2+M^3)$. Bounded distances are handled by (11) directly. Since $B^3\epsilon_1=O(B^{-2}\log B)$, $M\le Ct$. Apply the second-difference estimate once more. Throughout the central fixed stencil of the cell this proves
$$
 |y|\le Ct/B,\quad |\nabla y|\le Ct/B^2,\quad
 |\nabla^2 y|\le Ct\log(2B)/B^3 .
$$
In particular the electric face chord is $O(t/B^2)$, and the transported difference of the magnetic face vectors is $O(t\log(2B)/B^3)$. Expand a word as $dy$ plus local quadratic remainder, difference the remainder using its derivative $O(|y|_{\rm loc})$, and charge transport by the link chord times the face chord. It follows that
$$
             |P_h(U(y))|\le C t^2\log(2B)/B^5 .                          \tag{13}
$$

## 7. Subtracting the contact at the same wall geometry

Use the original slice density and $z=a-y$. For each local link component $i$ let
$$
   R_i= \beta^{-1}DW[u_i]-z_i.
$$
Its mean is exponentially small. By (9),
$$
     {\rm Var}(R_i)\le C t^2/\beta .                                     \tag{14}
$$
Indeed the derivative in a $D$-unit direction $k$ is given by the Hessian difference from $H_0$, tested on $(u_i,k)$, and the log Jacobian Hessian divided by $\beta$. At $y$ the first difference is $O(t)$ by (5). The additional random error at $a$ is bounded by
$C\|z\|_\infty\|u_i\|_2\|k\|_2\le C B\sqrt{\log(2B)}\|z\|_\infty$
by the bounded third derivative stencil. Its root mean square is $O(B\log(2B)/\sqrt\beta)=o(t)$ by the coordinate tails and a union bound. The Jacobian term is $O(B^2/\beta)$ by (4). This proves (14).

Expand $\mathbb E R_i R_j$. Integration by parts gives $\mathbb E[\beta^{-1} DW[u_i] z_j]=(u_i)_j/\beta$ and the product of the two normalized scores has expectation $\beta^{-2}\mathbb E D^2W[u_i,u_j]$. Thus, writing $C^0_{ij}=(u_i)_j$,
$$
 \beta\mathbb E z_i z_j=C^0_{ij}-
       D^3\mathcal E(0)[y,u_i,u_j]+O(t^2).                              \tag{15}
$$
To verify the error, (14) contributes $O(t^2)$. The Jacobian contributes $O(B^2/\beta)$. Expanding the action Hessian about $y$, the linear fluctuation averages to zero and the quadratic remainder contributes $O(\log(2B)/\beta)$ by local variances and the second kernel bound. For the deterministic expansion at zero, sum the local fourth derivative bound with two $y$ factors and use $\|u_i\|_4+\|u_j\|_4\le C$. This gives $O(\|y\|_4^2)$ without a logarithm.

Let $P(a)=P_h(U(a))$ at the central site. Taylor expansion at $y$ costs $O(\beta^{-3/2})$ after the quadratic term by the bounded local third derivatives and centered coordinate moments. Use (15) in that quadratic term, and expand its test matrix as $D^2P(0)+D^3P(0)[y,\cdot,\cdot]+O(t^2)$. The **entire linear contribution in $y$ vanishes**. In fact both contractions
$$
 \sum_{ij}\partial_{ij}P(0)D^3\mathcal E(0)[y,u_i,u_j],\qquad
 \sum_{ij}D^3P(0)[y,e_i,e_j] C^0_{ij}
$$
are linear forms invariant under simultaneous quaternion conjugation of all imaginary variables. The relative cochain space, the metric and the finite set of link coordinates with their three colors are invariant. The ambient derivatives also transform equivariantly when the prescribed wall is rotated together with the interior. Each vector has zero average under the identity and conjugation by the three coordinate imaginary units, so these linear forms vanish. This uses color indices in pairs and does not take absolute values of the two magnetic terms before contraction.

Consequently for the original wall,
$$
     \mathbb E_{\rm wall} P_h =
       \frac{1}{2\beta}\sum_{ij}\partial_{ij}P(0) C^0_{ij}
       + O_{\sigma,D}\left(
        \frac{t^2\log(2B)}{B^5}+\frac{t^2}{\beta}+\beta^{-3/2}\right).
                                                                          \tag{16}
$$
The first error uses (13). All coefficients in the leading term involve just the fixed cell geometry at its own center. No limiting value of the contact is needed. Apply (8) first under the actual given exterior and then periodically, using **the same placement of the cell** in both cases. On failure use $|P_h|\le16$ and the uniform $O(\beta^{-1})$ bound on the contact. On success the term is identical, irrespective of the wall distribution. This proves (1) upon taking $D>2$ and $\sigma<\min(1,5\nu)$ and absorbing the logarithm. It works for the overlapping edge directions of 112 as well as 123. There is no assertion of a similarly small prediction at a wall crossing the cell or with the strong tilt inside it.

## 8. Checks on the hypotheses

* In §2 the variational wall is a tangential wall. Among the links of the box a face crossing out of it can use only tangential wall links. Thus disintegration over other links gives precisely the conditional law used in (16), including when exterior readings or an annular charge indicator have already been imposed away from the cell.
* The dimension of the free quotient in units of three real components is $(3B+1)(B-1)^3$. Indeed there are $4B(B-1)^3$ free links and $(B-1)^4$ strictly interior vertices. The factor in (3) accounts for all these rotations. Omitting $J(0)$ in the four slab integrals happens to cancel if used consistently but would give the wrong cell partition.
* The quantity $t$ in (11) controls the **mean** background. Substitution of the typical thermal action norm $B^2/\sqrt\beta$ in place of $t$ in (15) loses a power of $B$. The variance estimate (14) uses a localized inverse. Using the operator norm for arbitrary tests of unit energy in that calculation would lose a factor.
* The absolute gauge estimates used from GP are for genuine low total energy. We use that hypothesis only for a single cell in §§2–4 and for low-energy smoothed patches in the join. Even a very rare prescribed wall with $m>m_0$ is covered by (6). The exceptional wall distribution in (8) need only pay a bounded site error **inside** each conditional expectation. It is never proposed as an ordinary deletion event of loss $e^{-\gamma R}$.

A finite check accompanying this proof constructs the actual wall-relative edge, gradient and plaquette matrices on sides two through five. It solves the contact once on the orthogonal complement of gradients and once by adding the gradient Laplacian to the curl Laplacian. In this check the coefficients of $1/\beta$ for 112 are 1.75, 2.48253968, 2.57361863 and 2.58325824 to eight decimal places. The 123 coefficients vanish to numerical tolerance. The geometry really matters even for this leading term. On side two the projected gauge determinant in (3) was also compared with the full differential in 64 perturbed slices. The test checks the Jacobian formula and rejects constant volume. It cannot test the uniform asymptotic remainder.

## 9. Consequences at actual prefixes and physical scales

Put $c_0=1/(4\sqrt3)$, $D_R=R^3\beta^{1/10}\log^{3/4}(2\beta)$, and choose $0<\nu<1/10$. With $H=a+\sum w_i k_i$ as in GP (239), keep every likelihood and the ordinary sampling law. At the true starts
$$
  \log\mathbb E e^{c_0 H}\le (c_0+1/2) A,\qquad
  \eta_R=c_0/D_R,\qquad
  \lambda_R=\beta^{7/5-\nu}/R^5.                                         \tag{17}
$$
The first inequality follows by applying the one-bit bound in GP §7.1 at weight one on **all** bits, including uncharged ones. Its likelihood telescopes, the absolute difference of the two endpoint log partitions is bounded by (2), the actual entropy weights only decrease the sum, and $0\le a\le A$. At restarts use the future sum, retaining the previous score and separately accounting for the initial shift at that start. At a $Y$ reset the initial slack can have either sign and its absolute value is at most $A$ by the same oscillation. In particular $\log\mathbb E e^{\eta_R H}\le Cn$ independently at each ordinary held start and jointly. Under the actual joint capped optimizing density the extra price by Hölder is at most $\kappa R\eta_R/c_0$ with cap $e^{\kappa R}$ on that base. No held optimizer has been obtained by restriction of this cap.

For the signed score $U$ in (239), (1) bounds every ordinary site prediction by $C_c nR^5\beta^{-7/5+\nu}$. The exact early log increments on the $R$ intervals cost at most $R A$ including the effect of previous uncharged evidence through their own starting normalizers. Hence $\lambda_R(R+1)A=O(n R^{-1}\beta^{3/2-\nu}\log^{3/4}(2\beta))=o(1)$ for fixed lists. In the summation by parts for the signed prediction the average of the full-layer endpoints has positive weights summing to one. For subtracting late terms use the uncut reference estimate of GP §7.1 with its original per-link Lipschitz bound $C_c\beta R^5$ and $s=\lceil\beta^2 R^8\rceil$ early repetitions. The total regular log cost at $2\lambda_R$ is $O_c(nR^{-4}(1+\beta^{14/5-2\nu}))$. Irregular early entrances cost $O(nR^4)e^{-c's}$ against a scaled polynomial ceiling $O_c(n R\beta^{7/5-\nu})$. This gives
$$
              \mathbb E \exp(\lambda_R U)\le D^n                         \tag{18}
$$
for some fixed $D$, allowing a changed base for each fixed multiple of the rate. For the cut use GP §7.4, with its charge volume of order $R^4$ and crossing price $O(\beta R^3)$. The stop and the likelihood corrections there dominate the scaled polynomial ceiling and any fixed exponential cap in $R$. Use both original survival denominators at the changed starts and subtract the incoming correction for each continuation. A differentiated trial still has the normalized surface term (273). The cell calculation itself differentiates no charge cut. Equations (17)–(18) use the original posterior experiment. In (126) the parent score, signed contrast and the optimizing shift still have to be inserted before the tangent remainder. Bounds under a restricted integral are unnormalized on the retained event.

For each fixed physical separation and tuple the constants precede the placements and the onset can be taken uniformly over them. Indeed $\beta=(11/(6\pi^2))(\log R+(51/121)\log\log R)+O_\delta(1)$, so every required patch lies inside the free gap eventually. The estimates then apply at each subsequent bare member of this physical sequence. The two displayed rates vanish. In head units the gap to (284) still includes $R^5\beta^{-7/5+\nu}$, and $D_R$ still diverges in the entropy calculation. A power gain in the inverse coupling alone cannot compensate either factor. None of the argument identifies a blocked law with this bare action, pays the second conditioned clean-pins test in GP §12, establishes the form induction at all depths, or supplies the continuum hypotheses.
