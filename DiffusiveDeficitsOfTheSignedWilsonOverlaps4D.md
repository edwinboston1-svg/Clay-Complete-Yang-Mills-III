# A diffusive lower bound for the signed Wilson overlap deficits

27 December 2026. Use [S (19)–(27)](SimultaneousLayerFluctuationsInThePinnedWilsonReturns4D.md) at c3d716b689 and [R (1)–(5)](SignedSlowOverlapsAtAPinnedWilsonTrial4D.md) at b9ca92af43. R entered the branch at 3018. The independent main entry at that number concerns the [joint annulus moment](Aperanton/TheJointAnnulusMomentFromTheSignedIntegralAlongEachWilsonRay4D.lean) under a ray integral hypothesis. The module names identify the results throughout.

For the actual compressed arrival of R, let $x$ be its unit normalization **before** applying the input mask, then projected at that wall and measured on the interior good event. Its norm can be strictly below one. Write $K$ for the parity redraw in §2 on that subprobability. At any integer time $32s\le m^2$, the slow deficit of R satisfies
$$
 d_j\ \ge\ 1-\|x\|^2+\frac{128}{131}
                  \big(\|x\|^2-\langle K^{2s}x,x\rangle\big).       \tag{1}
$$
There is a stronger finite Gram test. It works jointly for both coordinates and both signed currents. For unit degree weight it bounds the **whole relative loss of squared norm** from below by the right side of (1). This removes the splitting loss in R (4) at the expense of a terminal factor of order $\log R$ in the squared estimate. It preserves the signed sum of all retained coefficients.

The proof below includes a uniform estimate on what can come from a sector of rough tangents, using [First crossings §3](FirstCrossingsAndRoughPartsOfAJointWilsonPrediction4D.md) at f43c25fa99. The amount lost on the complementary sector is still unknown. In particular this argument supplies no uniform positive constant for (1) as the radii grow.

## 1. Exactly which vectors enter the estimate

Fix the placement, tuple with repetitions, signs, actual incoming record, pivot and argument $z$ of S. Integrate the undisclosed raw links with just these pins. Keep the held factors in $w$. Use the periodic centering of both transported stencils F112 and F123, $H_0=\lfloor R/2\rfloor$, $u_i=32R\epsilon_i/c_{h_i}$ and
$$
 X=(H_0+1)^4\sum_i u_i\psi_{h_i}(z_i),\qquad
 S_0=\sum_i u_i\sum_{y\in z_i+[0,H_0]^4}\psi_{h_i}(y).
$$
Put $(a,b,x_{\rm site})=\int w(1,e^{S_0},X)$, $p=w/a$, $q=we^{S_0}/b$ and $d\mu=(p+q)dU/2$ against probability Haar. There is no future acceptance factor. Let
$$
 F_0=\nabla_z\log w-E_\mu\nabla_z\log w,\quad
 b_L=\frac{2(q-p)}{p+q},\quad b_G=\frac{2p(X-x_{\rm site}/a)}{p+q},
 \quad b_C=b_G-b_L .
$$
Then $D=E_\mu F_0 b_D$ for $D=L,C$. Use the bounds $B_F=12\beta$, $B_L=2$, $B_C=2+A_X/\sqrt2$, $A_X=32(H_0+1)^4\sum_i|u_i|$ from S (2).

Take $N=\lceil80\log R\rceil$, $l=\lceil N/2\rceil$, $m=\lfloor(R-2-(H_0+3))/N\rfloor-1$. Work eventually with $m\ge2$. Consecutive walls of a band are indexed from $0$ to $m+1$ starting at its actual inner radius. The first band starts at $H_0+3$. Each $Y_i$ contains the complete tangential data at its radius across all boxes. In each band suppress the band index and put
$$
 W_i f=1_{G_i}\left(f-\frac{E_\mu[1_{G_i}f]}{\mu(G_i)}\right),
 \qquad H=\prod_{i=1}^m1_{G_i},\qquad
 A=W_{m+1}\,\mathsf{cen}\, E_\mu[H W_0\,\cdot\mid Y_{m+1}].
$$
Use the centered invariant spaces of S §8 and $P_*=1_{(1/4,1]}(A^*A)$, $\Pi=1_{(1/4,1]}(AA^*)$, $B=\Pi A=AP_*$, $E=(1-\Pi)A$. Tensor each map with identity on $l$ real degree slots. Let $J$ shift slots up one, dropping overflow, and $T=B+rJE$ with $1\le r<2$.

For a fixed unit Pauli component $t$, start with $x_0=(E_\mu[b_D\mid Y_{\rm first}],0,\ldots,0)$ and $y_N=(r^{-a}g)_{0\le a<l}$ where $g=E_\mu[t\cdot F_0\mid Y_{\rm last}]$. Compute $y_j=T_j^*y_{j+1}$ before the forward compression. Define
$$
 u=\widehat{\Pi y_{j+1}},\qquad v=\widehat{(1-\Pi)y_{j+1}},\qquad
 a_j=\langle Bx_j,u\rangle,\quad c_j=\langle rJE x_j,v\rangle,\qquad
 x_{j+1}=a_j u+c_j v,
$$
with $\widehat 0=0$ and unit normalization otherwise. Both projections discard only terms perpendicular to the suffix. Thus $\langle x_j,y_j\rangle=\langle x_{j+1},y_{j+1}\rangle$. Before compression slot $a$ is $r^a$ times the corresponding coefficient in the partial product of $B+\zeta E$, and overflow never contributes again. Therefore the preserved pairing equals $t\cdot D_{\rm slow}$. This proof also allows $r=1$. Recompute all suffixes and compressed arrivals when changing $r$. For the one-copy version $T=A$, $J=1$, $r=1$, $y_N=g$, the pairing is $t\cdot D_{\rm reg}$.

Now use the slotwise real Hilbert norm for **$H\,d\mu$ without division by its mass**. For $x_j\ne0$ let
$$
 x=W_0 x_j/\|x_j\|_{\rm wall},\qquad U=W_{m+1}u,\qquad V=W_{m+1}J^*v .
$$
In this space the two exact scalars are
$$
 \alpha=a_j/\|x_j\|_{\rm wall}=\langle x,U\rangle,\qquad
 \xi=c_j/(r\|x_j\|_{\rm wall})=\langle x,V\rangle .                \tag{2}
$$
Indeed $J^*$ commutes with $\Pi$, the centering drops against the centered projected test, and the remaining conditional expectation integrates to the indicated pairing. Also
$$
 \|x\|\le1,\qquad \|aU+bV\|^2\le a^2+b^2\qquad(a,b\in\mathbb R).    \tag{3}
$$
The vectors $u,J^*v$ are orthogonal contractions in the original wall norm. Apply the common projection $W_{m+1}$ and restriction to $H$. Orthogonality after restriction is unnecessary. The actual squared step ratio is $\alpha^2+r^2\xi^2$ even for a zero suffix direction. The slow deficit is $1-\alpha^2$. For zero arrivals the step is zero and the deficit is one. Use $x=0$ there.

All linear steps on $G,L,C$ use the same suffixes. In particular the **unnormalized** scalars for $C$ are the differences of those for $G$ and $L$. Perform this subtraction before normalization. Projection on the auxiliary spaces below is also common to the three if they are included as one family.

## 2. Finite propagation on the actual masked marginal

Integrate to the tangents of this band under $H\,d\mu$. Its density is a product of two end factors, one-wall factors and successive pair factors. To see this, group faces by the minimum and maximum radii of their vertices. These differ by at most one. Each set of normal links between consecutive levels enters only that pair, so integrate them against their Haar factors there. Tangential faces are counted once. On the inner side the factor multiplying the pinned Wilson weight in $\mu$ is $(1/a+e^{S_0}/b)/2$ and lies inside the first separating wall. Integrate both sides with all their own pins and weights as in S §6. This gives the end factors, which may couple boxes. Each internal indicator reads just its own wall. The gauge action with the trial frame fixed preserves the law, the masks and the coordinate sigma fields, hence intertwines all predictions. The proof uses no independence across boxes or choice of singular basis.

For $e=0,1$ let $P_e$ integrate all levels of parity $e$ conditional on the others in this marginal. They are orthogonal projections, with null fibers immaterial. At fixed opposite parity the selected levels have a product law by the displayed factorization, with their actual adjacent factors and normalizers. Define
$$
 K=(P_0+P_1)/2 .
$$
For any $z'$ supported on levels $0,\ldots,j$, $j<m$, $P_e z'$ can read up to $j+1$ only. Unused selected levels integrate to one. For any terminal test $y$, $P_e(z'y)=(P_e z')(P_e y)$ since if the last level is selected it is separate from all selected levels used by $z'$. Apply first to bounded scalar components and pass by $L^2$ approximation. Integrating proves $\langle K z',y\rangle=\langle z',y\rangle$. Induction gives
$$
 \langle K^i x,y\rangle=\langle x,y\rangle\quad(0\le i\le m),       \tag{4}
$$
for every input and terminal test, in particular for $U,V$. The argument even allows one more step for this parity update. We use the conservative $m$ throughout. No $K$-iterate is substituted into the definition of $A$.

For the formal representation take a fair independent coin, $P$ acting as $P_e$ on slice $e$ and $Q$ the projection onto functions constant in the coin. Identify the marginal Hilbert space with $Q$. On it $K=QP$, a positive self-adjoint contraction. The following arguments apply to any such pair of projections satisfying (4).

## 3. A relative estimate through diffusive time

Let $L_0=(2P-I)(2Q-I)$, an isometry with isometric inverse. On $Q$, $4Kx=2x+L_0x+L_0^{-1}x$. Set $c(t,j)=\langle L_0^j K^t x,y\rangle$. For $j\ge1$,
$$
 4c(t+1,j)=c(t,j-1)+2c(t,j)+c(t,j+1),\qquad
 2c(t+1,0)=c(t,0)+c(t,1).
$$
For the boundary equation use $(2Q-I)y=y$. The column $j=0$ is constant through time $m$ by (4). Solving the boundary equation for the next column, then the interior equations in order, gives $c(t,j)=\langle x,y\rangle$ whenever $t+j\le m$.

Write $h=\|x-y\|$. Then $\|L_0^j x-y\|=h$ through distance $m$. Every further hop by $m$ costs at most $\|L_0^m x-x\|\le2h$. Hence the squared distance is at most $(1+8(j/m)^4)h^2$ for all $j$, using $(1+2u)^2\le1+8u^4$ for $u\ge1$. The quantity $\|x\|^2+\|y\|^2-2c(t,j)$ follows the same averaging recurrence. A majorant with the same recurrence and the indicated initial values is
$$
 \left(1+\frac{8j^4+24tj^2+6t^2-2t}{m^4}\right)h^2
$$
by expansion. Induct in $t$ and take $t=2s,j=0$. Self-adjointness gives
$$
 \|x\|^2+\|y\|^2-2\langle K^s x,K^s y\rangle
 \le C\|x-y\|^2,\qquad C=1+\frac{24s^2-4s}{m^4}.                \tag{5}
$$
In particular $1\le C\le131/128$ when $32s\le m^2$. The error here goes to zero with the initial mismatch. See [Electric face tests §12](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md) for the additive bound on long paths. Applying (5) to both signs also gives
$$
 |C\langle x,y\rangle-\langle K^sx,K^sy\rangle|
 \le (C-1)(\|x\|^2+\|y\|^2)/2 .
$$

Put $y=\alpha U+\xi V$, $b'=\alpha^2+\xi^2$. Then $\langle x,y\rangle=b'\ge\|y\|^2$ by (2)–(3). The left side of (5) is at least $\|x\|^2-\|K^s x\|^2$ by contraction and $\|K^s x-K^s y\|^2\ge0$. Its right side is at most $C(\|x\|^2-b')$. Therefore
$$
 \alpha^2+\xi^2\le\|x\|^2-C^{-1}
                         \big(\|x\|^2-\|K^s x\|^2\big).           \tag{6}
$$
This proves (1) for the arrivals at every $r$ of §1, including $\sqrt2$. At $r=1$ the left side is exactly the full step ratio. For $r>1$ the fast square in that ratio carries $r^2$. Use R (4) with (1) or the weighted test below.

## 4. Finite signed moment matrices at both ends

Fix any finite input family $f$ including $x$ and terminal family $g'$ including $U,V$ from this band. One may use all three currents and all three force directions from the same trial, with zeros retained. This permits subtraction of differences coming from **another** signed column. For $k+d\le m$ form
$$
 M_f(k)=\operatorname{span}\{K^i f_a-f_a:0\le i\le k,\ a\},\qquad
 Z_f(k)=I-\operatorname{proj}_{M_f(k)}
$$
and similarly $M_{g'}(d),Z_{g'}(d)$. Write $z=Z_f(k)x$, $U'=Z_{g'}(d)U$, $V'=Z_{g'}(d)V$. The simultaneous identities are
$$
 \langle Z_f(k)f_a,Z_{g'}(d)g'_b\rangle=\langle f_a,g'_b\rangle . \tag{7}
$$
Indeed for $j\le d$, $K^j g'_b$ is orthogonal to every generator of $M_f(k)$ by moving $K^j$ to the first side and applying (4) twice. Thus $Z_f(k)f_a$ has the original pairing with every $K^j g'_b$. It is orthogonal to $M_{g'}(d)$, proving (7). Each residual minimizes the norm on its translate of the indicated span, by Pythagoras. This applies also to every linear combination within a family.

Let $\Gamma$ be the two-by-two Gram matrix of $U',V'$ and $D_r=\operatorname{diag}(1,r)$. Cauchy gives, for $w=(\alpha,\xi)^{\mathsf T}$,
$$
 ww^{\mathsf T}\preceq\|z\|^2\Gamma,\qquad
 \alpha^2+r^2\xi^2\le\|z\|^2\lambda_{\max}(D_r\Gamma D_r).        \tag{8}
$$
Test the first inequality on $(a,b)$ and use the squared norm of $aU'+bV'$, keeping $2ab\langle U',V'\rangle$. For the second use $(a,b)=(\alpha,r^2\xi)$ and divide by $\alpha^2+r^2\xi^2$ if positive. Thus the slow deficit alone is at least $1-\|z\|^2\|U'\|^2$. Take the best split, including endpoint splits. The inputs and outputs to this test are the original arrivals and suffixes. They are never replaced in the recursion.

For fixed input and terminal families the two same-side residual Gram matrices are available from same-side moments through orders $2k$ and $2d$ by self-adjointness and finite least squares. Projections require no inverse of a singular Gram matrix. For example enumerate generators, subtract preceding orthogonal projections, and normalize with zero sent to zero. This also proves measurability, together with S §8 and the conditional kernels in §2.

For a single input and $k=m$ the optimal squared residual has the form
$$
 \Lambda_x=\min_{\sum_{i=0}^m c_i=1}
        \sum_{i,j=0}^m c_i c_j\langle K^{i+j}x,x\rangle
         =\|Z_{\{x\}}(m)x\|^2.                                  \tag{9}
$$
Indeed the affine space is exactly the set of $\sum_i c_iK^i x$ with that constraint. Any terminal vector of norm at most one satisfying (4) has squared pairing at most $\Lambda_x$. The normalized residual attains that bound among **all vectors with those moments**, since $\langle K^i x,z\rangle=\|z\|^2$ for $0\le i\le m$. Zero is automatic. This optimality concerns moment information alone. The normalized residual need not be a terminal wall function.

With any enlarged input family, $k=m,d=0$, (3) gives $\Gamma\preceq I$. The same residual identity holds and (5) with $y=z$ gives the chain
$$
 \alpha^2+\xi^2\le\|Z_f(m)x\|^2\le\Lambda_x
 \le\|x\|^2-\frac{128}{131}(\|x\|^2-\|K^s x\|^2).                \tag{10}
$$
Indeed the argument for (6) only needs $\langle x,z\rangle=\|z\|^2$ and the moments. If one uses R §3 as well, $\alpha^2+\xi^2\le\theta^2$ by the orthogonal left ranges and the norm of $A$ applied slotwise. This bound can be intersected with (10).

### Explicit spectral interval

For the scalar spectral measure $\nu_x$ of $K$ with total mass $\|x\|^2$ use $a=1+2/(m^2-1)$ and $p(t)=T_m((a+1)t-1)/T_m(a)$. Here $T_j$ is the first coordinate of the recursion starting at $(1,0)$ and updating
$$
 (T,U)\longmapsto (zT+(z^2-1)U,\ T+zU).
$$
The invariant $T^2+(1-z^2)U^2=1$ gives $|T_j|\le1$ on $[-1,1]$. On $z\ge1$ both coordinates increase weakly with $z$ by induction. There $U_j\ge j$ and $T_j\ge1+j^2(z-1)$, since the next first coordinate increases by at least $(1+2j)(z-1)$. Thus $T_m(a)\ge3$, $p(1)=1$, and $p^2\le1$ on $[0,1]$ with $p^2\le1/9$ through $1-m^{-2}$. Equation (9) yields
$$
 1-\Lambda_x\ge1-\|x\|^2+
             \frac89\,\nu_x([0,1-m^{-2}]).                       \tag{11}
$$
One can retain $1-T_m(a)^{-2}$ in place of $8/9$. On paper $T_m(a)=\cosh(2m\,\operatorname{arctanh}(1/m))\ge\cosh 2$ by the same recurrence. This interval concerns the auxiliary redraw. The singular cutoff in (2) is still that of the genuine invariant transfer.

## 5. What the actual rough sector can contribute

Here is a uniform application at every fixed trial. Choose $\ell\ge2,C_1$ for deficit one in [root 2927](Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean), enlarging the ball if necessary. At each internal level at distance at least $\ell+4$ from both endpoints, in each box take just the positive plaquettes with all four links tangential there. Mark those with $2-\operatorname{Re\,tr}U_p\ge1$. On this set of plaquettes join bases within torus maximum distance $2\ell+4$, allowing all orientations. Put
$$
 J_0=6(4\ell+9)^4,\quad M=\lceil R^{3-1/32}\rceil,\quad
 L_1=\lceil g_0 R/\log R\rceil,\quad g_0\ge1,\quad 0<\rho\le1 .
$$
Call the level bad if in some box at least $M$ faces are marked or a connected set of $l'\ge L_1$ faces has at least $\rho l'$ marks. Write $\mathcal B$ for their union over the tested levels. Uniformly at both tangential endpoints,
$$
 \Pr_\mu(\mathcal B\mid Y_0,Y_{m+1})\le\varepsilon_b,\qquad
 \varepsilon_b=nm\left(e^{-M\log R/(160J_0)}+
                         e^{-\rho g_0 R/(100J_0)}\right)           \tag{12}
$$
eventually.

For completeness, use the counting argument of First crossings with the two extra held walls. Each tested ball misses both walls, the cores and all pins by the clearance and S §6. Condition off the ball in the original full field. The additional weight is fixed in its links, so the conditional estimate of root 2927 has oscillation zero. A specified independent set of $k$ marks costs at most $(C_1 e^{-\beta/4})^k\le R^{-k/24}$ by successive conditioning, including after fixing the endpoints. Here the physical leading coefficient of $\beta/4$ in $\log R$ is $11/(24\pi^2)>1/24$. Each wall per box has at most $C_2R^3$ tangential faces and closed graph neighborhoods have size at most $J_0$. Greedy deletion among $M$ marks gives $k=\lceil M/J_0\rceil$. The union bound is at most $(eC_2R^3/k)^kR^{-k/24}\le R^{-k/160}$ eventually. A tree traversal counts at most $C_2 R^3 J_0^{2l'}$ connected sets. Enumerate at most $2^{l'}$ subsets of marks and use at least $\rho l'/J_0$ independent marks. The geometric tail from $L_1$ is eventually bounded by the second exponential in (12). Sum over boxes and levels. No patch success or roughness restriction was included in the conditioning for the ball estimate.

For every normalized arrival and the actual two suffixes this gives
$$
 \|1_{\mathcal B}x\|^2\le\varepsilon_b,\qquad
 \|1_{\mathcal B}(aU+bV)\|^2\le\varepsilon_b(a^2+b^2),\qquad
 \left\|\binom{\langle1_{\mathcal B}x,U\rangle}
                    {\langle1_{\mathcal B}x,V\rangle}\right\|_2
       \le\varepsilon_b .                                       \tag{13}
$$
Indeed drop $H\le1$ in both square estimates, condition on the endpoints and use the original wall bounds. Then use Cauchy for every linear combination. This is a **linear** probability cost even for the signed singular vectors with only $L^2$ bounds.

There is an alternative that avoids perturbing either coordinate. Decompose $H\,d\mu$ into the two disjoint restrictions to $\mathcal B^c,\mathcal B$. On the first use the parity redraw $K_g$ of that restriction, which still has the product factorization of §2 since passing all the tests adds one indicator per wall. On the second use the identity. The resulting direct sum satisfies (4) by addition and has the same projection representation, using identity on each frozen coin slice. With $x_g=1_{\mathcal B^c}x$ and $x_b=1_{\mathcal B}x$ one gets at $k=m$
$$
 \alpha^2+\xi^2\le
 \|x_b\|^2+\|Z_{f_g}(m)x_g\|^2
 \le \min(\varepsilon_b,1-\|x_g\|^2)+\|Z_{f_g}(m)x_g\|^2.         \tag{14}
$$
Every generator of the difference space vanishes on the frozen summand. In (1) the redraw loss is now exactly $\|x_g\|^2-\|K_g^s x_g\|^2$. The same separation works at the other end in (8). There is no change to $P_*,\Pi$, to either normalization, or to the original signed recursion. This construction estimates the part of the trial carried by rough **tangential** configurations. It gives no estimate on rough normal faces and requires none.

## 6. From the step to CG418 (51)

Use $r=1$. For each of the three fixed frame directions and each $D=L,C$, take $q_j$ to be the minimum of one and the right sides of (8) over the finite splits, using the common families of §4. One may include (14), R's $\theta^2$, and both redraw choices. Set $q_j=0$ at zero input. Simpler valid choices are (9) or the last term of (10). Multiplying the step bounds and using the preserved pairing gives
$$
 |t\cdot D_{\rm slow}|^2\le
 l\|g_t\|^2\|x_0\|^2\prod_{j<N}q_j .                             \tag{15}
$$
The three terminal prediction energies sum to at most $B_F^2$. For the one-copy run use its own $q_j$ and omit $l$ to estimate $D_{\rm reg}$ directly. Different degree weights or different runs may be minimized at the level of valid final bounds.

At pivot $i$ sum the right sides of (15) over the three components to obtain $M_{D,i}(z)$. Keep the original admissible test degree, cavity convention and Haar argument, and put
$$
 \widetilde H_i=\tilde a_i^2\tilde b_i,\quad
 Z_{i,\phi}=\int\phi^2\widetilde H_i^2 dz,\quad
 p_{D,i}^2=\sup_{Z_{i,\phi}>0}
       \frac{\int\phi^2\widetilde H_i^2 M_{D,i}\,dz}{Z_{i,\phi}} .
$$
Then $s_{D,i}\le p_{D,i}$. With $\omega_i=(r_i-R)/R$ let
$$
 U_*^2=\sum_i(\omega_i p_{L,i}^2+\omega_i^2 p_{C,i}^2),\qquad
 \Delta=\Xi/(1-\Xi)+2^{1-l}.
$$
We have $S_*^2\le U_*^2$. Using S (23),(25) and CG418 (13), the price for each comparison in (51) is
$$
 P_{D,i}=p_{D,i}+12\beta B_D\Delta+R^{-16}.
$$
Indeed take the triangle inequality in that same localized norm. Equivalently $\int\phi^2|\widetilde J_D|^2 dz\le P_{D,i}^2 Z_{i,\phi}$ for every test, with a null square automatic. The correction numerator retains $|\widetilde J_G|^2+|\widetilde J_L|^2-2\widetilde J_G\cdot\widetilde J_L$, including $r_i\ge6R/5$. No independent trial or fresh posterior enters the denominator. For the one-copy run omit $2^{1-l}$ from the price for (51), restoring it if bounding $s_{D,i}$ instead.

Since $N_p\le2304nR^4$, a second triangle inequality in the weighted list gives
$$
 \mathcal T\le U_*+
 576\sqrt n\,\beta R^2\sqrt{B_L^2+B_C^2}\,\Delta+
 48\sqrt{2n}\,R^{-14}.                                          \tag{16}
$$
The two errors together are at most $(48\sqrt2+1)\sqrt n R^{-14}$ eventually by S (27). Thus $p_{D,i}\le J_D/R^2$ suffices for $U_*^2\le2304(J_L^2+J_C^2)n$. For a specified budget $C_*n$ leave the errors in (16) as slack below $\sqrt{C_*n}$.

### What would suffice on the remaining sector

For a positive $J_D$, on each nonzero run a sufficient test is
$$
 \frac1N\sum_{j<N}(1-q_j)\ \ge
  1-\left(\frac{J_D^2}{l B_F^2 B_D^2 R^4}\right)^{1/N}.            \tag{17}
$$
Apply arithmetic-geometric means in (15), retaining the individual terminal energies when summing. One can instead use the sharper $\sum_j-\log q_j\ge\log(l B_F^2 B_D^2 R^4/J_D^2)$ with $-\log0=+\infty$. On the two-loop schedule $B_C=O_{n,h}(R^5)$ and $\beta=O_\delta(\log R)$. The following eventual means with a fixed positive margin suffice. Each row is a separate test.

| Quantity averaged over bands | $L$ | $C$ |
|---|---:|---:|
| $1-q_j$ | $1-e^{-4/80}$ | $1-e^{-14/80}$ |
| $\Vert x_g\Vert^2-\Vert K_g^s x_g\Vert^2$, $s=\lfloor m^2/32\rfloor$ | $\frac{131}{128}(1-e^{-4/80})$ | $\frac{131}{128}(1-e^{-14/80})$ |
| $\nu_{x_g}([0,1-m^{-2}])$ for $K_g$ | $\frac98(1-e^{-4/80})$ | $\frac98(1-e^{-14/80})$ |

The second and third rows use (10)–(14) and ignore the additional missing mass. They also work for the full interior mask without any rough split. A zero arrival already gives zero price for that component. The integrated condition (16) is weaker than these pointwise tests.

**Open.** There is no proof here of (17), or of the requisite integrated estimate on $U_*$. For example, a common invariant scalar fixed by both redraws would have all moment differences zero. Even without an exact invariant, concentration close to one in the redraw spectrum is a remaining possibility. This illustrates the limitation of the moment argument and supplies no counterexample for the Wilson measure. The [flat-cube](Aperanton/TheProjectedSignedWilsonScoreOnFlatCubesAtEveryHeldExterior4D.lean) and [close-pair](ConjugacyAnglesOfTwoDrawsAtAWilsonWall4D.md) bounds in the subsequent main calculations, and the rare sector (12), do not bound the signed energy retained on their complements.

For CG418 the leading constants and $\gamma>0$ must be fixed before the tuple, with eventual onset allowed to depend on it. Require the weighted budget simultaneously for all signs off one ordinary event per placement of probability at most $C_{n,h,\delta}e^{-\gamma R}$. A union over signs costs $2^n$ in that prefactor. Equation (12) costs nothing in this history event. For exact features (22),(52) of CG418 then give the uncut bound
$$
 \sqrt{V_\epsilon}\le\frac{\pi}{\sqrt8}
 \left(\frac{\mathcal T}{1-\tau_{\rm loc}}+48\sqrt{2n}R^{-14}\right).
$$
Use the inflation of (52) for approximate features. Finally restore the moving cuts of CG418 (43)–(45) with the trial and parent likelihood retentions and both ordinary subtractions of [R §4](SignedSlowOverlapsAtAPinnedWilsonTrial4D.md). For $v_c=6\lfloor R/8\rfloor^4$, $M_c\le n(4R+1)^4$, add $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$ at square-root level and $M_c e^{-4v_c}$ once in ordinary failure. An empty tuple costs zero.

## 7. Formal scope

[Lean source](Aperanton/DiffusiveDeficitsOfTheSignedWilsonOverlaps4D.lean) and [axiom probe](Probes/DiffusiveDeficitsOfTheSignedWilsonOverlaps4D/Axioms_DiffusiveDeficitsOfTheSignedWilsonOverlaps4D.lean).

- `row_bound` and `moments_of_locality` give (3)–(4) from contraction and support hypotheses.
- `comparison`, `mismatch`, `time_price`, `signed_correlation`, `deficit` and `two_coordinate_loss` give the diffusive comparison and the normalized step. `signed_product` uses the endpoint lemma of R.
- `test_pair`, `test_energy` and `filtered_coordinates` handle arbitrary signed polynomial tests. `residual_min`, `residual_pair`, `joint_gram` and `gram_price` give the two-sided minimum and weighted scalar implication. `optimal_residual` and `residual_heat` retain the preexisting norm loss. `filter_bound` and `filtered_mass` check the scalar filter and integrated $8/9$ estimate.
- The Wilson disintegration, identification of the concrete Hilbert spaces, joint spectral measure interpretation, rough-sector application of root 2927, measurable assembly and asymptotic thresholds are paper proofs. The Lean results state their hypotheses explicitly. The uniform physical price in (51) remains open.
