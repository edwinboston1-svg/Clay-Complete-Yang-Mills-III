# Central signs and noisy rotations at the Wilson trial

27 December 2026. At every actual pin, observing only finitely many even harmonics per link in a free annulus preserves both signed currents up to an exponentially small error. The result uses a noisy observation and a two-copy exchange. It includes the undisclosed central signs, the physical trace-sign defects and the continuous error in the observed rotations. The surviving scalar is a correlation of the observation densities with their actual denominators. I obtain a bound on it which is insufficient for CG418 (51).

## 1. One trial, two laws

Use [the source and order](WilsonCurrentsThroughOneJointSeparatingLayer4D.md#1-physical-variables-and-pinning) of CG418, RC327 and LF274. Take the two head constants, target $C_{\rm tar}>0$ and rate $\gamma>0$ before the ordered repeated tuple and physical separation. Onset can depend on them. In a fixed placement take the entire actual incoming stopping prefix $h$ and one fresh link at argument $z$ in the prescribed invariant frame. Hold the earlier paths, solves, tethers and other evidence. Integrate the undisclosed links, including in incomplete records, without conditioning on future acceptance. Use uncut kernels before the endpoint restoration in §7.

With $H=\lfloor R/2\rfloor$, $u_j=32R\sigma_j/c_{h_j}$, use $X=(H+1)^4\sum_j u_j\psi_{h_j}(z_j)$ and $T=\exp(\sum_j u_j\sum_{v\in z_j+[0,H]^4}\psi_{h_j}(v))$. The heads have the $01$ electric face and the time-transported $12$ or $23$ magnetic difference, with their original periodic ordinary centers. Write $A_X=32(H+1)^4\sum_j |u_j|$, so $\operatorname{osc} X\le A_X$. For Wilson weight $w$ with all held factors, $(a,b,x)=\int w(1,T,X)dU$, $(A_0,B_0,X_0)=\int(a,b,x)dz$. The children and incoming kernels use
$$
 p=w/a,\quad q=wT/b,\qquad w/A_0,\quad wT/B_0 .
$$
The likelihood and signed site increments are $\log(b/a)-\log(B_0/A_0)$ and $x/a-X_0/A_0$ minus that likelihood. Write $F=\nabla_z\log w$, with all six faces, $|F|\le12\beta$,
$$
 L=E_qF-E_pF,\qquad G=\operatorname{Cov}_p(F,X),\qquad C=G-L .
$$
The auxiliary observation below is made at this fixed $h,z$. No data from it enter the physical stopping rule.

In each separated lifted box take the closed cubical annulus
$$
 A=\{s\le \|x-z_j\|_\infty\le t\},\qquad
 s=\lfloor5R/8\rfloor,\quad t=\lfloor7R/8\rfloor.
$$
Take all its unit cells including both boundary complexes. Use the disjoint union over boxes, also denoted $A$, and set $d=t-s$. The schedule gives $N>8R+8$, distance at least $16R/3$ between centers, $\beta=\Theta_\delta(\log R)$. All edges of $A$ and any fixed-width enlargement are free eventually. The source is inside and the score and all earlier evidence outside. This includes detours reaching radius $R$. Every plaquette off the annuli lies on the inner or outer side with any shared edges on the corresponding boundary. This follows since a unit cell has integer minimum and maximum sup radii differing by at most one. The outside can wrap around the torus and communicate between all boxes.

## 2. A sign-free observation of the rotations

Identify $SU(2)$ with unit quaternions. Put
$$
 \eta=2^{-12}\beta^{-1/2},\qquad m=\lceil 2^{400}\sqrt\beta\rceil .
$$
These large numerical constants simplify the counting and are independent of the tuple. Given a raw field, observe a unit quaternion $V_e$ independently on each edge $e$ of $A$ with probability density against Haar
$$
 k_m(V_e,U_e)=\frac1m\left(\frac{\sin(m\theta)}{\sin\theta}\right)^4,
 \qquad \cos\theta=\operatorname{Re}(V_e^{-1}U_e) .              \tag{1}
$$
Use continuous values at the ends. This is even in either argument and polynomial of degree at most $4(m-1)$ in each. The square of $\sin(m\theta)/\sin\theta$ is the sum of $\sin((2j+1)\theta)/\sin\theta$ for $0\le j<m$. Those functions are orthonormal under $(2/\pi)\sin^2\theta\,d\theta$, proving normalization. With $r=\min(\theta,\pi-\theta)$,
$$
 \Pr(r>\eta\mid U_e)\le\frac{4\cot\eta}{\pi m}
                         \le 2^{-384}.                           \tag{2}
$$
The first bound integrates $2\csc^2\theta/(\pi m)$ between the two cutoffs. Denote the product likelihood by $K(V,U)$, and $P(V)=E_p K,\ Q(V)=E_q K$ against product Haar $dV$. They are positive by the full support in the free annulus. Use $p_V=pK/P,\ q_V=qK/Q$.

For an observable $f$ let $f_p(V)=E_{p_V} f$, and likewise $f_q$. In particular $x_p(V)=E_{p_V}X$. Define the exterior estimate and the retained currents
$$
 f_*(V)=\frac{P F_p+Q F_q}{P+Q},\qquad
 L_*=\int (Q-P)f_*\,dV,\qquad
 G_*=\int P(x_p-x/a)F_p\,dV,\qquad C_*=G_*-L_* .                \tag{3}
$$
The exact differences are
$$
\begin{aligned}
 L-L_* &=\int\frac{2PQ}{P+Q}\,(F_q-F_p)\,dV,\\
 G-G_* &=\int P\operatorname{Cov}_{p_V}(F,X)\,dV .              \tag{4}
\end{aligned}
$$
The first follows by expanding $QF_q-PF_p$, the second by conditional covariance. In particular it would be wrong to integrate the difference $F_q-F_p$ against $Q$ and then apply an ordinary tail to both copies.

Use the following two auxiliary pair measures, on the same $V$ in both copies:
$$
 \mathcal M_L=\frac{2PQ}{P+Q}dV\,q_V(dU^0)p_V(dU^1),\qquad
 \mathcal M_G=P\,dV\,p_V(dU^0)p_V(dU^1).                        \tag{5}
$$
The first has mass at most one. Each one-copy marginal including $V$ is bounded by twice its own joint child-observation probability, since $2PQ/(P+Q)\le 2P,2Q$. The ordinary pair has the exact ordinary marginals. The residual integrands in (4) are $\Delta F=F^0-F^1$ and $\Delta F(X^0-X^1)/2$ respectively. These synchronized experiments are derived directly from the separately normalized children. They change neither the ordinary histories nor the original trial measure. They are different from the independent-copy experiment for the absolute path moments in [Separate costs](SeparateOverlapCostsForTheTwoWilsonChildren4D.md).

One can also complete a coupling with the **exact** two normalized marginals. Put $J=\min(P,Q)$ and $b_J=1-\int J$. Give the synchronized product $q_V\otimes p_V$ mass $J\,dV$. Add the product of $(Q-J)dV\,q_V$ and $(P-J)dV'\,p_{V'}$ divided by $b_J$, omitting it if $b_J=0$. The first marginal is $Q\,dV\,q_V=qK\,dV$ and the second $P\,dV\,p_V=pK\,dV$. Integrating (1) gives exactly $q,p$. Its unsynchronized contribution to $L$ is
$$
 \int[(Q-J)F_q-(P-J)F_p]\,dV .
$$
Here the trial $z$ is still identical. In (4) the harmonic weight $2PQ/(P+Q)$ is a convenient algebraic subprobability, **not** the common part of this coupling. The same error proof works with $J$ or $2PQ/(P+Q)-J$ in its place. For the incoming calculation use $P^-(V)=\int a(z)P_z(V)dz/A_0$, $Q^-(V)=\int b(z)Q_z(V)dz/B_0$. Conditioning on $z$ in each component gives exactly the observation laws just used.

## 3. Which cube identity holds

Use additive cochains over $\mathbb F_2$ with coboundary $\partial$ (sum over faces of the next cell). For each oriented positive edge write $U_e^i=(-1)^{s_e^i}D_e^i$, with $D_e^i$ the lift nearer to $V_e$ in spherical angle. At the equator choose the lift by a fixed rule on the antipodal pair. This is an equivariant sign convention off a null set. Inverse occurrences use the inverse lift with the same central sign. Let $R_f^i$ be the **ordered product of the four lifts**, including their inverses. Then
$$
 U_f^i=(-1)^{(\partial s^i)_f}R_f^i,\quad
 \xi_f^i=(\partial s^i)_f+\kappa_f^i,\quad
 \kappa_f^i=1_{\{\operatorname{Re}R_f^i<0\}},\quad
 \xi_f^i=1_{\{\operatorname{Re}U_f^i<0\}} .
$$
The sign equality holds away from trace zero, a Haar-null set also under (5). At a cube $B$ one has
$$
 (\partial\xi^i)_B=(\partial\kappa^i)_B,\qquad
 c=\partial(s^0+s^1)=\xi^0+\xi^1+\kappa^0+\kappa^1,\qquad
 \partial c=0 .                                                 \tag{6}
$$
The physical sign product around a cube may therefore be negative. The exact last identity holds because every edge occurs twice. Only $c$ is used to build the exchange. Changing the common lift convention can change the factors in the first two identities. No flatness of either rotation field is required.

Call a face compulsory if any one of its four observed links has $r>\eta$ in either copy, or if $c_f=1$. For a face of the second type with all distances at most $\eta$,
$$
 \|U_f^0+U_f^1\|=\|R_f^0-R_f^1\|\le8\eta .
$$
Indeed the corresponding lifted factors differ by at most $2\eta$ in chord distance and unit multiplication and inversion are isometries. If both physical deficits $2-\chi(U_f^i)$ were below one, both real parts would exceed $1/2$. This contradicts $8\eta<1$. Thus a compulsory face has a large observation error or a physical rough face in at least one field. A defect in the physical trace signs with $c_f=0$ is allowed and will be handled by the exact paired weight.

## 4. The local exchange cost

The claim is pointwise for the **log of the product** of two Wilson plaquette weights on a noncompulsory face. It would be false for a single general plaquette weight. Fix its common sign exponent $b_f=(\partial s^0)_f=(\partial s^1)_f$ and let $M(x_1,x_2,x_3,x_4)=\operatorname{Re}(x_1x_2x_3x_4)$ in the original order of traversal. Write $a_i,b_i$ for the two corresponding lifted occurrences, using inverses when prescribed. Inversion on unit quaternions is conjugation, real linear as a map of the ambient vector space. $M$ is multilinear and has absolute value at most the product of the four norms.

Given any subset $S$ of the four slots and its complement $T'$, use $M(a_S,b_{T'})$ to fill the four slots in their original order. The change up to sign in the paired log weight, divided by $2\beta(-1)^{b_f}$, is the rectangle
$$
 M(a_S,a_{T'})+M(b_S,b_{T'})
       -M(b_S,a_{T'})-M(a_S,b_{T'}).                            \tag{7}
$$
In the expansion about the $a$'s a difference monomial survives only if it meets **both** $S$ and $T'$. The constant has coefficient $1+1-1-1=0$. A first difference at $i\in S$ occurs once in the second and once in the third term, and one at $i\in T'$ once in the second and once in the fourth. This covers every slot, including a reversed occurrence. There is no permutation of multiplied quaternions. For a bound telescope the changes of $S$ one slot at a time, and within each of those differences telescope $T'$ one slot at a time in the same order in both terms. Each summand has a single $b_i-a_i$ and $b_j-a_j$ in their two slots, and unit entries elsewhere. Hence
$$
 |\Delta\log W_f|\le
 2\beta\sum_{i\in S,j\in T'}\|a_i-b_i\|\|a_j-b_j\|
 \le32\beta\eta^2=2^{-19}.                                     \tag{8}
$$
Here $W_f$ is the product with coefficient $2\beta$ on each real part. The same estimate compares **any** two exchange patterns by starting at the first pattern. The paired log error controls the relative weight. A bound on an unnormalized absolute difference without the weight would not follow.

Set $m_f=\min W_f$ over all these patterns with the common sign held. Split $W_f=m_f+(W_f-m_f)$. Mark the second summand active. Conditional on the field pair and observation the marks are independent, with probabilities at most $1-\exp(-2^{-19})\le2^{-19}$. Compulsory faces use their entire original product and are active with certainty. Changes at the seam of the exchange on a nonactive face cost nothing in the expanded measure because its factor is the same minimum. This is an exact expansion of the product via positive summands. There is no multiplication of the upper bound (8) by the area of a seam.

## 5. Seams, boundaries and winding

Join active faces when they share an edge or lie in a common 3-cell in $A$. Mark all components meeting the outer boundary, using even vertex contact. Call their union $B$. The crossing event $\mathscr C$ means that some such component meets the inner boundary. On its complement let $c^+$ equal $c$ on $B$, zero elsewhere. At a 3-cell all nonzero $c$ faces are active and adjacent. Either all of those terms were kept or all were removed. Thus $\partial c^+=0$. It vanishes on the inner boundary and equals $c$ on the outer one.

There is an edge cochain $\alpha$ with
$$
 \partial\alpha=c^+,\quad \alpha|_{\rm in}=0,\qquad
 \alpha|_{\rm out}=(s^0+s^1)|_{\rm out}.                         \tag{9}
$$
Here is the topological check. Each closed cubical annulus is the region between concentric sup-norm spheres. Radially deforming to the inner sphere is a strong deformation retraction. Relative cellular cohomology in degree two for this pair is zero, so the first two conditions have a solution. The remaining discrepancy on the outer wall is a closed 1-cochain by (6). That wall is a cubical 3-sphere and its first cohomology is zero. Extend a vertex primitive there to the annulus, zero on the inner boundary, and add its coboundary to the solution. This proves (9) including all corner edges. Use, for example, the first solution in a fixed binary ordering, depending only on the active set and $s^0+s^1$. The argument is separate in each lifted box. It makes no exactness assertion about a 1-cochain winding around the periodic torus.

Leave the interior fields alone and exchange the **entire exterior** between copies, including all boxes together and all periodic seams. On $A$ add $\alpha$ to both $s^i$, and exchange the two lifted rotations on every edge in a face of $B$ and on the outer boundary. Elsewhere leave the two rotations in place. No other active face shares such an edge, since any active face incident on it would belong to $B$. Equation (9) makes the two definitions agree exactly at both interfaces. There is no condition on global flux sectors. The unconditioned exterior variables are swapped as a whole at the same record and trial, so even exterior winding words go to the other copy.

This transformation preserves the expanded pair measures in (5) on $\mathscr C^c$:

* The unordered lifted pairs and the relative edge signs are unchanged. Thus $c$, the compulsory set, the active marks and the choice in (9) are unchanged. Applying the map twice restores every configuration. Given $V$ the Haar reference for each raw link splits into a fair sign and its hemisphere lift. On pieces with fixed relative signs, exchange pattern and $\alpha$ the map is a sign translation and permutation of equal Haar lift factors, followed by the exterior permutation. These pieces are carried bijectively to their images. This proves preservation of reference volume.
* On active faces of $B$ the sign exponents of the products are exchanged since both acquire $c_f$. Their four rotations are also exchanged. On the other active faces neither face product changes. On inactive faces the common sign exponent is unchanged and $m_f$ is invariant. Thus every expanded weight is preserved, including $W_f-m_f$ when used.
* The observation product $K(V,U^0)K(V,U^1)$ is unchanged link by link by evenness and permutation. In the first of (5) the other factor after cancelling the two observation denominators is $2/(P+Q)$, multiplying $w^0 T^0 w^1/(ba)$. In the second it is $1/P$ multiplying $w^0 w^1/a^2$. The displayed Wilson products here are expanded as above. $V$ is fixed, the tilt remains inside and the exterior factors exchange. All normalizers survive the change of variables. The same check works for any density depending only on $V$ times either conditional pair.
* The vector $\Delta F$ changes sign and $X^0-X^1$ stays fixed. Thus the contributions to both integrals (4) from $\mathscr C^c$ vanish exactly.

### Raw swaps and the two subset parities

Let $E$ be the global set of edges where the **lifts** are exchanged. Put $\rho=s^0+s^1$ and, on every face separately,
$$
 c_{f,E}=\sum_{e\in f\cap E}\rho_e,\qquad
 c_{f,\bar E}=\sum_{e\in f\setminus E}\rho_e
 \quad\text{in }\mathbb F_2 .
$$
Then $c_f=c_{f,E}+c_{f,\bar E}$. Even $c_f$ alone would permit both subset parities to be odd. Swapping the raw links in $E$ without a correction would change both sign exponents by $c_{f,E}$. That operation does **not** satisfy (8) in general.

The actual map can equivalently be implemented as the raw swap in $E$ followed by multiplying **both** copies on every edge by $(-1)^{\lambda_e}$ with
$$
 \lambda=\alpha+1_E\rho,\qquad
 (\partial\lambda)_f=c_f^+ + c_{f,E}.
$$
The net change of either face exponent is $c_{f,E}+(\partial\lambda)_f=c_f^+$. The correction is zero on both boundary edge sets by (9). On an inactive seam face the net change is zero even if $c_{f,E}=c_{f,\bar E}=1$. Inside $B$ the entire face is exchanged and the net change is $c_f$ as required. On other active faces it is zero. Equation (9) constructs the correction simultaneously on **all** seams. There is no restriction on the two subset parities on an inactive face. Central translations preserve Haar and the two likelihoods (1). The charge for nonzero total relative parity is included by activating every such face in §6. No mixed sign times first-order rotation term remains, since the common sign multiplying (7) is restored exactly before taking the difference.

For example take four occurrences equal to $1$ in the first copy and $-1,-1,1,1$ in the second with a lift exchange only at the first occurrence. Both raw subset parities are one. A raw swap would take the product from $e^{4\beta}$ to $e^{-4\beta}$. For a common observation, the two lifts coincide at every occurrence away from the tie set. On an inactive face $(\partial\lambda)_f=1$ restores the two positive products. Equivalently the lifts did not move and $\partial\alpha=0$ on that face. On an active face the exchange rule would never choose this partial pattern.

## 6. Crossing probability under the actual pair measures

Let $\ell,C_1$ be the radius and constant of [root 2927](Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L419) for deficit one. Enlarge the radius if necessary to at least two by the tower property. For any face of $A$ its entire BallLink is free, misses all sources, agrees with the lifted lattice and $2\ell<N$ eventually. Conditional on all other links the multiplier has oscillation zero **on that ball** under either child. In particular $T$ is constant on that fiber, cancels against its own conditional denominator and does not require a comparison of the global normalizers. The held law is the normalized Wilson patch of [Held exterior §1](HeldExteriorAndTheSignedScalarOfThePinnedWilsonTrial4D.md#1-which-filling-and-which-probability). Thus the conditional rough chance is at most $C_1 e^{-\beta/4}$. Apply this under the original one-copy marginal before revealing $V$, never in $p_V$ or $q_V$ at a fixed unlikely observation.

Let $D_0=6(4\ell+9)^4$. Among $j$ distinct faces one can greedily keep at least $j/D_0$ with bases pairwise farther than $2\ell+4$, since there are six base directions of a face and at most $(4\ell+9)^4$ excluded bases at each choice. The other selected rough events are then off the ball at each application. Under either one-copy child the simultaneous rough probability is at most $(C_1 e^{-\beta/4})^{j/D_0}$ at late onset. This follows by iterating the uniform conditional bound. Use $C_1 e^{-\beta/4}\le 2^{-48D_0}$ eventually.

For a fixed simple list of $k$ distinct faces, divide them into three specified groups of sizes $j,l,h$ with $j+l+h=k$. Require a physical rough face in some copy on each of the first group, a large angular error on an incident edge of some copy on each of the second, and noncompulsory active marks on the last. The following bounds include the marginal comparison in (5).

1. For rough faces take the union over assignments to copies. In every assignment at least $j/2$ lie in one copy. Bounding by that marginal gives mass at most $2\cdot 2^j (2^{-48D_0})^{j/(2D_0)}=2\cdot 2^{-23j}$.
2. For large errors there are at most $8^l$ witness assignments. At least $l/2$ faces use one copy and each edge belongs to at most six faces. That copy requires at least $l/12$ distinct large errors. By (2) and the product observation law given that copy alone this costs at most $2\cdot8^l(2^{-384})^{l/12}=2\cdot2^{-29l}$.
3. Given all the fields and $V$, the last group costs at most $2^{-19h}$ in the marks. For the first two groups take the geometric mean of their probability bounds, valid without independence. The resulting bound is at most $2\cdot2^{-11k}$. This includes empty groups.

Every active list admits one of the $3^k$ assignments by §3. There are at most $M_A=6n(2R+1)^4$ starting faces. The degree of the graph is at most 64, since a face has four edges each with at most five other faces, and at most four incident 3-cells each with five other faces. In one adjacency the minimum vertex radius changes by at most one, since the two faces share a vertex or belong to a single 3-cell. A path from one boundary to the other has at least $d$ faces. If there is a crossing, take the first $d$ faces of a simple path. It follows for each measure in (5) that
$$
 \mathcal M_D(\mathscr C)\le 2M_A (64\cdot 3\cdot 2^{-11})^d
 \le 2M_A\,2^{-3d}=:\varepsilon_A,\qquad D=L,G .                \tag{10}
$$
For the pure central-sign comparison take $V$ to be the exact projective field. Disintegrate signs over that field, omit all lift changes, large errors and noncompulsory active marks. The same proof with only the rough-face group applies. Equation (10) already includes the continuous errors with (1).

Consequently
$$
 |L-L_*|\le24\beta\varepsilon_A,\qquad
 |G-G_*|\le12\beta A_X\varepsilon_A,\qquad
 |C-C_*|\le12\beta(A_X+2)\varepsilon_A .                        \tag{11}
$$
These bounds are uniform in the trial, record and sign vector. No probability of a bad auxiliary path is charged as a history failure.

## 7. What is left in the rotations

Use $d\nu=(P+Q)dV/2$. In the exact probability inner product of $\nu$ define
$$
 Y_L=2(Q-P)/(P+Q),\qquad
 Y_G=2P(x_p-x/a)/(P+Q),\qquad Y_C=Y_G-Y_L .
$$
These are centered. The projection with the same exterior test gives
$$
 D^\circ=\int (f_*-E_\nu f_*)Y_D\,d\nu .
$$
Thus $L^\circ=L_*$, and
$$
 G_*-G^\circ=\int\frac{PQ}{P+Q}(x_p-x/a)(F_p-F_q)\,dV .
$$
The exchange in §5 applies with this additional scalar depending only on $V$. In particular $|G_*-G^\circ|\le12\beta A_X\varepsilon_A$. The use of the common exterior estimate in both columns has therefore been paid. The errors relative to the original vectors satisfy
$$
 |L-L^\circ|\le e_L=24\beta\varepsilon_A,\qquad
 |C-C^\circ|\le e_C=24\beta(A_X+1)\varepsilon_A .                \tag{12}
$$

This scalar is restricted in degree in a precise sense. The density numerator for each of $Y_D,f_*$ and their common denominator are polynomials of degree at most $4(m-1)$ **per observed link**, even under each central flip. Change variables by a gauge at any vertex in the annuli, transforming also the adjacent free links outside them. The score and sources are unchanged, and (1) is equivariant under simultaneous transformations of $U,V$. Thus these polynomials are gauge invariant. The normalized quotients need not be polynomials. Pulling any bounded observation test $g$ back by $\mathcal K g(U)=\int K(V,U)g(V)dV$ does give a polynomial of this per-link degree, and the pullback of an invariant test is invariant. The sector includes gauge invariant scalars such as traces in the adjoint representation on arbitrarily many loops. No zero Haar average in a selected subset has been inferred.

For the actual norm calculation set
$$
 J_F=\int |f_*-E_\nu f_*|^2d\nu,\qquad
 J_L=2\int\frac{(Q-P)^2}{P+Q}\,dV,\qquad
 J_C=2\int\frac{[P(x_p-x/a)-(Q-P)]^2}{P+Q}\,dV .
$$
With $M=A_X\epsilon_\beta$ from [Held exterior (4)](HeldExteriorAndTheSignedScalarOfThePinnedWilsonTrial4D.md), these obey
$$
 |D^\circ|^2\le J_F J_D,\qquad J_F\le(12\beta)^2,\qquad
 J_L\le4,\quad J_C\le(2+M/\sqrt2)^2 .                           \tag{13}
$$
Indeed under the ordinary child $x_p$ lies in the interval of length $M$ obtained by conditioning off the site patches first. All observed edges miss the patches. Hence $2\int P^2(x_p-x/a)^2/(P+Q)\le 2\operatorname{Var}_P x_p\le M^2/2$. This uses both heads and the ordinary divisor without a transfer of roughness to the tilted core. The cross term in $J_C$ has its signed value before applying Minkowski. In (13) constant density factors cannot be removed from just one column.

Take the two weighted prices for $D=L,C$,
$$
 j_{D,i}=\left(\sup_\phi\int |D_i^\circ|^2 d\rho_{i,\phi}^\sigma\right)^{1/2},
 \quad \mathcal J_\sigma^2=\sum_i(\omega_i j_{L,i}^2+\omega_i^2 j_{C,i}^2),
 \quad \omega_i=(r_i-R)/R=(R+1-j(i))/R .
$$
Here the two optimizers may differ. At each physical pivot use
$$
 Z_{i,\phi}=\int\phi^2\widetilde H_i^2 dz,\qquad
 d\rho_{i,\phi}^\sigma=\phi^2\widetilde H_i^2 dz/Z_{i,\phi},\qquad
 \widetilde H_i=\tilde a_i^2\tilde b_i ,
$$
using the degree, cavity convention and tolerance of CG418 (13)–(14). Nothing in (1) replaces this weight. With $v_D=D-D^\circ+\widetilde J_D/\widetilde H_i-D$, we have $v_C=v_G-v_L$. The exact two integrands after division by the localized denominator are integrated against this same measure:
$$
\begin{aligned}
 &|L^\circ|^2+2L^\circ\cdot v_L+|v_L|^2,\\
 &|G^\circ|^2+|L^\circ|^2-2G^\circ\cdot L^\circ
    +2(G^\circ-L^\circ)\cdot(v_G-v_L)
    +|v_G|^2+|v_L|^2-2v_G\cdot v_L .
\end{aligned}
$$
In particular the mixed product in the outer shells is a product of **vector means**, different from the cross term of $J_C$. Equations (12) and CG418 (13) give the two original matrix comparisons with respective squared prices $(j_{D,i}+e_D+R^{-16})^2$, multiplying $Z_{i,\phi}$. Null squares are automatic. Use the actual stopped list with $N_p\le2304nR^4$, without pooling its conditional laws. The total price satisfies
$$
 \mathcal T/\sqrt n\le \mathcal J_\sigma/\sqrt n+
      1152\beta R^2\sqrt{1+(A_X+1)^2}\,\varepsilon_A
       +48\sqrt2 R^{-14}.                                      \tag{14}
$$
The middle term is at most $R^{-16}$ eventually by (10), since $d\ge R/5$, $A_X=O_{n,h}(R^5)$ and $\beta=O_\delta(\log R)$. The corresponding bound on [Local angular loss](LocalAngularLossInTheInvariantWilsonTransfer4D.md) (20),(24)'s $\mathcal P/\sqrt n$ has the same first two terms and $576\beta R^2\sqrt{4+(2+A_X/\sqrt2)^2}\,b_{\rm err}$ in place of the last term, at most $R^{-14}$ eventually. In particular the auxiliary exchange price including its quadratic correction against the crude bound (13) is exponentially small. The empty list costs zero.

Quantitatively (13) only gives
$$
 \mathcal J_\sigma/\sqrt n\le
   576\beta R^2\sqrt{4+(2+M/\sqrt2)^2}.                         \tag{15}
$$
Even without the $M$ term this allowance grows. For a sufficient uniform price in (51) it remains to bound $\max_\sigma\mathcal J_\sigma/\sqrt n$ by $\sqrt{C_{\rm tar}}-(48\sqrt2+3)R^{-14}$ eventually outside one ordinary event per placement of probability at most $C_{n,h,\delta}e^{-\gamma R}$. All earlier errors here are deterministic uniformly over these signs and prefixes. Inequality (15) does not give that event or a lower bound on its failure.

At the moving cuts add $\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$ to the likelihood and use $(x-d_x)/(aR_0(h,z))-(X_0-d_{X_0})/(A_0R_0(h))$ minus the corrected likelihood for the site increment. The one ordinary lower failure $M_c e^{-4v_c}$ and motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$ use $v_c=6\lfloor R/8\rfloor^4$, $M_c\le n(4R+1)^4$, as in [Separate costs §5](SeparateOverlapCostsForTheTwoWilsonChildren4D.md#5-what-the-estimates-pay-unconditionally). Neither the retained signal nor an exceptional trial is charged to that failure.

The polynomial degree bound applies per observed link at a fixed physical endpoint. It shows that a central or unresolved fine rotation signal by itself cannot account for a large current after the displayed observation. It leaves the observation scalar in (3) and (12)–(15) open. No claim about persistence or a continuum mass gap follows.
