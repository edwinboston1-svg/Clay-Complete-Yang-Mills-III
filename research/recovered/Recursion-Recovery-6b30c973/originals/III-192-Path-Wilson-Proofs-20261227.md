# What the 192 Wilson paths transport through a long ladder

**III · 27 December 2026 · Mathematical proofs, finite certificate and handoff**

There are two separate conditional probabilities in this calculation. The reverse block step has a held field and an integrated input weight. The signed annulus experiment has one ordinary Wilson field and a noisy record. The first new result is a **depth-independent deterministic energy estimate for the actual eight transverse offsets and 24 orders**. The second is a **two-sided test of the proposed normalizer price**. The third bounds a part of the actual signed exponential cost at every layer, including a last link with six cancelling staples. The full positive-tail estimate remains open.

### Source and scope

The original declarations are pinned at [5a71b633](https://github.com/edwinboston1-svg/III/commit/5a71b6337304359cf8847c13491aab4b11eaa033). Root numbers refer to [Aperanton.lean](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton.lean) there. The later check reached [c46b3b85](https://github.com/edwinboston1-svg/III/commit/c46b3b85bd091c6070755359f3ba6c2245ba09e9) through import 2916. Section 6 also covers the subsequent isolated-repair declaration 2917.

* [469, stapledPathHolonomy and stapledLinkAct](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/CovariantStapledBlockGauge4D.lean) and [845, towerLevelWeight_step](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D.lean) specify the transition here.
* [2904, chain_energy_le](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/TheEnergyOfAChainOfBlockAveragesPaysForItsCoarsestFieldWithANumberFreeOfTheLevels4D.lean) has a framed average with total weight $1/16$ at **each** offset. In 469 the longitudinal bit is zero. A common random frame across all four sides of a square is unavailable from that prescription alone. Sections 1–3 give a separate proof. They also use the lift geometry of [2906](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/WeightOfTheFarConfigurationsOfARegionFromTheChanceOfARoughFinestField4D.lean).
* [2912, chanceOn_le_of_resampled and recursion_closes](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/AnEventWithRoughPlacesIsRareAsSoonAsTheSameEventWithoutOneIs4D.lean) needs a bound at **every** held fine assignment off the resampling set for the specified coarse field. With $m$ places its probability conclusion is $\phi+m q(\phi+m q)$, given the no-read cover and the clean parts bounded by $\phi$. The numerical closure uses $q\le2g$, $\nu+\phi\le g$, $10m^2g\le1$ and the stated sign and count conditions. This paper treats the single-place input. Neither the cover nor the clean parts follow from it.
* [2911, exists_filling_of_box](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean) and [2913, exists_cut_off_of_shell](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/AFieldOfSU2IsCutOffRoundABoxAtTheSizeOfItsPlaquettesThere4D.lean) move different links. Sections 7–8 use this distinction.
* The signed sources are WQ916 §§1–4, 7 and SKYDIVE 6C4C54 §§2, 6–7. Comparisons use PF417 §§6–8, JC862 §§7–8, LF274 §§9–10, and *III-WilsonProjectedHeads* §3. I use their definitions in §§7–10. The signed test is a sufficient route for the two named channels. It does not identify the separate all-channel joint-excess-variance declaration at root 2314 or all seven fields of LevelBounds at root 2727.

All norms on SU(2) below are unit-quaternion norms. $D(U)=|1-U|^2=2-\operatorname{ReTr} U=2d(U)$. The ordinary law is probability Haar per positive edge times $e^{-\beta\sum D}$ divided by its integral, with one face per increasing pair per base. This drops only $e^{12\beta N^4}$ from the unnormalized torus integral. All constants denoted by $C,c$ can change at successive uses and are independent of the torus and ladder length. Bounds on the dimensionless positive sharpnesses are fixed before taking limits.

## 1. Exact signed transfer on the 192 paths

Number the fields $U^0,\dots,U^J$ from retained to finest, with sides doubling and $L=2^J$. All assertions involving a target region can be used on an embedded patch with the finite dependencies specified below. For a link $e=(x,\mu)$ let $A_e$ be the **unprojected** mean of its 192 SU(2) words in $U^{j+1}$. Select a bit mask with bit $\mu=0$ and one of all 24 permutations. From $2x$ walk the selected transverse axes in order, then take two positive $\mu$ steps, then undo the transverse word at the new corner. Repeated words retain their multiplicities. Write $a_j=\beta b_j$ with $0<b_-\le b_j\le b_+$ and
$$
 h_{j,e}=2b_j(|A_e|-\langle U^j_e,A_e\rangle),\qquad
 k_j(U^{j+1},U^j_e)=\frac{e^{-\beta h_{j,e}}}{z(a_j|A_e|)},\qquad
 z(s)=\int e^{-sD(v)}dv .                                                   \tag{1}
$$
Indeed the original exponent is $2a_j\langle U^j_e,A_e\rangle$, and rotation of Haar gives its denominator $e^{2a_j|A_e|}z(a_j|A_e|)$. At $A_e=0$ the kernel is one. The dimensionless energy $\mathcal E$ is the sum of finest $D$ and all $h$. The remaining factor in the density is a product of $1/z$, retained throughout.

**Certificate for the linear part.** Write $d$ temporarily for the oriented lattice curl of a real link field, and $B$ for the arithmetic mean of signed path sums. There is a real finite mask $T$ with
$$
 d B=T d,\qquad (T F)_i(x)=\sum_{k,s} t_{ik}(s)F_k(2x+s),\qquad
 \sum_{s\equiv r\ (2)} t_{ik}(s)=\tfrac14\mathbf1_{i=k}.                  \tag{2}
$$
Here $i,k$ are increasing pairs, $s\in\{0,1,2\}^4$, and $r$ runs over all 16 parities. This last identity concerns the **face coefficients**, with signs. It does not replace the path law by another average. For the counting adjoint and the four forward differences on face components,
$$
 \|\nabla T^* f\|_2^2\le\tfrac{15}{16}\|\nabla f\|_2^2,\qquad
 \|T^*\|_{\infty\to\infty}\le19/12,\qquad
 \|(T^*)^2\|_{\infty\to\infty}\le19/48 .                                 \tag{3}
$$
The two adjoints in the last expression have successive sizes. The infinity norm is the maximum over sites and face labels, and the 2-norm sums over both. Each individual vector uses Euclidean norm. There is no factor of the number of sites.

Here is a finite proof with the two integer tables in the companion archive. Use coordinates in order $0,1,2,3$ and pairs in lexicographic order. CurlStencil.txt is $24t_{01,k}(s)$, one row per input pair, lexicographic $s\in\{0,1,2,3\}^4$ with zeros outside the stated support. Transport by every permutation, inserting a minus for each reversal of an oriented pair. The constructions of the same row agree. For each row, expand the boundary of these weighted faces, multiply the resulting integers by eight, and subtract the four signed sums of the 192 words. All coefficients are zero. Summing the integers by parity yields six on the matching orientation and zero otherwise. Folding the adjoint row by input pair and parent displacement gives maximum absolute row sum 38 in units of $1/24$. Compose by using displacement $2s+t$ and summing the middle pair **before** taking absolute values. The corresponding number is 228 in units of $1/576$. These are identities on the cover, so periodization is valid.

For the quadratic inequality put $v(x)=(f_i(x-r))_{r,i}$ in lexicographic bit order, then pair order. CurlGram.txt gives a denominator $115200000$ followed by a symmetric $96\times96$ integer array, defining a rational matrix $G$. The checked identity is
$$
 \tfrac{15}{16}\|\nabla f\|_2^2-\|\nabla T^* f\|_2^2
             =\sum_x v(x)^\top G v(x).                                    \tag{4}
$$
To verify it, for each fine edge direction join the even bit to both odd neighbours, once at the same parent, once at the preceding parent. In each squared difference group the products of coefficients by the two pair labels and the displacement of their parents. In units $1/576$ subtract this array from 540 times the coarse difference array. The result equals the corresponding grouped entries of $576G$. The six arrays constant in $r$ lie in the nullspace of $G$. Deleting the last six indices leaves a positive definite form by 90 positive leading principal minors. Subtracting the last face vector from all sixteen gives positivity on every array. CheckCurl.py performs the enumerations and fraction-free elimination with integers only. This supplies a reproducible finite certificate, including the signs. Floating-point optimization was used to find the tables and is unnecessary to verify them.

## 2. Transport in the nonlinear field

**Local energy theorem.** For any set $D_0$ of coarse sites let $D_{i+1}$ contain the fine sites within a fixed sufficiently large lattice distance of $2D_i$ and let $D_i^+$ enlarge $D_i$ by a fixed smaller distance. For example the constants 256 and 32 suffice below. Use the sums over all planes or directions based there. Then
$$
 \sum_{D_0,p}D(U^0_p)
 \le C\left(\sum_{D_J,p}D(U^J_p)+\sum_{i<J}\sum_{D_i^+,e}h_{i,e}\right).
                                                                            \tag{5}
$$
For a single cone take exactly the successive enlargements. To prove the theorem on a large set it suffices to prove it for one site. At depth $i$ a site lies in at most $C$ single-site cones, since the coarse origins are spaced $2^i$ apart and the radii are $O(2^i)$. This also works with periodic distances. Below the small-energy induction works directly for sets.

**Local frames and the expansion.** A link transports a vector at its far endpoint back by conjugation. Let $P_i(x)$ be the array of imaginary plaquette parts in the base frame. Write $p_i(D)^2=\sum_{D,p}D(U^i_p)$. Define $T_i$ by (2) with each fine vector transported to $2x$ along a fixed increasing coordinate path. Retained gauge frames are those of the doubled corners. The gradient $\nabla_i$ uses the same-plane forward difference with the other value transported back by $U^i$. Write $d_i$ for the linear covariant curl of a link array based at its starting sites, explicitly
$$
 (d_i w)_{\mu\nu}(x)=w_\mu(x)+\operatorname{Ad}_{U^i_\mu(x)} w_\nu(x+\hat\mu)
                 -w_\nu(x)-\operatorname{Ad}_{U^i_\nu(x)}w_\mu(x+\hat\nu).
$$
Thus $|\langle f,d_i w\rangle|\le C\|\nabla_i f\|_2\|w\|_2$ by index shifts and orthogonality. The two differences use backward edges after taking the adjoint.

On a fixed patch where all relevant fine plaquette chords and $\sqrt{h_{i,e}}$ are small, set $A^\circ=A/|A|$ and $w_{i,e}=\operatorname{Im}(U^i_e(A_e^\circ)^{-1})$. Then
$$
 P_i=T_i P_{i+1}+d_i w_i+R_i,\qquad
 |w_{i,e}|^2\le C h_{i,e},\qquad
 |R_i(x)|\le C\eta_i(x)^2.                                                  \tag{6}
$$
Here $\eta_i(x)^2$ is the sum of the fine $D$ and step $h_i$ needed in a fixed neighbourhood. For a one-step computation we may use fine radius 16 about $2x$ and coarse radius 8 about $x$. In particular on the needed sites
$\sum_x\eta_i(x)^2\le C(p_{i+1}(D_{i+1})^2+\sum_{D_i^+}h_i)$.

To prove (6), work on the lifted cube, fix a vertex frame and set coordinate-tree links to 1. Comparing two increasing paths by adjacent swaps shows each other link differs from 1 by at most $C\eta_i(x)$, since each swap introduces one face up to isometries. Choose a low corner as root for this assertion. Transform retained links by the induced gauge at doubled corners. All words are now $1+O(\eta_i)$, $|A|\ge1/2$, and $h_i=b_i |A|\,|U^i-A^\circ|^2$. Thus retained links are $1+O(\eta_i)$ too. The real part of a near-unit quaternion differs from 1 by half the squared chord. Expanding a bounded-length word, its imaginary part is the signed sum of the vector parts with error $O(\eta_i^2)$. Normalizing the mean does not change that linear term. The retained vector is the mean of signed sums plus $w_i$ up to this error. Apply (2). Replacing ordinary differences and translations by the stated covariant ones costs $O(\eta_i^2)$, since the vectors are $O(\eta_i)$ and transport differs from the identity by $O(\eta_i)$. Gauge covariance gives (6). The same proof bounds each retained chord by $C\eta_i(x)$. For any wrap use a local lift with repeated values, counting a bounded multiplicity. All comparisons are between paths with the same lifted endpoints.

**Stability of the adjoint.** For $f_{i+1}=T_i^*f_i$ set
$u_i=\|f_i\|_2$, $v_i=\|\nabla_i f_i\|_2$, $w_i^*=\|f_i\|_\infty$ and
$e_i=(p_{i+1}(D_{i+1})^2+\sum_{D_i^+} h_i)^{1/2}$.
Assume $f_0$ is supported on $D_0$ and the $e_i$ are sufficiently small. The following inequalities use the actual fields.
$$
 \begin{aligned}
 w_{i+1}^*&\le(19/12)w_i^*,\qquad
 w_{i+2}^*\le(19/48+C(e_i+e_{i+1}))w_i^*,\\
 u_{i+1}&\le u_i+C v_i+C e_i w_i^*,\\
 v_{i+1}^2&\le (15/16)v_i^2+C e_i w_i^*u_i .                              \tag{7}
 \end{aligned}
$$

For the first line use isometry for one step. For two steps fix the local tree frame first on the finest of the three patches, then use the induced frames on the middle and coarse layers. The same path comparison gives $O(e_i+e_{i+1})$ errors in the bounded products of transports, with the correct common frames at endpoints. The flat two-step coefficients can therefore be folded as in (3). For the second line at a child $2x+r$ compare to $f_i(x)/4$ in the corresponding fine frame. Its replicated norm is exactly $u_i$. By (2) the remaining differences use a bounded number of neighbouring parent differences and transport errors $O(\eta_i w_i^*)$. In the local tree gauge, ordinary parent differences equal covariant ones up to that error. Sum squares with bounded multiplicity and take the triangle inequality.

For clarity, (4) is an identity **after summing translations**. Here is the reason it still gives the last line of (7). Form the positive Gram sum by moving each $f_i(x-r)$ to $x$ by a fixed shortest parent path. Expand it, the exact coarse difference sum and the exact fine difference sum of $T_i^* f_i$. Every term pairs two parent vectors by an isometry along bounded paths between the associated doubled corners. The paths may include parent links. Group terms by the two parent planes and displacement as in (4), translating the summation to the first endpoint. Replace every path of a group by the same reference path between those endpoints. The resulting difference is exactly zero by (4). In the local frame all the path changes cost at most $C\eta_i$ in operator norm. Multiply by the two vector lengths, sum, use one supremum and Cauchy on the other factor and $\eta_i$. This costs $C e_i w_i^* u_i$. The Gram sum was nonnegative, proving (7). Only terms with a nonzero parent vector enter. The mask has coordinate range two, a fine difference adds one, and parent displacements are at most two. These one-step patches fit the radii above. Two steps only require a fixed further enlargement at the finer level, covered by the chosen margins.

For $e_i\le\epsilon$ sufficiently small the two-step factor is at most $1/2$. Take $u_0=1$, so $v_0\le4$. For any finite prefix let $M=\max_i u_i$. Then
$$
 \sum_i w_i^*\le 2(1+19/12),\qquad
 \sum_i v_i\le C(1+\sqrt{\epsilon M}),\qquad
 M\le C(1+\sqrt{\epsilon M}).
$$
The middle inequality follows by taking square roots in (7), summing the geometric series of ratio $\sqrt{15/16}$ and using $\sum\sqrt{w_i^*}\le(1+\sqrt{19/12})/(1-1/\sqrt2)$. The last follows from the second line of (7). The scalar quadratic bounds $M$ independently of the prefix. Thus all three left sides are bounded by a common constant.

**Closing the nonlinear estimate.** Write $E$ for the right-hand energy of (5) before the multiplier. On a cone with $E$ small, induct from the finest level that $p_i(D_i)\le K\sqrt E$. It holds at $J$. At an earlier level apply the adjoint argument from that level down to $J$, using the already bounded finer curvatures. All $e_s\le (K+1)\sqrt E$. Testing (6) against any unit array at the starting level and telescoping gives
$$
 |\langle f_i,P_i\rangle|
 \le C\sqrt E+C\sum_{s=i}^{J-1} v_s\sqrt{\textstyle\sum_{D_s^+}h_s}
           + C\sum_{s=i}^{J-1}w_s^* e_s^2
 \le C_1\sqrt E+C_2(K+1)^2 E.                                              \tag{8}
$$
These constants are fixed once the smallness threshold of (7) is fixed. The retained chord bound from the local gauge gives $p_i\le2\|P_i\|_2$ on this set because all individual chords are small. Choose $K>4C_1+2$ then $E_0>0$ small enough for the induction, including $2C_2(K+1)^2\sqrt{E_0}\le K/2$. This closes for $E\le E_0$. For a single-site cone with $E>E_0$ use $\sum_{p\text{ at site}}D_p\le24\le24 E/E_0$. Sum the cones as above. This proves (5) on arbitrary fields. The large-energy branch is only a deterministic bound. It yields no small probability by itself.

## 3. The suggested scalar recurrence and the physical scale

For a finite prefix with $x_{j+1}\le a_j x_j+b_j x_j^2+e_j$ and the stated signs, put $y_j=x_j/P_j$, $P_0=1$, $P_{j+1}=a_jP_j$. Here $a_j$ is a scalar propagation factor, unrelated to the sharpness in (1). Then $y_{j+1}\le y_j+c_j y_j^2+z_j$ for $c_j=b_jP_j/a_j$, $z_j=e_j/P_{j+1}$. If $H=x_0+\sum z_j$, $C_*=\sum c_j$, then $y_i\le2H$ at all earlier indices gives $y_n\le H+4H^2 C_*\le2H$ when $4HC_*\le1$. For zero forcing, $1/[y(1+cy)]\ge1/y-c$ for $y>0$. Sum and invert while the denominator is positive. A zero propagates forward, so the stated reciprocal bound holds also in that case.

For the Wilson calculation the estimate with gains is on a **backwards transported test**, not a scalar contraction of the full face norm at every forward step. Even in (2) a constant face array has the same counting norm after transfer between doubled tori. A scalar majorant with $a=1$ and fixed positive quadratic coefficient pays $C_*=O(J)$ with linear growth. Taking a single-face noise of size $\beta^{-1/2}$ at each step in such an absolute budget would give $H=O(J/\sqrt\beta)$ from the forcing alone, without providing the smallness test. This is a diagnostic of that majorant, not a lower bound on a signed response.

In (8) the actual weighted quadratic coefficients instead sum to at most $C\cdot31/6$ and the noise pairing costs $C\sqrt E$, since the covariant gradient norms have a bounded sum. This is a common-configuration estimate, with no independence of levels. It closes the small-energy induction with **fixed** $E_0$. The endpoint is an $O(\sqrt E)$ chord bound, with no power of $R^{-1}$. Forcing an $R^{-5}$ response by that chord bound alone would demand $E=O(R^{-10})$. A bilinear bound on two such factors would demand $E=O(R^{-5})$. Neither demand is the projected signed criterion.

There is a quantitative obstruction even to using the fixed small-energy branch as a typical event. In a finest cube of side comparable to $L$ inside a cone, choose $m\ge c L^4$ well separated plaquettes with one designated link each. A fixed sufficiently large spacing ensures no Wilson face or last-step kernel depends on two designated links. Conditional on everything else their Haar densities factor. Each log density is $C\beta$-Lipschitz, since six faces and boundedly many path averages meet a link and the log Haar normalizer of $2a\langle A,v\rangle$ is $2a$-Lipschitz in $A$. At the maximum integrate a cap of radius $(1+C\beta)^{-1}$ to obtain an upper density $C(1+\beta)^3$. If $E\le u$ at least half the selected faces have chord $\le\sqrt{2u/m}$. Given the other links the required set of each pivot has Haar mass at most $C(u/m)^{3/2}$. Therefore
$$
 \Pr(E\le u)\le 2^m\left[C(1+\beta)^3(u/m)^{3/2}\right]^{m/2}              \tag{9}
$$
whenever the bracket is below one. One may integrate all higher levels or impose the held retained field and patch exterior. The selected finest links must be free. For the single-field WQ916 law take a cube in the unobserved collar missing all sources and cuts, at distance of order $R$ from the centre, with side comparable to $R$. The same argument with $m\asymp R^4$ holds at **every** incoming prefix and every $t$, since all data miss those links. At $L\asymp R=\exp(\Theta_\delta(\beta))$ the upper bound for fixed $u$ is $\exp[-\Omega(L^4\log(L^2/\beta))]$. This rules out the proposed use of a small *total* energy event. It says nothing adverse about a signed projection after averaging.

## 4. A positive bound for the true integrated reverse transition

The following uses all hidden levels, including every radial denominator. Denote the tested step by $j$ in the original tower with finest index $r$. Relabel it as 0 in (1)–(8), so $J=r-j$, $L=2^J$, and $U^0=V$. Fix $V$ and the exterior of a free patch $I$ of level-1 links. Integrate levels 2 through $J$ with their true weights. Test a specified level-1 face for the event $F=\{|1-U^1_p|\ge\delta_0\}$, $0<\delta_0\le1$. This chord threshold is distinct from physical separation $\delta$. Put
$$
 l=1+\log(L/\delta_0),\qquad D_0=\lceil C_0 L^3 l\rceil.
$$
Use coarse cells, with each site at depth $i$ assigned to the integer part after division by $2^i$. The patch must include the level-1 links based in the cells up to radius $D_0$ about the test. Require the neighbourhood plus a fixed margin to embed. If
$$
 \max_{P\ \mathrm{in\ that\ neighbourhood}}|1-V_P|
       \le c_0\delta_0 L^{-7}l^{-2},                                        \tag{10}
$$
then for every held exterior the **true** reverse probability satisfies, for any fixed $0<\eta<1$,
$$
 Q(F)\le \exp\{- (1-\eta)c_*\beta\delta_0^2+
                        C_\eta L^{16}l^4\log(2+\beta)\}.                      \tag{11}
$$
Here $c_*>0$ is independent of depth and can be taken as 1 when $J=1$. Choose $C_0$ large and $c_0$ small depending on $\eta$. A fixed finite list of tested faces costs the union factor if the patches fit. This is a single-place estimate. Its threshold, patch size, and required retained curvature are part of the assertion.

**Proof.** Assign each $h$ or finest $D$ to the cell of its base. Each term has bounded interaction radius in coarse cells and every input link has bounded multiplicity at its own or the neighbouring level. One coarse cell has $O(L^4)$ terms and links. By (5), failure costs energy at least $c_*\delta_0^2$ within a fixed number of cells, since the union of the cones of the tested face projects to a bounded coarse radius. When $J=1$ the tested face itself is counted.

Lift $V$ successively by setting internal edges to 1 and odd crossings to the parent link. In this field $U^{i,0}$ every word is exactly its parent and every $h$ is zero. At a lift each face is 1 except where both face directions cross, when it is the parent face. There are four copies per parent face, since the other two coordinates are free bits. Thus the finest energy of the lift in a ball is at most $CL^2$ times the retained energy in a fixed enlargement.

Use vertex frames from coarse to fine, with identity at level zero. At doubled corners use the parent rotations already chosen, and choose the remaining rotations to make an increasing tree in each block the identity. The old action in these frames is unchanged. For a parent link, its lifted crossing value differs from each of the eight child crossings by at most a constant times the sum of nearby child face chords and $\sqrt h$. Indeed compare the child edge with the straight wire closed by the trees, by interchanging adjacent increases. Every offset path is within the sum of six nearby face chords of the wire. When $|A|\ge1/2$ use (1) for the last distance to the normalized mean. When $|A|<1/2$ some face already has chord bounded away from zero. The internal-edge estimate uses just the tree comparison. On any band $D$ of coarse cells, square and sum these one-step discrepancies. Equation (5) and overlap of cones at each fixed starting level bound that sum by $C\mathcal E(D^+)$, uniformly in the level. Each ancestor dependency enlarges the coarse radius by at most a constant times $2^{-i}$ at level $i$, so a fixed enlargement suffices across all levels.

For clarity, let $z_i$ denote the counting norm of deviations of the gauged field from $U^{i,0}$ in the band, summed over links at level $i$. Each lift repeats a link eight times. Hence $z_i\le\sqrt8\,z_{i-1}+C\sqrt{\mathcal E(D^+)}$, $z_0=0$, with the same band because each child belongs to its parent's cell. Summing the resulting squares gives
$$
             \sum_{i=1}^J z_i^2\le C L^3\mathcal E(D^+).                     \tag{12}
$$
The proof compares field values in chosen frames. No data-dependent change of integration variables is made.

Take concentric balls with fixed separation wider than four times the ranges and enlargements just used. Write $E_k$ for the energies there. They start at least at $u=c_*\delta_0^2$ and are at most $CL^4(1+D_0)^4$. Some consecutive pair obeys $E_{k+1}-E_k\le c_1 L^{-3} E_k$. Otherwise multiplication by $1+c_1 L^{-3}$ at every radius exceeds that upper bound. Indeed $\log(1+c_1 L^{-3})\ge c_1 L^{-3}/2$ for $c_1\le1$, while the log of the upper-to-lower ratio is at most $C+4\log(1+C_0)+C l$. Take $C_0$ large enough after choosing $c_1$.

Cut midway. In the chosen frames replace all layers $1,\ldots,J$ on links based inside the cut by the repeated lift. Return to the original frames. Count all affected terms, including all anchors in the inner ball. An unchanged input to a changed factor is in a band whose fixed enlargement fits in the shell. For the $h$ terms use
$$
  h_{i,e}\le b_i\,192^{-1}\sum_\gamma |U^i_e-U^{i+1}_\gamma|^2 .
$$
The corresponding term at the lift is zero. Telescoping, the bounded word lengths and (12) therefore bound the replacement energy over the counted terms by
$$
 C L^3(E_{k+1}-E_k)+C L^2(1+D_0)^4\max_P|1-V_P|^2 .
$$
For all link values in caps of radius $(1+\beta)^{-1/2}$ about the competitor add $C L^4(1+D_0)^4/(1+\beta)$, with absolute constants enlarged. First choose $c_1$, then $C_0$, then $c_0$ in (10), so the first two terms together are at most $\eta E_k$. The exponent seven in (10) comes from $2+4\cdot3=14$ in the squared estimate.

At a fixed cut condition on **all** its outsides in the joint law, retaining any extra level-1 pins outside $I$. Counted terms may include constants and uncounted ones cancel. Let $I_*$ be the infimum of counted energy on failing configurations meeting this shell test. If nonempty, each such configuration has counted energy $E'\ge E_k\ge u$ and a competitor of counted energy at most $E'-(1-\eta)u$ before the cap error. Take a sequence approaching the infimum. The denominator is bounded below by $\exp[-\beta(I_*-(1-\eta)u)-C L^4(1+D_0)^4\log(2+\beta)]$ by the cap volumes and $1/z\ge1$. For the numerator use $1/z(a_i|A|)\le C(1+\beta)^{3/2}$ from the same cap at the identity. It is at most $\exp[-\beta I_*+C L^4(1+D_0)^4\log(2+\beta)]$. No choice of a measurable map of minimizers is needed. Average the bound and sum over the possible cuts. This proves (11) by the exact repeated integral of root 845. The proof allows arbitrary outside values for terms meeting the cut. It needs no postulated smoothness of an integrated weight.

At fixed $\delta_0$ this proves exponential decay through $L\le\beta^{1/17}$, more generally when $L^{16}l^4\log(2+\beta)=o(\beta\delta_0^2)$. The claim is only about the indicated rough place under (10), without any derivative or constant-mode conclusion. At $L\asymp R$ the positive cost bound grows as $R^{16}(1+\log R)^4\log(2+\beta)$ for fixed threshold. The retained condition also shrinks to order $R^{-7}(1+\log R)^{-2}$ times the threshold. These sufficient conditions fail to cover the actual depth. The obstruction (9) explains why summing small-field energies alone cannot repair the argument.

## 5. The normalizer price can be at least a positive multiple of $\beta$

In the original indices let $W_{j+1}$ be the input weight from 845. Write $Q^0$ for (1) on the patch at this step with bare Wilson input $e^{-\beta\sum D(U)}$ on $U=U^{j+1}$, holding the same complement and $V$. Then
$$
 H(U)=W_{j+1}(U)e^{\beta\sum D(U)},\quad
 Q_\xi=H^\xi Q^0/Q^0 H^\xi,\quad
 \Pi_{j,\xi}(F)=\log\frac{Q^0(H^\xi\mid F)}{Q^0 H^\xi}
       =\int_0^\xi [Q_s(\log H\mid F)-Q_s\log H]ds.                         \tag{13}
$$
Take $Q^0(F)>0$. Differentiation is legitimate by compactness and positivity. In particular $Q=Q_1$ and $Q(F)=Q^0(F)e^{\Pi_{j,1}(F)}$. The parameter here interpolates block inputs. The head parameter $t$ in §7 interpolates a source. They must not be identified. The actual upper bound on the price from (11) is its exponent **minus** $\log Q^0(F)$. The necessary and sufficient single-event budget for $q\le2g$ is $\Pi_{j,1}(F)\le\log(2g/Q^0(F))$.

Here is a lower bound showing that a proposed smaller price in my earlier handoff cannot hold in general. Use $1/2\le b_j,b_{j+1}\le2$, at least two steps to the finest and $0<\delta_0\le1/256$. Choose a plaquette of $U$ with its two active base coordinates odd, the others even. Its four links are odd crossings of four **distinct** retained links. Each occurs in exactly 24 of the 192 terms of just one kernel, nowhere transversally. This follows because a positive transverse edge lies at even coordinate along its own direction, and the unique odd longitudinal step has offset and parent determined by its base. The two transverse odd-bit counts on each such wire are zero or one, though only the $1/8$ weight is used. Require these four links free. Let $F_0$ be the event the selected face has chord at least $\delta_0$, $F$ its union with the analogous tests on all strip faces used to compare the four means to straight paths. A fixed number of faces suffices. Then, with no restriction on $V$ or the other held values,
$$
                     Q(F)\ge \tfrac1{17}e^{-2\beta\delta_0^2/3}.            \tag{14}
$$

**Proof.** On $F^c$ all four $|A|\ge1-6\delta_0\ge1/2$. List the oriented edge factors $g_1,\ldots,g_4$ and their old partial products $G_i$, $G_0=1$. For fixed pure unit $v$ and $s=1.02\delta_0/4$, send
$$
       g_i\longmapsto G_{i-1}^{-1}\exp(\pm sv)G_{i-1}g_i.
$$
Each of these two maps is triangular and Haar preserving including inverse occurrences. New partial products are $\exp(\pm i s v)G_i$, where $i$ is the integer index. Use 16 unoriented axes equally spaced over a half-circle in a fixed two-plane in imaginary space. One satisfies $|v\cdot\operatorname{Im}G_4|\le0.1|\operatorname{Im}G_4|$ since $\sin(\pi/32)<0.1$. For both choices of sign the new real part is at most $\sqrt{1-0.99\sin^2(4s)}$. The chord squared is at least $0.99\sin^2(4s)>\delta_0^2$, by $\sin x\ge x-x^3/6$. Both images belong to $F_0$.

For the integrated input, fix the next finer field in its defining integral. Its dependence on the four links is linear in the log with coefficients of norm at most $2a_{j+1}$ each. Averaging the two log changes costs at most $a_{j+1}s^2$ per link by $2(1-\cos s)\le s^2$. The same lower bound on the average log change survives integration by Cauchy–Schwarz applied to the geometric mean. This uses the same finer field for both changes. All its input-dependent radial denominators remain in the reference measure.

For the current kernel $A^\pm=A+\Delta^\pm$, $|\Delta^\pm|\le s/8$ and $|(\Delta^++\Delta^-)/2|\le s^2/16$. Its log numerator loses at most $a_j s^2/8$ in the pair average. For its log denominator define
$$
 J(x)=\log\int e^{2a_j\sqrt x\,\operatorname{Re}q}dq
     =\log\sum_{k\ge0}\frac{(a_j^2 x)^k}{k!(k+1)!}.
$$
The equality follows by expanding and integrating the even moments under the semicircle density $2\sqrt{1-u^2}/\pi$; the beta integral gives $(2k)!/(4^k k!(k+1)!)$. The derivative is $a_j^2$ times the mean of $1/(k+2)$ under the normalized series weights. It decreases by the covariance with $k$ divided by $x$, so $J$ is concave. Also $0\le J'(x)\le a_j/\sqrt x$ by direct differentiation. At $r=|A|\ge1/2$ the mean increase is at most $(a_j/r)(r s^2/8+s^2/64)\le a_j(1/8+1/32)s^2$. The total mean loss per edge is at most $(a_{j+1}+9a_j/32)s^2$. Four times this is $\le(41/16)(51/50)^2\beta\delta_0^2/4<2\beta\delta_0^2/3$.

Partition $F^c$ measurably by the first successful axis. For each part integrate the arithmetic mean of the two image densities, bounded below by the geometric mean. Each image integral is at most $Q(F_0)$. Hence $Q(F^c)\le16e^{2\beta\delta_0^2/3}Q(F_0)$, proving (14). A direction depending on the original field has not been treated as a single Haar map.

For **flat retained data**, choose a patch covering fixed-radius neighbourhoods of all these places. By (11) at bare depth one and $\eta=1/16$,
$$
 \Pi_{j,1}(F)\ge (15/16-2/3)\beta\delta_0^2-O_{\delta_0}(\log(2+\beta))
               =\tfrac{13}{48}\beta\delta_0^2-O_{\delta_0}(\log(2+\beta)).   \tag{15}
$$
This finite-place conclusion works at arbitrary remaining depth. For the **single specified face** $F_0$ take $J=2$ and a sufficiently large fixed patch at flat $V$. Equation (11) at depth two gives $Q(F^c)\ge1/2$ eventually. The inequality just before (15) gives $Q(F_0)\ge e^{-2\beta\delta_0^2/3}/32$. Apply the same bare bound to $F_0$. Thus even on this single face the proposed $\beta\delta_0^2/8$ upper price fails for all sufficiently large $\beta$. These assertions concern a density comparison. The actual probability can still be exponentially small, as (11) proves at depth two. They do not disprove the exact 2912 budget.

## 6. A projected replacement for a small absolute normalizer price

For any later ordinary step choose **one** free positive edge of the tested level-1 face. Fix all other level-1 links $z$ and write $x$ for this edge and $T(z)$ for its unique value closing the face. Then $F=\{|x-T|\ge\delta_0\}$. Write each reading current average as $A_\ell(x)=C_\ell+D_\ell x$ in real quaternion coordinates. Each actual path uses the link at most once on the indicated embedded patch, possibly inversely. Conjugation, inversion and multiplication by unit factors are real orthogonal maps, so $\|D_\ell\|\le1$ and only a bounded number are nonzero.

Let $B_e$ be the next finer mean producing $x$. Its conditional distribution at $(z,x)$ is obtained from the true $W_{j+2}$ times **all** producing kernels, including the one for $x$, divided by their common integral. Let $\bar v_\ell(A)$ denote the mean under the normalized forward Haar row $e^{2a_j\langle A,v\rangle}$. The following is the ambient score, to be paired with tangent velocities:
$$
 J_z(x)=2a_{j+1}\,\mathbb E[B_e\mid z,x]
    +2a_j\sum_\ell D_\ell^*\big(V_\ell-\bar v_\ell(A_\ell(x))\big).          \tag{16}
$$
It follows by differentiating the defining integrals. At $Q_\xi$ multiply the first term by $\xi$ and add $(1-\xi)2\beta$ times the six ordinary staples with the orientation of $x$. No finer posterior is needed at $\xi=0$. The two terms of (16) are combined before integration. Using $V$ in place of the centered normalizer derivative would change the result.

Define $l_z(x)=\int_{T}^{x}\langle J_z,dx\rangle$ along any piecewise smooth spherical path. The integrand is the exact conditional log derivative, so this is path independent. Set
$$
 \Delta_z=\max_x l_z(x)-\max_{|x-T|\ge\delta_0}l_z(x),\qquad
 \mathcal A=\mathbb E_{z\sim Q_{-e}} e^{-\Delta_z}.
$$
The outer law is the marginal including the integrated row. In particular it is not the law obtained by deleting that edge's likelihood. Uniformly in the remaining depth,
$$
       c(1+\beta)^{-3}\mathcal A\le Q(F)\le C(1+\beta)^3\mathcal A.          \tag{17}
$$
Indeed the score has norm $\le C\beta$. Integrate on a cap of angular radius $c/(1+\beta)$ at a maximizer for the denominator. For the numerator move a maximizing point into the adverse cap by at most twice that radius if necessary, along a meridian away from $T$. Its boundary polar angle is at most $\pi/3$ for $\delta_0\le1$, so the smaller cap fits, including when the original maximum was near the antipode. The Lipschitz loss is bounded and both volumes are bounded below by $c(1+\beta)^{-3}$. The opposite bounds use total Haar mass one. Average the two inequalities over $z$.

For example it suffices in (16) to prove $l_z(x)\le-c\beta |x-T|^2$ on the adverse cap except on $Q_{-e}$-mass $p$. Then $\mathcal A\le p+e^{-c\beta\delta_0^2}$. More generally one needs only the **weighted** price (17) and there is no demand on the individual maxima. The equivalent test with no polynomial slack integrates
$\int_F e^{l_z}dx/\int e^{l_z}dx$ over $Q_{-e}$. In particular a missing all-depth lemma is
$\mathcal A\le 2g/[C(1+\beta)^3]$ for the desired cutoffs and every allowed exterior, or the exact ratio version with right side $2g$. This is a signed prediction of a finer wire under a full product of retained evidence. The deterministic estimate (5) does not bound that conditional mean. If adding a new likelihood, include it in the conditional law upstairs and its direct log derivative at $x$ where applicable. Formula (16) by itself applies to the ordinary unmodified transition.

### Update at root 2914

[KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D](https://github.com/edwinboston1-svg/III/blob/c46b3b85bd091c6070755359f3ba6c2245ba09e9/LEAN/aperanton/Aperanton/KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D.lean) proves the mass, continuity and gauge laws for a more general kernel. In particular $K'(U,V)=\sum_i w_i(U) K(R_i U,V)$. The equality to the old kernel in repairedKernel_of_clean requires zero mark probabilities on every tested face and the empty-list rule. The conditional probability of repair $i$ **given both fields** is
$$
              w_i(U)K(R_iU,V)\,/\,K'(U,V).
$$
Thus the original mark probabilities alone do not price a repair under retained evidence. With the same input and fixed $V$, let $Q$ be the old reverse law, $D_i=K(R_iU,V)/K(U,V)$ and $D=\sum_i w_i D_i$. Then $Q'(F)-Q(F)=\operatorname{Cov}_Q(1_F,D)/QD$. For a changed input multiply $D$ by its full weight ratio. A subsequent cost $c(V)$ also contributes the reciprocal of the integral of $c$ under the forward row, even though the factor $c(V)$ cancels at fixed output. These formulas follow directly by dividing the two integrals.

A useful deterministic extension of (5) is valid for each realized list of repairs before a 192-path step. Replace $h$ on its right by the cost formed from the repaired mean $A'$ and add $\sum_e |A'_e-A_e|^2$ at each step, on the same enlarged sets. To see this, on a small cone $|A|\ge1/2$ by the unrepaired path comparison, and $|A'|\ge1/4$ by smallness of the added term. The distance of the old normalized mean to the retained link is at most $C(|A'-A|+\sqrt{h'})$ by the Lipschitz inequality for radial projection there. Therefore the original $h$ is bounded by $C(h'+|A'-A|^2)$. In the descending induction use exactly this replacement at a step once the finer curvatures have been bounded. All local-frame estimates and (8) apply with these larger constants. The large-energy case again uses the chord ceiling. No locality of the rule selecting a repair is required for this **deterministic** bound. It does not prove locality of its posterior, nor justify (11) for a nonlocal choice of repairs.

### Consequence for the actual isolated-repair rule added at root 2917

I also checked [drawn_eq_of_far and drawn_clean_or_untouched at f527b2be](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D.lean). There is a stronger conclusion for this rule in the deterministic argument. Suppose each step uses the stated Thresholds, a draw of nonzero mark weight, the chord conjugation length, $2(s_i+1)<N_{i+1,\mu}$ for each direction, $s_i\le s_*$ and ask thresholds $r_i\ge r_{\min}>0$. For any such sequence of draws, (5) holds with the **repaired** $h_i'$ alone on its right, a fixed enlargement depending on $s_*$, and a constant at most $C(s_*)\max(1,r_{\min}^{-2})$.

Indeed use a single cone, enlarging its recursion by at least $s_*+1$ beyond every required fine path neighbourhood. In the descending small-energy induction take the threshold to be the smaller of $E_0$ from (8) and $r_{\min}^2/(4K^2)$. At the first step up from the finest field every needed fine chord is at most $K\sqrt E\le r_i/2$. Therefore drawn_eq_of_far leaves every link of the required words unchanged. At each subsequent induction step the previous finer bound gives the same conclusion, for that entire enlarged set of words. Thus all local discrepancies used in (6)–(8) are the original discrepancies, with $h_i=h_i'$ there. One can equivalently restrict the induction conclusion at each level to the set $D_i$, while certifying equality of the kernels' individual word inputs for anchors in $D_i^+$; the needed neighbourhood lies in $D_{i+1}$. Above the smaller threshold use the single-site ceiling 24. Overlap after summing cones costs a constant depending only on $s_*$. This proves the assertion. Shrinking thresholds or growing repair radii must be priced. The result concerns each supported draw and the energies of its kernels. It does not replace the mark posterior by its forward law. In particular the earlier pin example, conditioned on the original noisy law, is unaffected by a new rule that can change links inside an isolated marked cluster.

## 7. The signed law and a uniform central input

Use [root 471](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean), $a_m=\ell/(2^m M_1)$, $N=2^{1+K(m)+m}M_1$, $K(m)\ge m$, $R=\lfloor\delta/(16a_m)\rfloor$. At fixed separation $\beta=c_1\log R+O_\delta(1+\log\log R)$, $c_1>0$. Use the eventual side and separation hypotheses of WQ916, including $a_m d_\infty(z_i,z_j)\ge\delta/3$, so the boxes with padding are separated eventually. The constants $c_h,\lambda,\gamma,r_*$ and a common exponential base are fixed before the tuple, placement and $0<\delta\le r_*$. Onsets and exception prefactors can depend on the fixed tuple and separation.

For $(1,k,l)=112,123$ use only
$$
 E_h(x)=8\operatorname{Im}U_{01}(x)\cdot
  \operatorname{Im}\big(U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)\big).
$$
Set $\psi_h=E_h-P E_h(0)$, $Y_i=z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4$, $d=|Y_i|$, $u_i=\pm32R/c_{h_i}$,
$H_i=\sum_{Y_i}\psi_{h_i}$, $S=\sum_i u_i H_i$, $X=d\sum_i u_i\psi_{h_i}(z_i)$.
Take $P_t=e^{tS}P/P e^{tS}$. Observe layers of base radii $b=2R+1-j$ for $j=1,\ldots,R$ in that order in every box. Each positive link gets $s_f=\lceil\beta^2 R^{12}\rceil$ signs per quaternion coordinate. At a realized history $h$ use
$$
 L_h=\prod_{(e,a,y)\in h}\frac{1+y U_{e,a}/2}{2},\quad
 P_{t,h}f=\frac{P[f e^{tS}L_h]}{P[e^{tS}L_h]},\quad
 Z_t(h)=\frac{P[e^{tS}L_h]}{P L_h},\quad
 \rho_t(h)=\frac{Z_t(h)}{P e^{tS}}.                                         \tag{18}
$$
Here $y=\pm1$. Predictable selection probabilities that are fixed by the realized past cancel. Fresh ordering coins are included. Exact pins instead use the actual conditional integral. With extra evidence $J$ in the starting law replace $P$ by $P[J\,\cdot]/P J$ in **all three** ratios, keeping the original $\psi$. No transition in (1) belongs in (18). A continuation after $h$ uses $Z_t(h')/Z_t(h)$, never $Z_t(h')/Z_t(\varnothing)$ for its local likelihood.

At each completed noisy prefix $h_j$, the quantity in WQ916 (4) averages $P_{0,h_j}X-\log\rho_1(h_j)$ with weights $1/R$. Its exact-field version uses the ordinary interior conditional $Q_{ir,W}$ at radius $R+r=b-1$, $r=R-j$. The logarithmic part is $\sum_i\log Q_{ir,W}e^{u_iH_i}-\log P e^S$. For the one-origin 6C4C54 (18)–(19), start from $Q_{*,W}$ with radius $2R+1$, use the same ordinary centering, and add
$$
 b_u-\log Q_{*,W}e^{uH},\qquad b_u=\log\sup_{W'}Q_{*,W'}e^{uH}               \tag{19}
$$
to the normalized signed score. Include the starting mean $Q_{*,W}X$ in any increment representation. The maximizing exterior need not be the exterior of the ordinary prediction. Nothing below factors noisy boxes or chooses separate incoming histories for the signs.

**Central bound used below.** At $t=0$, after arbitrary exterior observations or fixing all links outside the inner balls, every ordinary site projection satisfies
$$
            |Q_{ir,W}\psi_{h_i}(z_i)|\le C\beta^{-\alpha}                    \tag{20}
$$
for an absolute $0<\alpha<1/2$. The same local energy estimate applies at a site separated by a suitable box from the observations and the source, under *all* $t$. Here is a proof to specify what enters.

Write $S_L$ for the sum of $D$ in a lattice box of half side $L$ around the site, $m_L$ its minimum with the non-inner links of 2911 held. The letter $L$ in this paragraph denotes a local radius. For $l=2L$ the conditional pressure on the inner links obeys
$$
 e^{-b m_L}z(6b)^{r_l}\le Z_L(b)\le z(b)^{r_l},\qquad r_l=(3l+1)(l-1)^3 .
$$
Use gauge 1 on the boundary and fix the incoming direction-0 link at every interior vertex. This eliminates $(l-1)^4$ links from $4l(l-1)^3$. Solve the transverse links by the $0\mu$ face one step back along 0, low slices first, then the last 0-links to the high wall by the 01 face one step back along 1, low coordinates first. These faces have disjoint pivot labels. The other three sides are known at each pivot. Haar translations and inversions give the upper estimate by dropping other charges. For the lower estimate perturb the remaining links of a minimizer by independent noises of density $e^{-6bD}/z(6b)$. Each noise or inverse has real mean $s\in[0,1]$ by conjugation and antipodal pairing. The expected charge increase at a face with $k$ free links is at most $2k(1-s)$ by independence and $1-s^k\le k(1-s)$. Each free link has six incidences. Jensen after changing measure cancels this cost against the trial log density. Substitution in the Haar semicircle integral gives $b^{3/2}z(b)$ increasing, hence $z(b')/z(b)\le(b/b')^{3/2}$ for $b'\le b$.

For any fixed $0<\epsilon\le2^{-36}$ let $T_L=(1-\epsilon) S_L-m_L$. The normalized conditional log moment $\log E e^{\beta T_L}$ is at most $C_\epsilon L^4$ by this pressure comparison at $\epsilon\beta,\beta$. Write $X'=S_{L/8}$, $Y=S_L-X'$. For dyadic $L\ge8$, 2911 gives $m_L\le Y+C\min(Y,Y^{4/5})$. Thus
$$
 (1-\epsilon)X'\le u(1-\epsilon)S_{2L}+(1-u)(T_L+B)
$$
for either $u=q=(C+\epsilon)/(1+C), B=0$ or $u=f=2\epsilon/(1+\epsilon), B=C^5\epsilon^{-4}$. Indeed bound the extra term by $CY$ or by $\epsilon Y+C^5\epsilon^{-4}$ and rearrange. Enlarge $C$ to at least one. For starting radius 4 take successive outer radii $4\cdot16^i$, using $L$ half that outer radius. Take $J_0=\lfloor\log_{16^4}\beta\rfloor$ steps of $q$ starting at the centre, then $J_0$ of $f$. Put $H_0=16^4$. The weights $(1-u_i)\prod_{k<i}u_k$ sum to at most one and those paying $B$ sum to at most $q^{J_0}$. The endpoint is $O(H_0^{2J_0})$, with $fH_0^2<1/2$. The volume cost is $O_\epsilon(q^{J_0}H_0^{J_0})$ by the two geometric series with ratios $qH_0>1$ and $fH_0<1$. Hölder on these weights and the tower property at each scale therefore give
$$
      \log E e^{(1-\epsilon)\beta S_4}\le C_\epsilon\beta^{1-\alpha},
                 \qquad \alpha=-\log q/\log H_0.                             \tag{21}
$$
Any fixed dyadic starting radius works with its own constants and the same power. The largest required radius is at most that starting radius times $\sqrt\beta$. This fits before any observed layer. Jensen and $|E_h|\le8D_{01}+4D_{kl}+4D_{kl}^{\rm shifted}$ give (20), including the centering. Use $\epsilon=2^{-36}$ to fix $\alpha$ below. No bound of this kind is used at a central site under the full tilt. The tilt is absent from the small box only in the stated source-free applications.

## 8. What the noisy pin event actually costs

Take $b=\lfloor3R/2\rfloor$, $x=z+b\hat0$ and $e=(x,0)$. Relative to $x$ the six opposite parallel links have bases $\pm\hat1,\pm\hat2,\pm\hat3$. The twelve transverse edges complete six three-edge paths. All lie on layers $b,b+1$. Prescribe transverse targets 1. For specificity give $\pm\hat1$ and $+\hat3$ parallel targets $+1$, and $\pm\hat2$ and $-\hat3$ targets $-1$. The six words $s_i$ closing the face with $e$ then sum to zero. The conditional law of the free edge is $e^{2\beta\langle q,\sum s_i\rangle}$ relative to Haar with its own normalization. Every incident mean $d_p$ equals one. Only 18 edges were pinned, and their graph has no cycle shorter than six. On side two opposite edges collide. The eventual sides here are much larger.

WQ916 line 75 permits a fixed order within a layer, or predictable completion of exactly the same queries with common ordering coins. In §9 read the separating links first, then all remaining blocks except $e$, then $e$. This realizes the proposed parent. It is not a parent in every round-robin order. Let $r_0=1/(4096\beta)$ and $A$ be the event that the twice-empirical-mean vectors of all 18 completed links are within $r_0$ of their respective targets. It is a set of records, independent of the values of the unread bits at $e$.

There is a stronger probability audit than the original $e^{-432\beta-O(\log\beta)}$ lower bound. With $c_\star=12+8(8-4\sqrt2)$,
$$
 e^{-72\beta-O(\log\beta)}\le \mathbb P_0(A)
 \le e^{-(c_\star-o(1))\beta}.                                               \tag{22}
$$
The lower bound $e^{-(72+o(1))\beta}$ and the same upper rate hold under the simultaneous tilted laws and fixed outer exteriors when the local box about the star is free before observations. This is a statement about the **marginal** event, not its conditional probability given the other completed blocks.

For the lower bound, take a fixed box about the star containing all faces incident to the 19 links, including $e$. Under the ordinary torus law, [root 1690, joint_moment](https://github.com/edwinboston1-svg/III/blob/5a71b6337304359cf8847c13491aab4b11eaa033/LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean) at coefficient $\beta/48$ on the unhalved charges gives $E S_{\rm box}\le C/\beta$ by Jensen. Thus with probability at least half these face chords are $O(\beta^{-1/2})$. In the other stated laws (21) gives $O(\beta^{-\alpha/2})$ chords on a set of probability at least half. The source and any exact exterior miss the box. A coordinate tree gauge makes all its links $O(\beta^{-a/2})$ from 1, with $a=1$ or $\alpha$ respectively. Average independent Haar vertex gauges on this fixed box. The chance of landing within that accuracy of the chosen gauges is at least $\beta^{-C}$ by Haar caps, and gauge invariance preserves the law. Hence the outside of the 19 links admits the resulting near-unit adjacent values with probability at least $\beta^{-C}$. With these outside values, integrate the 19 links in caps of radius $r_0/2$ around the targets with $e$ at 1. In the identity background only the three negative parallel links change faces. They account for at most 18 charges of size four. All other affected charges are $O(\beta^{-a})$. The affected conditional denominator in deficit units is at most one. This proves the asserted lower price, since Hoeffding gives failure probability at most $144\exp(-s_f r_0^2/128)$ for the 18 empirical blocks there.

For the upper bound, except with probability $144e^{-s_f r_0^2/32}$ all true link values on $A$ are within $2r_0$ of target. The six incident charges sum to $12+O(r_0)$ for any free edge. For each pair of transverse spokes of unlike sign along different axes take the elementary three-cube spanned by the two signed directions and direction 0. Its four other faces fill the loop of the two three-edge paths. Their transported products, up to inversion and ordering, therefore give a loop within $O(r_0)$ of $-1$. This follows also by cancelling interior edges of the four-face disk after transporting to one base. The geodesic angles of those faces sum to at least $\pi-O(r_0)$. Reduce the sum to this lower value if needed. For two angles of sum at most $\pi$, replacing them by their mean decreases the sum of $2-2\cos\theta$ by the cosine addition formula. Repeated averaging gives a charge sum at least $8-4\sqrt2-O(r_0)$ for the four. Of the nine unlike pairs exactly one is on the same axis. The eight disks have disjoint face labels, also disjoint from the six incident faces. Their two purely transverse faces identify the signed quadrant and time end, and their other faces identify the displaced axis and side. Thus the total is at least $c_\star-O(r_0)$. Apply (21) in this box at any fixed sufficiently small $\epsilon$, then let $\epsilon$ decrease after taking the asymptotic rate. This proves (22). For other balanced sign layouts the number of unlike different-axis pairs may instead be six.

For the posterior at the indicated prefix, the negative log likelihood per round on a completed link has gradient $(v_a-w_a)/(4-v_a^2)$ for empirical vector $w$ and Hessian between $I/9$ and $I$ on the unit ball. At the target the gradient norm is at most $r_0/3$. Outside radius $12r_0$ the rise is at least $4r_0^2$ and inside radius $r_0$ it is at most $5r_0^2/6$. With Haar cap mass $\ge b_H r^3$, $b_H=8/(3\pi^3)$, the conditional probability of a miss is at most $(b_H r_0^3)^{-1}e^{24\beta-3s_f r_0^2}$. The source misses the star. When all 18 are close the row log oscillation is at most $864\beta r_0$, since each staple uses three links. The conditional mean of each $d_p$ is therefore at least $(1-o(1))e^{-864/4096}>0.8$ under every $P_{t,h}$ there.

Root 2913 preserves **all** box links of the inner box, outputs the identity off the larger inner-link set, and controls chords outside the inner box by $Cs$ if shell chords are $\le s$. A configuration equal to 1 except at the three prescribed negative links, with $e=1$, already has a shell with $s=0$ surrounding the star. The theorem preserves the disagreement inside. It does not attach a Jacobian or a likelihood to the cutoff. On the real schedule (22) has polynomial scale in $R$ and exceeds $C e^{-\gamma R}$ for every fixed deletion rate. This is a local **charge** obstruction only. The next calculation bounds how much reading the still-free edge can change the signed score.

## 9. An all-layer estimate for the signed posterior after a separating record

For radius $b$ let $I_b$ consist of links based on the layer that occur in a face also using a link based strictly inside it. Take the union for all boxes. The other layer links form $O_b$. Every crossing factor in the normalized Wilson integral is determined by the inside and $I_b$. No more distant exterior enters that quotient. At **exact** $I_b$ the remaining exterior record, including $O_b$, conveys no additional information about $X,S$. The ordinary and tilted conditional interior measures are the normalized Wilson kernels with their respective sources. In particular the conditional mean $m(y)$ of $X$ at $I_b=y$ is a sum over boxes, and the log partition $f_t(y)$ of $e^{tS}$ is a sum of logs. The exact first exterior layer screens even if earlier outer layers were only measured noisily. A positive outward normal at a flat face is in $O_b$ since every incident face has bases at radius $\ge b$. There are at least $4(2b-1)^3$ such links per box. At least $(120+o(1))nR^4$ of the $(960+o(1))nR^4$ links are thus in these remainders. This is a different ordering from taking an initial forest. Their savings must not be added without checking overlap.

### Regular measurements and their posterior

Take a common fixed order finishing $I_b$ first. A completed $s$-round block is regular if its twice-empirical-mean vector is within $1/256$ of a unit vector. Given any field the probability of irregularity is at most $8e^{-s/(8\cdot512^2)}$. This holds for fresh rounds, and for the full experiment by a union bound. It need not hold conditional on adverse bits already observed. Let $\pi$ be the product reference on the measured interface obtained by tilting Haar by each block likelihood alone. On a regular block the gradient and Hessian of §8 imply, for a spherical minimizer $v_*$ of the negative log likelihood per round $l$,
$$
             |v-v_*|^2/32\le l(v)-l(v_*)\le |v-v_*|^2 .
$$
Indeed a nearby unit $z$ has gradient norm $\le1/(3\cdot256)$, so strong convexity gives $|z-v_*|\le6/256$. At $v_*$ the gradient is radial of norm $<1/32$, and $v_*\cdot(v-v_*)=-|v-v_*|^2/2$. The radial Haar density is proportional to $r^2\sqrt{1-r^2/4}$ in the chord $r$. Integrating a ball of radius $s^{-1/2}$ in the denominator and a Gaussian tail in the numerator gives $\pi_e e^{s r^2/64}\le C$. For an $L$-Lipschitz scalar the difference on two independent copies is symmetric and has bounded exponential of its square at scale $s/(256 L^2)$ by the triangle inequality and Cauchy. Jensen against the second copy followed by the even-power expansion, using $(2k)!\ge(k!)^2$, gives a centered log mgf at most $C t^2 L^2/s$. Expose independent coordinates of the product one link at a time and apply this estimate to their conditional means. Thus
$$
 \log\pi e^{t(g-\pi g)}\le t^2 v(g),\qquad v(g)=C s^{-1}\sum_e L_e(g)^2.     \tag{23}
$$
Here $L_e(g)$ is the chordal Lipschitz constant at that link. For $\nu=e^W\pi/\pi e^W$,
$$
 |\nu g-\pi g|\le4\sqrt{v(W)v(g)},\qquad
 |\log\nu e^g-\pi g|\le2(v(W)+v(g)).                                         \tag{24}
$$
For the first inequality bound the relative entropy by $4v(W)$ by convexity of the log partition at 1 and 2 and optimize the entropy inequality at both signs. For the second apply Jensen below and Cauchy above, then the first inequality. This is the WQ916 product estimate, applied to a **single separating interface**.

At any history with this interface complete and regular, but any other exterior observations at all, the true ordinary posterior on the interface is such a $\nu$. All earlier observations and the realized remainder are included in $W$ through integration. Since direct observations of $I_b$ were factored into $\pi$, $L_e(W)\le12\beta$ from the six faces. This includes any fixed outer exterior, as well as values pinned in $O_b$. Changing one interface link changes the ordinary and tilted interior log integrals by at most $12\beta$ times the chord separately. Thus $L_e(f_t)\le24\beta$ for all $t$. The precise law relevant to the site derivative is the ordinary one. Interpolate linearly between two interior boundary actions. The derivative is a covariance with a change of action on the crossing faces. Those faces are outside the central small box. Condition on its whole exterior first. Equation (20) holds throughout the interpolation because the conditional central integral is unchanged. Only the single affected box contributes at exact interface. Hence
$$
              L_e(m)\le C_c\,\beta^{1-\alpha}R^5.                            \tag{25}
$$
Here and below constants with subscript $c$ can depend on the two fixed head constants. This replaces the hidden-site range in the derivative estimate by a projected-site bound. The full tilted log derivative uses no smallness of a tilted site.

For the actual $s=s_f$, $|I_b|\le2304n R^3$ gives $v(W),v(f_t)\le C n R^{-9}$ and $v(m)\le C_c n\beta^{-2\alpha} R$. At every further prefix within this layer
$$
  |P_{0,h}X-\pi m|\le C_c n\beta^{-\alpha}R^{-4},\qquad
  |\log Z_t(h)-\pi f_t|\le Cn R^{-9}.                                      \tag{26}
$$
The second assertion uses $\log\nu e^{f_t}$, not $\nu f_t$. Both predictive denominators are included. The comparison is to the same $\pi$ throughout the remainder, even if the outside posterior changes drastically. There is no cost proportional to the number of repeated bits. At exact $I_b$ the differences between all these predictions are zero.

### Signed exponential cost, including at a stopping history

For a bit with ordinary and full-tilt plus probabilities $p,q$, let $Y$ be its plus indicator and $g$ the queried coordinate. Then $p=1/2+P_{0,h}g/4$, $q=1/2+P_{1,h}g/4$. Put
$$
 k=D_{\rm KL}(p\Vert q),\quad a=\frac{\operatorname{Cov}_{P_{0,h}}(X,g)}{4p(1-p)},\quad
 l=\operatorname{logit} q-\operatorname{logit}p,\quad
 \omega=(R-j+1)/R,\quad \zeta=\omega(a-l).
$$
Binary regression and the two log likelihood values give the exact signed increment
$$
     \Delta B=\omega k+\zeta(Y-p),\quad
 C(\lambda)=\lambda\omega k+\log[(1-p)e^{-\lambda p\zeta}
                                  +p e^{\lambda(1-p)\zeta}].                \tag{27}
$$
The second expression is its conditional log mgf. These are WQ916 (10)–(11) in nats. Sum all increments from the correct start as in (19). The weights count the completed prefixes containing the bit. We keep $a-l$ in the test, including its cross term.

Call the bounds on the **diameters** in (26) $A=C_c n\beta^{-\alpha}R^{-4}$ and $B'=C nR^{-9}$, doubling constants. At every regular entrance, and from **any** later history before starting another layer, the sum of the signed increments to any descendant within $O_b$ has absolute value at most $\omega(A+B')$. This is a pathwise telescope. In particular
$$
 \left|\sum_{j=1}^R\sum_{O_b}\Delta B\right|
           \le C_c n(\beta^{-\alpha}R^{-3}+R^{-8})                          \tag{28}
$$
on the common regular event. Its deletion is at most $8\cdot2304nR^4 e^{-s_f/(8\cdot512^2)}$ under every full field law. The contribution can be removed at the requested **fixed** rate in either direction at multiplier $\exp(\lambda\,\mathrm{RHS}(28))$. The remaining histories still include these bits. For the star in §8 all earlier blocks may be arbitrary except for the required interface regularity. The irregular intersection lost from (22) is negligible. Even there the remaining observation of $e$ contributes at most (26)'s diameter. The previously revealed tangent edges can still change the prediction. Their cost is not estimated by (28).

There is also a predictable cost bound. Given any such past, the expected remaining sum of $k$ is at most $B'$ by the log-likelihood chain rule, and the expected sum of $p(1-p)a^2$ is at most $A^2$ by martingale isometry. The elementary bounds $|l|\le(16/3)|p-q|$, $k\ge2(p-q)^2$ and $p(1-p)\ge3/16$ give
$$
 E_h\sum_{\rm rest} C_i(\lambda)
 \le C_\lambda (A^2+B')=:d_0
$$
by the centered range inequality $\log E e^{\lambda\zeta(Y-p)}\le\lambda^2\zeta^2/8$. All the terms are nonnegative. If the conditional expected remaining sum of nonnegative predictable terms is $\le d_0$ at every node, its $k$th moment at any node is $\le k!d_0^k$. Expand in nondecreasing indices and condition just before the penultimate index to sum over the last, allowing equality of indices by predictability. Iterate. Hence the conditional exponential at rate $1/(2d_0)$ is at most two when $d_0>0$, with zero cost otherwise. This bound is uniform at every visited parent within the remainder. A union over layers and signs at threshold $2d_0(\gamma+1)R$ per layer gives total $O_{c,\lambda,\gamma}(n^2\beta^{-2\alpha}R^{-6}+n R^{-7})$ off the allowed ordinary deletion. This is a predictable estimate for this part of the actual grid. It does not bound every early parent preceding $I_b$.

### Fixed cuts, moving domains and exterior normalizers

Here is the charge comparison for the master cut, with its numerical scales explicit. In each base annulus $R+1$ through $2R-1$ take each contained translate of $\{0,\dots,k_0\}^4$, $k_0=\lfloor R/8\rfloor$, $v=6k_0^4$. Sum the six $D$ at every base in its smaller $k_0^4$ cube. Write $C_*=8+6\log50$. Let $G^-$ require all sums at most $48(C_*/6+4)v/\beta$ and $G^+$ twice this. Root 1690 gives $P(B_c)\le e^{-4v}$ per lower failure. At a history, freeze everything outside the test cube by bases. For any two outsides the same internal likelihood factors occur, even at an incomplete raw bit. Source terms miss the cube. Only crossing faces change. Their count is at most $6[(k_0+3)^4-(k_0-1)^4]$. A log weight changes by at most $4\beta$ per face, and normalization doubles the cost. Thus
$$
 P_{t,h}(B_c)\le e^{a_c}P_{0,h}(B_c),\qquad
 a_c=48\beta[(k_0+3)^4-(k_0-1)^4]=o(v).
$$
Mixture over exterior posteriors preserves the comparison. This also compares starting outer kernels with the global ordinary law before observations. For any one common filtration, Ville's inequality on the ordinary conditional expected number of failures at threshold $e^{-v-a_c}$ shows that except on probability $\le n(4R+1)^4e^{-3v+a_c}$ every visited prefix has $P_{t,h}((G^+)^c)\le e^{-v}$ simultaneously for signs and $t$. Starting at a fixed outer exterior costs at most an additional $e^{a_c}$ in this failure bound. Alternatively compare each such posterior with the global posterior at the same local record using the cube argument. This last comparison gives one ordinary record event valid for the exterior supremum. If using several filtrations, union their exceptions. No future success flag is inserted.

At those prefixes a cut starting law changes the log of (18)'s normalized ratio by
$$
 \log\frac{P_{t,h}(G^+)P(G^+)}{P_{0,h}(G^+)P_t(G^+)},
$$
using the corresponding start if fixed, of magnitude at most $-2\log(1-e^{-v})$. The site moves by at most $\operatorname{osc}X\,e^{-v}$. A supremum log partition changes by no more than the uniform pointwise bound on its change. This proves the endpoint and telescoping comparisons. For (27)'s two children on the raw grid, each probability under either law is at least $1/4$, so the cut loss in either child is at most $4e^{-v}$ from the parent bound. The changes in $p,q,a,l,k$ are $O((1+\operatorname{osc}X)e^{-v})$ by the two child means and bounded derivatives on $[1/4,3/4]$. For the conditional log mgf use the maximum difference between the two outcome exponents plus the maximum difference in their log probabilities. Even multiplication by the polynomial number of bits is negligible. The history stays fixed in these comparisons. A pathwise bound on the uncut predictable sums therefore transfers on this common event. No claim of a cut-law moment at unvisited adverse histories is necessary.

For a charge domain that **moves** when a trial link is changed, the conditional mass factors above must be recomputed at the trial value. For a single unobserved link changed from a realized value to any trial value, each affected cube sum changes by at most 24. Thus a failure of the upper cut at the trial implies a lower failure before the change for large $R$. The other links' conditional laws at the two trial values compare by $e^{48\beta}$ from the six faces and their normalization when the source misses the trial link and any direct trial likelihood cancels. Integrate the comparison against the original trial-link marginal to obtain a uniform upper loss $e^{48\beta-v}$ at a good parent. The same argument works with a **fixed** bounded number of changes by multiplying the constants by that count. This handles values of the moving indicator in these integrals. It does not differentiate the indicator, or transfer an arbitrary retained future weight that couples links. A cut through the source would require a different proof.

## 10. A shorter projected test with the same exponential rate

There is a further reduction which removes most repetitions **from the endpoint test**, with a proof of transfer back to the original noisy experiment. It does not equate individual passage times. Take just the first
$$
                         s=\lceil\beta^{2-2\alpha}R^{12}\rceil               \tag{29}
$$
signs per coordinate of each separating link and no other link. Order the reduced readings by the same layers. These are a subrecord of an allowed common ordering of WQ916. The endpoints of the original experiment are unchanged by a common complete predictable order when queries are reindexed by their labels and coins. The reduced experiment uses **its own posterior** from (18), integrating the omitted observations. It does not evaluate full predictions at missing data.

Let $B_E$ denote the exact signed average and $B_s$ the reduced signed average. Use either the simultaneous global law or the fixed outer start, with (19) in the latter. For any regular reduced terminal record $h$,
$$
 \log E[e^{t(B_E-B_s)}\mid h]
 \le C_c n\left[ |t|(\beta^\alpha R^{-4}+\beta^{2\alpha} R^{-9})
                    +\beta^{2\alpha}R^{-8}+t^2\right].                       \tag{30}
$$
For the full regular WQ916 experiment the corresponding bound is
$$
 C_c n\left[|t|(\beta^{-\alpha}R^{-4}+R^{-9})+
                         R^{-8}+t^2(\beta^{-2\alpha}+R^{-10})\right].        \tag{31}
$$
Here $t$ is the real moment argument, including either sign of the requested rate. The physical sources stay at full strength.

**Proof.** At each completed prefix compare the endpoint to that layer's product reference expectation of $m-f_1$ with the deterministic global or outer constant added. Only the current interface is needed. Its posterior has $L_e(W)\le12\beta$ as before, no matter which earlier layers have been omitted. Thus (24) gives the first absolute-error term in (30), using $v(W)\le C n\beta^{2\alpha}R^{-9}$ and $v(m)\le C_c nR$. For (31) use (26). The terminal product reference has exactly these layer marginals. At the terminal record the interacting posterior of the union of the interfaces has log weight with the same individual Lipschitz constants, since all direct readings on these links have been assigned to the reference. The other observed links in the full experiment are integrated with their own likelihoods. Thus $v(W_{\rm all})\le Cn\beta^2R^4/s$. Since each exact layer function uses its own disjoint interface, (25) gives
$$
 v(B_E)\le C_c n (\beta^{2-2\alpha}R^{12}+\beta^2 R^2)/s .
$$
This is where the factor $1/R$ on **endpoints** is needed. Apply (23) by Cauchy to $e^{W_{\rm all}}e^{t(B_E-\pi B_E)}$ and Jensen to its denominator. The log cost is $2v(W_{\rm all})+2t^2 v(B_E)$. This proves both bounds. The proof also works starting after any fixed incoming history and applying the comparison only to wholly fresh future layers. At a partially read layer retain its actual continuation and condition on its completion first. All its realized data are exterior to the fresh layers. Retain all old likelihoods in that conditional law. For scores referenced to the incoming history use the same incoming $P_{0,h}X$ and $\log Z_1(h)$ on both sides. Thus no inverse incoming probability occurs in the transfer. The estimates do not control the value of the incoming score.

**One common event, including the exterior supremum.** In the simultaneous global test retain regular records whose ordinary conditional probability of the exact successful event $G$ is at least $1/2$. The ordinary loss is at most twice the original deletion plus irregularity. For a successful event depending only on interfaces one can also use the reference $\pi(G)\ge3/4$, since $D(\nu\Vert\pi)\le4v(W_{\rm all})=o(1)$ by (23) and thus total variation is $o(1)$ for fixed $n$, uniformly in exterior. The first construction does not need that restriction in the global test.

For 6C4C54 (19) there is an exact way to handle **arbitrary outer-local** $G$. As an auxiliary variable solely for deciding the common event, retain the exact layer $Y$ at $2R+1$, inside the outer ball. It is never used to form the noisy score or change its starting partition. Conditional on $Y$, the law of all other links based in the outer ball is independent of the held outer exterior. Every face meeting the smaller interior has bases of radius at most $2R+1$. Thus at a fixed noisy record and $Y$, the posterior probability of $G$ is the same function for all exteriors, given by the common interior Haar integral. Use that function at threshold $1/2$. Its deletion still costs at most twice the original ordinary loss plus irregularity. This is an enlarged **event** test in this separate one-origin comparison. There is no claim that the extra layer is a permitted WQ916 query. When only a sufficient result for (19) is needed one can simply require an event of the noisy record alone.

Bounds (30) and (31) hold also for the conditional law of the exact score given the regular terminal record **and** $Y$, compared to the original noisy score computed without $Y$. Indeed the proof compares both quantities to the same product reference sum. Fixing $Y$ only changes $W_{\rm all}$ in the final posterior and preserves its single-link log bounds. The earlier endpoint comparisons still use their original laws. The constant $b_u$ is held fixed on both sides. This argument avoids transferring the ordinary mass of a rare deletion directly to a worst exterior.

With the respective retained variables just specified, conditional Cauchy gives
$$
 E[1_G e^{\lambda B_E}\mid\text{retained variables}]\ge
     \tfrac14 e^{\lambda B_s-J_h(-\lambda)}
$$
on the successful record event, where $J_h$ is (30) or (31). Conversely, given a successful record event, intersect it with regularity and keep fields having channel probability at least $1/2$ of that intersection, with $Y$ taken from that same field if used. The ordinary deletion at most doubles. This field event is independent of signs and held exterior. Its exact integral is bounded by twice the integral with the record indicator. Apply (30) or (31) at $+\lambda$ conditionally and integrate. Both directions work at every starting exterior in the local experiment, including the true $b_u$. This proves same-rate equivalence for the joint test and for the one-origin test with the stated auxiliary event variable. The reduced experiment has $O(n\beta^{2-2\alpha}R^{16})$ actual score readings. Although $\alpha$ can be extremely small, the fraction of the original query count tends to zero.

### A proved variable rate and the still missing fixed rate

For completeness, one can quantify a further improvement on the joint global law by using the separate paper estimate *III-WilsonProjectedHeads*, §3 (16a), as an input. That estimate is an ordinary projection bound. This paragraph is conditional on its paper proof. For a single site let $Z_i$ be the absolute radially averaged ordinary prediction in site units on the exact or noisy grid. Conditional expectation and Minkowski give
$$
  \|Z_i\|_p\le C\min\{\beta^{-\alpha}, (p/\beta)^2[1+\log_+(\beta/p)]\}
                 \quad(p\ge1).
$$
The first bound is (20). For noisy endpoints the tower law applies because each measured prefix is exterior to that endpoint. Taking the geometric mean of the two terms gives $\|Z_i\|_p\le Cp\,\beta^{-1-\alpha/2}\sqrt{1+\log\beta}$. By $p!\ge(p/e)^p$ and Hölder over the fixed list, eventually
$$
 P\exp(\lambda_R |B|)\le C^n,\qquad
           \lambda_R=\frac{\beta^{1+\alpha/3}}{d\max_i |u_i|}.                \tag{32}
$$
Indeed the extra factor $n\sqrt{1+\log\beta}\,\beta^{-\alpha/6}$ tends to zero after the allowed onset. For the log part, compare any two normalized interior kernels across the radius-$R$ surface. At most $6[(2R+3)^4-(2R-1)^4]$ crossing faces per box change, with $4\beta$ per log weight and a doubling for normalization. Integrate the positive $e^S$ and mix over exteriors. Thus $|\log\rho_t(h)|\le C n\beta R^3$ at every history, and $\lambda_R\beta R^3=o(1)$. Without the separate projection input the same proof using root 1690 and Jensen gives rate $\beta/(384d\max |u_i|)$ with a common base, as in 6C4C54 (15). Neither rate is fixed. No estimate from this paragraph passes automatically to the outer supremum.

**Exact remaining joint lemma.** For either the actual full order of §9 or the reduced experiment, keep all incoming data for the chosen experiment. On the full order let $\mathcal U$ consist of the readings up to completion of each $I_b$, omitting only the remainders in (28) from the **sum**. On the reduced order take all readings. With the quantities of (27), an exact sufficient test at the requested rate is
$$
 \sup_{0\le H\le e^{\kappa R},\ E_0 H=1}
 \left\{ E_{H} \sum_{i\in\mathcal U}
   [\lambda\omega_i k_i+\lambda\zeta_i(r_i-p_i)]
               -\sum_{i\ \mathrm{all}} E_{H}D_{\rm KL}(r_i\Vert p_i)\right\}
                  \le C n.                                                 \tag{33}
$$
Here $H$ is a terminal record density, $r_i$ its predictive probability at that parent, $E_H$ integrates under $H$ times the ordinary record law, and $\kappa$ is fixed before the lists. Use a fixed order to avoid ancillary terms. This is a projected signed condition. The expression in braces is precisely $E_H U-E_H\log H$ for $U$ the retained signed sum times $\lambda$. This follows by conditioning the linear bit increment and the ordinary chain rule. The entropy charge includes even the omitted readings because a policy may select later histories through them.

For sufficiency choose $H=\min(e^{\kappa R},e^U/z)$ with $E_0H=1$, which exists by continuity in $z>0$. Since $U-\log H\ge\log z$, (33) yields $z\le e^{Cn}$. Discarding the saturated set costs $\le e^{-\kappa R}$ and leaves the desired integral. Intersect over signs and include the regularity event. Take $\kappa\ge\gamma$ for the prescribed deletion. In reverse, given the successful global test, any cap with $\kappa<\gamma$ yields (33) after changing the base. On the good set apply Jensen under $H$ with that set normalized. The entropy of the split costs at most $\log2$. On the excluded set its mass under $H$ is $O_{n,h,\delta}(e^{-(\gamma-\kappa)R})$ and $|U|$ is at most polynomial by the ranges of $X,S$ and the number of endpoints. Use (28) for the full order. These implications specify the deletion slack without changing $\lambda$. For a one-origin sufficient test use a **single** local good record event, take the outer supremum of the restricted exponential and include (19) and the ordinary starting mean. Choosing different saturated sets at each exterior is not justified.

In particular $H=1$ in (33) tests ordinary-first weighted relative entropy. A conditional event of mass $p\ge e^{-\kappa R}$ tests its **signed** mean with allowance $\log(1/p)$. The pin event (22) costs order $\beta$ in this budget. Equation (28) pays the remaining free-link readings there. It does not pay the earlier formation of that record or prove a large positive signed score on it. At every parent, without (33), the elementary global bound on the score is only $O_c(nR^5\beta^{-\alpha}+n\beta R^3)$ from (20) and the surface comparison. For the original ordinary empty start the expected unweighted KL of all bits is $O(n\beta R^3)$, since it equals the negative mean terminal log ratio. After an arbitrary prefix the analogous conditional bound follows by subtracting two such log ratios. This still grows exponentially in $\beta$ on the physical schedule. The martingale variation in (27) needs the actual site and log-odds **difference** in the earlier layers.

## 11. Handoff and checks

For the posterior and contact work, (26)–(28) pay complete remainder readings including loops with already known endpoint frames. This uses a separating layer first, unlike the long-path-first orders of JC862 and LF274. The two decompositions can be compared at the common endpoints but their earlier prices cannot simply be added. No signed estimate for the separate hybrid contact law or a differentiable moving indicator follows. PF417's late-round estimate is a raw chronological estimate. The thinning in (29)–(31) is a comparison of averaged endpoint statistics. It does not assert that the discarded late increments alone have small variation in that chronology.

The two outstanding estimates are (17) for the integrated-weight reverse law at physical depth, including admissible threshold propagation and the further hypotheses of 2912, and (33) for the earlier signed records. An alternative proof could bypass one or both sufficient routes. The energy estimate (5) and the probability estimate (11) establish neither the sharpness interval nor the anisotropy, derivatives, mixed differences and positivity needed for the form induction. No continuum conclusion follows.

**Lean scope.** WeightedCurl4D.lean covers the scalar normalization, the quadratic and reciprocal bounds, the scalar implication of (7), the signed numerator equivalence and the arithmetic implication of (15). In adjoint_budget pad the final supremum by zero at the next index, enlarge $C$ to at least one and use $e=\max e_i\le1$ with $4Ce(1+400C)\le1$. The proof carries an envelope for $w_i^*+4w_{i+1}^*/3$ and bounds the gradient by a recursion with ratio $31/32$ and forcing $(7/8)^i$. It yields $u_N\le1+400C$, $\sum_{i<N}v_i\le384$, $\sum_{i<N}w_i^*\le16$. The latter is looser than the direct two-step series. This is an implication from the stated input inequalities. The exact mask identity, nonlinear expansion, pressure, measure theory and geometry have not been formalized here.

As a separate numerical check of (6), I evaluated all 192 words per wire at a periodic seam with noncommuting site-dependent SU(2) links, a left rotation of the normalized mean, and a large gauge transformation. Halving the small angle twice from $2^{-9}$ on coarse sides 2, 3 and 5 gave successive maximum remainder ratios between 3.991 and 4.002. Reversing the noise sign gave ratios between 1.998 and 2.001, consistent with a surviving linear error. These finite checks are independent of the analytic proof and the integer certificate. Read the accompanying README for commands, limitations and negative controls. I compiled the standalone scalar file with Lean 4.35.0, reimported its module, checked all seven axiom reports and tested seven changed conclusions. No III root was built or changed. The older outstanding axiom probes and forged controls for 2883 and 2892 are separate obligations.
