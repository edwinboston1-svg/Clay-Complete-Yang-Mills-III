# From Wilson cube pairs to physical energy on the proposed SU(2) schedule

**A correction to (28), a larger controlled interval, and a test on one line of the actual torus**

27 December 2026 · Companion to [I](./III-WILSON-CUBE-CONTACT-NOISE-AND-LOCAL-OS-ENERGY-54399941D0.md) · Source key at the end

### Results and limits

* Equation (28) of [I] fails at its lower endpoint for every bump specified there. The first relative mesh correction after averaging the 24 faces and integrating the floor cells is $20\sum_i z_i^4/|z|^6$ in lattice coordinates. Its dilation derivative has the wrong sign and order for (28).
* The **integrated** loss does go to zero through a growing interval. Below I prove a two-radius estimate by local Wilson integration by parts. It gives the angularly uniform pair law for $1\ll d=o(\beta^{3/28})$ in lattice units. A separate, shorter argument from the displaced estimate gives $d=o(\beta^{1/40})$. The stronger estimate and the expansion are paper proofs. The associated Lean file concerns the shorter argument and the transport-length refinement of the cut estimate.
* The replacement test uses the curvature of the log of the **periodic time-axis covariance**. It cancels both the field normalization and a linear energy shift. A finite circle boundary term restores the energy information. I prove the ultraviolet part, including summability, and give the exact unpaid inequalities. They involve neither a limiting field nor a lower bound on a prescribed continuum norm.
* Periodic reflected polynomials have a common physical time evolution up to a quantified error under boundedness of their reflected norms. This part needs no cold box. Under the source cold bound a second mirror controls transverse momenta. With the stated remaining axis estimates this gives fixed local scalar survival, scalar two-point reconstruction and a conditional spectral lower bound $\log(25/2)/\ell$ on the full excited transfer space. No sector-to-local inference enters.
* The interval between powers of $\beta$ and $1/a$ remains open. There is no proof here of coldness on the schedule, a nonzero fixed-scale Wilson limit, or existence and a mass gap for continuum Yang–Mills.

## 1. Law, mesh and scales

Write $e_i$ for the four lattice unit vectors, $|x|$ for the Euclidean norm and $d(x)=\|x\|_\infty$. The finite law has independent probability Haar as reference measure on **positive links** and density
$$
 Z^{-1}\exp\{\beta\sum_p\chi(U_p)\},\qquad \chi(U)=2\operatorname{Re}U=\operatorname{ReTr}_2 U.
$$
Use quaternion coordinates, product around a positively oriented square, and each unoriented square once. On the even periodic side $N$, let $C_x$ be the average of $\chi/2$ over the 24 squares of the unit four-cube at $x$. Set
$$
 c(n)=\operatorname{Cov}(C_0,C_n),\quad c(j,\mathbf z)=c((j,\mathbf z)),\quad c(j)=c(j,\mathbf 0),
 \qquad \Phi(x)=\frac{C_{\lfloor x/a\rfloor}-\mathbb E C_0}{c_R a^4},\qquad c_R=4.
$$
The floor index is reduced modulo $N$. All comparisons below concern this field. See [L 256–271,469–509,654–657,1412–1414, K 1757–1761, A 630–651,663–681,709–717,791–794,896ff, Z 81–95,543–546, FA 61–73, Car 107–118, LC 646–667,702–710]. Put $\theta x=(-x_0,\mathbf x)$ and $Q(f,g)=\mathbb E[\overline{\Phi(f\circ\theta)}\Phi(g)]$ with Lebesgue smearing. The reflected time cell is $-j-1$.

Fix $\ell>0$, integer $M\ge1$, $K(m)\ge m$, $B=2^mM$, $a=\ell/B$, $D=2^{K(m)}B$, $N=2D$, $L_*=\ell/M$. At level $m$ take
$$
 c_1=\frac{11}{6\pi^2},\qquad
 \beta=b+c_1 m\log 2+\frac{51}{121}c_1\log(b/c_1+m\log2)+e_m,\qquad
 b\ge 2c_1,\quad e_m\ge-c_1,\quad e_m\to0 .
 \tag{31}
$$
These are [T 148–161,194–195,246–262,437–458, S 122–128, Sl 1093–1102, W 547–558]. In particular $l(aj):=\log(L_*/(aj))=m\log2-\log j$. At every polynomial distance $1\le j\le\beta^p$ with $p$ fixed, $l(aj)/\beta=1/c_1+O_p(\log\beta/\beta)$. This follows by substitution. It supplies no dynamical scale calibration. The extra cold condition of [S] is
$$
 A_\beta(B):=2\log Z(B,2B,2B,2B)-\log Z(2B,2B,2B,2B)\le1/80
 \tag{32}
$$
at every level, with the same coupling in the two partition functions. The arguments using it below only need it eventually. The estimates in §§2–5 use no (32).

## 2. The two radii already in the library

Let $P$ denote the $\ell^2(\mathbb Z^4)$ orthogonal projection on closed two-forms, with one component per positive coordinate plane [Prj 158–170,214–231]. For a face $q$ let $a_q$ be its plane and $o_q$ its base offset in the unit cube. Put
$$
 \mathcal K(n)=\frac1{1536}\sum_{q,p}
       P_{(o_q,a_q),(n+o_p,a_p)}^2,\qquad L=\frac1{16\pi^4}.
$$
This is `pairKernel` [Cx 104–110]. By [DP 289–331], on any $N=2m'\!,\ m'\ge2$, integers $s,t$ with $1\le s,\ 4s+3\le d(n),\ 2(d(n)+1)\le t,\ 16t^4\le N,\ t^{40}\le\beta$,
$$
 s^4t^4\,|\beta^2 c(n)-\mathcal K(n)|\le C_{\rm pair}.
 \tag{33}
$$
Here $C_{\rm pair}$ can be the absolute value of `pairPrice`. Translation invariance permits arbitrary base. Thus for any finite signed weights $w_i$ and eligible displacements $n_i$ at the same $s,t$, the absolute sum after multiplication by $s^8$ is bounded by $C_{\rm pair}(s/t)^4\sum_i|w_i|$. Sum over successive doublings of $s$ with a common bound on this last norm. The cost is at most $16/15$ times the last budget. This is useful with signed derivatives of cell integrals.

[Kz 312ff] gives $|n|^8\mathcal K(n)\to L$. For each $\varepsilon>0$ there exist $S,A$ such that uniformly for $s\ge S,\ t\ge As$ and $4s+3\le d(n)\le32s$, under the size and coupling hypotheses of (33), $||n|^8\beta^2 c(n)-L|\le\varepsilon$. Indeed $|n|^2\le4096s^2$, and one first makes $4096^4 C_{\rm pair}/A^4\le\varepsilon/2$. Compare the different window in [Law 102–107]. Neither window uses confinement.

## 3. A local Wilson estimate on a larger interval

**Theorem 1.** There are numerical $C<\infty$ and $R_0$ such that for every integer $R\ge R_0$, $\beta\ge R^7$, even $N\ge 40R$, and integer displacement with $d=d(n)$ sufficiently large and $d\le R^{3/4}$,
$$
 d^8|\beta^2 c(n)-\mathcal K(n)|\le C\,d^2 R^{-3/2}.
 \tag{34}
$$
Lower thresholds are numerical. Taking $R=\lfloor\beta^{1/7}\rfloor$ gives the stated $o(\beta^{3/28})$ range. The proof below gives details of the boundary, transport and derivative costs. Every random norm in this section is $L^p$ of the single normalized periodic Wilson law, with Euclidean component norms for vectors. Constants can depend on the fixed moment order.

### 3.1 Coordinates and the one large average

Write $\lambda=\beta^{-1/2}\le R^{-7/2}$, $u_p=2-\chi(U_p)=|1-U_p|^2$. By [Gd 3100–3105] for each integer $k\ge1$,
$$
 \mathbb E(\beta u_p)^k\le ((k+2)/e)^k (k+2)^2/4 .
$$
Thus $\|1-U_p\|_q\le C_q\lambda$ for any fixed finite $q\ge1$. Use a translated nonwrapping coordinate box, rooted at its lower corner. Write $g_x$ for the ordered coordinate path product from the root, $V_{xy}=g_x U_{xy}g_y^{-1}$, and
$$
 F_p=2\lambda^{-1}\operatorname{Im}(g_x U_p g_x^{-1})\quad (p\text{ based at }x).
$$
Choice of axes agrees up to a fixed orthogonal basis with the readings of [Pa 112–127, Ff 404–409, Ax 268–281]. Each $\|F_p\|_q$ is bounded. In a chart of side $O(r)$ each interior $\|V_e-1\|_q\le C_q\lambda r$. Commute the last link of the path past the later coordinate legs. Each interchange costs a conjugated plaquette distance and there are $O(r)$ interchanges. The triangle inequality in the group and Minkowski give the bound. For two such charts of sizes $O(r)$ and $O(R)$ with $r\le R$, on a common box of diameter $O(r)$, the relative rotations at the sites differ in $L^q$ by $O_q(\lambda Rr)$ from one random common rotation. Indeed $g'_xg_x^{-1}$ changes across an edge by multiplication on the two sides by the corresponding $V'_e,V_e^{-1}$. Chain along at most $C r$ edges. By Hölder the same error holds in $L^4$ for any nonnegative average of mass one of the $F$'s after this common rotation. It preserves the length of each three-vector pointwise.

Use the lattice ball exit probability $w_r$ averaged over the integer radii $r,\dots,2r-1$ and its averaged zero-extended Dirichlet Green function $g^{[r]}$ with source at zero. Write $\mathcal L=-\Delta_{\rm lat}$. Then
$$
 \mathcal Lg^{[r]}=\delta_0-w_r,\qquad
 \|w_r\|_{\ell^1}=1,\quad 0\le w_r\le64r^{-4},\qquad
 \|w_r\|_{\ell^2}\le8r^{-2}.
$$
Both supports lie in the sup ball of radius $2r$. These facts are [Av 109–117,228–239,380–415,432–435,464–493,513–516]. Translates at one plane are two-form tests. Use $X_i(f)=\sum_p f_p F_{p,i}$ and $X(f)=(X_1,X_2,X_3)$.

In the common chart of [LP 430, Ts 174–175, Ln 246–247, Pl 149–156,366–368] with parameter $16R$, centered near the first cube, the two face centers are inside the allowed inner box for all sufficiently large $R$. The chart width $32R+4$ fits. We need
$$
 \|X(w_R)\|_4\le C R^{-3/2}
 \tag{35}
$$
at either face, with the weight centered at its **base** and the same plane. The following refinement of the word length in the cut proof matters. Directly applying the hypothesis printed at [Slx 319–323] would require a ninth power.

1. In [Ex 472ff,527–535, Cu 150–200], normalize the weights on $T$ distinct base links to have squared sum at most one. For paths of lengths at most $J$, the squared budget is at most $TJ^2$ by Cauchy–Schwarz, extending the word by the empty word off those links. The step replacing $J$ by $T$ in [Cu 172–179] is unnecessary. Thus $32TJ^2\le\beta$ suffices for the very same fourth-moment conclusion [Cu 202–216], by applying `su2_moderate` with order two and undoing the normalization. The zero weights case is immediate.
2. Slice in the higher of the two plane directions as in [Slx 90–96,133–155,296–329]. Each slice lies on a reflection cut. It has $T=(4R+1)^3$ possible base links. The coordinate paths from one corner of the slice to the bases use the other three axes, with $J\le12R$. Indices are distinct since $N\ge40R$. The relabeling to the cut preserves the word lengths and its possible reversal sign disappears in every even moment [Tp 135–153,237–276]. Thus the refined condition costs $O(R^5)$, paid for all large $R$. The weights have mass at most $C/R$ and squared sum at most $C/R^5$ on each slice. The transported sum of scaled readings therefore has $L^4$ norm at most $C R^{-5/2}$ there.
3. Changing those paths to the chart paths costs at most $C\lambda R^2$ per field after a common rotation for the slice, by the edge estimate above along the slice route. This is the transport comparison of [Tx 206–222, Cu 87–104]. Multiply by the slice mass and sum the $4R+1$ slices in $L^4$. The total is $C(R^{-3/2}+\lambda R^2)$, proving (35). Compare the $R^{14}/\beta^2$ term at [Si 199–222]. There is no assertion that different cuts are independent.

### 3.2 A local integration-by-parts identity with the frame derivative included

Write $\mathrm d$ for the forward cellular exterior derivative and $\delta=\mathrm d^*$ for its counting adjoint, so $\mathcal L=\mathrm d\delta+\delta\mathrm d$ on each component. The following estimates concern the interior of a chart of side $O(r)$. All paths used for frames stay in that chart.

For a positive link $e=(x,y)$ and unit imaginary quaternion $I_i$, differentiate $U_e$ by left multiplication with infinitesimal generator $g_x^{-1}I_i g_x$. Denote the vector field by $D_{e,i}$. The increasing coordinate path to $x$ does not include the outgoing edge $e$. Hence this vector field has zero product-Haar divergence. With $\mathscr S=\beta\sum_p\chi(U_p)$,
$$
 -\lambda D_{e,i}\mathscr S=(\delta F_i)_e+E_{e,i},\qquad
 \mathrm d F_i=J_i,\qquad
 \|E_{e,i}\|_q+\|(J_i)_b\|_q\le C_q\lambda r .
 \tag{36}
$$
Here $b$ is any interior elementary three-cube. For the first identity start an incident plaquette at the varied edge, using cyclicity. Differentiating the full trace gives minus twice the corresponding imaginary component, with incidence sign. Returning to its base frame conjugates the direction by at most four $V$'s. The resulting error is bounded by a constant times the product of $|F_p|$ and the sum of those link distances to one. For the second identity multiply the six oriented face holonomies transported to a common vertex in a cancelling order. One can obtain this order by taking the boundary word of five faces forming a disc, cancelling tree edges, then closing by the sixth face. The linear imaginary part is the oriented sum. The error after division by $\lambda$ is bounded by $C\lambda^{-1}(\sum_p|U_p-1|)^2$ plus the same short transport errors. Hölder proves (36). This argument also applies at reversed incidences.

Let $[e:p]=(\mathrm d\mathbf1_e)_p$. Differentiating the reading itself gives the following pointwise decomposition, where the bounds are in $L^q$:
$$
 \lambda D_{e,i}F_{p,j}=2\delta_{ij}[e:p]+B_{epij}+H_{epij},
 \quad
 \|B_{epij}\|_q\le C_q\lambda r\,\mathbf1_{e\in\partial p},
 \quad \|H_{epij}\|_q\le C_q\lambda\,\mathbf1_{e\in\mathrm{path}(p)} .
 \tag{37}
$$
For the explicit edge derivative, replace the short conjugating products and the plaquette by one. The remainder costs $O_q(\lambda r)$ as above. The derivative of the path product occurs at most once and differentiates a conjugation. The commutator with the identity vanishes, leaving $O_q(\lambda)$ in (37). Omitting this path term, or treating a moving frame as fixed under every link variation, would invalidate the proof.

Two Green estimates suffice. For $g=g^{[r]}$ or any difference of two such kernels with radii at most $r$ at the same base,
$$
 \sum_x|\nabla_i g(x)|\le Cr,\qquad
 \sup_{\text{coordinate lines }L'}\sum_{x\in L'}|\nabla_i g(x)|\le C .
 \tag{38}
$$
Indeed the zero-extended ball Green function is between zero and $(2+|x|^2)^{-1}$ by [Av 117,169,253–262]. This gives the second bound even when the line is transverse to $i$. For the first, each such ball function $G$ is even and decreasing in each absolute coordinate. Evenness is uniqueness for the Dirichlet problem. If $G(x)-G(x+e_i)$ had negative minimum on $x_i\ge0$, both sites would be interior, and the difference would have nonnegative negative Laplacian there, including at the source. Every neighbor is at least the minimum, also at $x_i=0$ by oddness of the difference across the intervening half-step. Equality would propagate the minimum in direction $+i$ to the exterior, a contradiction. Sum the line variations $2G(0,y)$ over $y\in\mathbb Z^3$, $|y|\le2r$. The sum is $O(r)$. Average and subtract. This proves (38).

Take $h$ to be such a Green kernel in one plane, or its negative, and put $b=\mathcal L h$, $A=\delta h$. Use $r$ large enough to cover both radii and the entire stencil, with chart side at most a fixed multiple of $r$. For any smooth insertion $Y$ one has
$$
 \mathbb E X_i(b)Y=\lambda\sum_e A_e\mathbb E D_{e,i}Y+\mathbb E Z_iY,
 \quad \|Z_i\|_q\le C_q\lambda r^2 .
 \tag{39}
$$
In fact $Z_i=\langle\mathrm d h,J_i\rangle-\langle A,E_i\rangle$ by (36) and Haar integration by parts. All these fields are local to the chart. Moreover for $f$ any single-plane probability weight in the chart,
$$
 \lambda\sum_e A_e D_{e,i} X_j(f)
 =2\delta_{ij}\langle P b,f\rangle+Z_{ij}(f),
 \qquad
 \|Z_{ij}(f)\|_q\le C_q\lambda(1+r^2\|f\|_\infty).
 \tag{40}
$$
Indeed $\mathrm d\delta h=P\mathcal Lh$ since $\mathrm d\delta h$ is closed and $\delta\mathrm d h$ is orthogonal to all closed fields. Charge (37) on incident plaquettes by $C\lambda r\|f\|_\infty\sum|A_e|$. Charge its path term by the second estimate in (38) along at most four straight segments for each $p$. The fine cochain is always supported with a margin. This permits counting summation by parts on $\mathbb Z^4$ inside the finite torus. Equations (39)–(40) are identities with random error terms, so one may insert an exterior observable before using any inequalities.

### 3.3 Smooth legs in the common chart

Let $1\le k\le R^{3/4}$, $f=w_k$ and $f_*=w_R$ at the same face. The Green difference realizes $b=f-f_*$ in (39). Use $r=R$ and put
$$
 \rho=R^{-3/2},\qquad \xi_k=\lambda(1+R^2 k^{-4}).
$$
Then $\lambda R^2\le\rho$, $\xi_k\le 2\rho k^{-2}$ since $k^2\le R^{3/2}$, and $\rho\le k^{-2}$. Inserting $Y=X_i(f)^3$ and writing $u=\|X_i(f)\|_4$ gives
$$
 u^4\le C\rho u^3+C(k^{-4}+\xi_k)u^2.
$$
Use (35), (39), the three differentiated legs from (40), Hölder, and $\|P\|\le1$. It follows, including for $u=0$, that
$$
 \|X(f)\|_4\le C k^{-2}.
 \tag{41}
$$
The same bound holds for the weight in a local chart of side $O(k)$, by the rotation comparison $C\lambda Rk\le Ck^{-2}$. All estimates apply at either face. The common chart includes all these balls and any enclosing local chart used below once $R$ is large, since $d/R\le R^{-1/4}$.

For $f,g$ chosen independently from the two translated plane tests of radius $k$, including repetitions, put $G_{ij}(f,g)=2\delta_{ij}\langle Pf,g\rangle$. Then
$$
 \begin{aligned}
 |\mathbb E X_i(f)X_j(g)-G_{ij}(f,g)|&\le C\rho k^{-2},\\
 \left|\mathbb E\prod_{\alpha=1}^4 X_{i_\alpha}(f_\alpha)
 -\sum_{\text{three pairings}}\prod_{(\alpha,\gamma)}
 G_{i_\alpha i_\gamma}(f_\alpha,f_\gamma)\right|&\le C\rho k^{-6}.
 \end{aligned}
 \tag{42}
$$
For the pair, apply (39) to the first difference and use (40) on the other leg. The large average and $Z_i$ each cost $C\rho k^{-2}$. Replacing $Pb$ by $Pf$ costs $C R^{-2} k^{-2}$. For four slots the first two costs become $C\rho k^{-6}$, and differentiating the other three costs at most $C(\xi_k+R^{-2}k^{-2})k^{-4}$ in error. Each retained factor is $O(k^{-4})$. Apply the pair estimate to its remaining pair. These arguments give (42) also for distinct color indices, without a color factorization hypothesis.

### 3.4 Returning to point observables on both sides

Take a dyadic $h$ with $d/1024<h\le d/512$ (include the upper endpoint when it is a power of two). Use separate local coordinate boxes for the two faces. A box at radius $k$ may have coordinate intervals $[-8k,8k]$ about its base. It contains the stencils through $2k$ with one step to spare. Up to $k=h$ the two families are disjoint, even allowing the unit face offsets. Write $W_k=|X(w_k)|^2$ in that radius's local chart and $W_0=|F_p|^2$ for the point reading. I claim there are local random variables $Z_p$ with
$$
 \mathbb E[(W_0-W_h-\mathbb E(W_0-W_h))Y]=\mathbb E[Z_pY],
 \qquad \|Z_p\|_2\le C\lambda(1+\log h)
 \tag{43}
$$
for every bounded $Y$ of the links of the **other** box. The same identity holds for bounded observables on the entire exterior of the first box.

For one doubling, use the larger local chart for both radii first. The difference of the squared readings is a sum of products of the difference of the two readings and their sum. Use (39) for the difference with radius parameter $2k$. Its derivatives do not hit $Y$. On the sum, (40) gives a deterministic constant and a local error of $L^2$ norm $O(\lambda(1+k^2 k^{-4}))$. The other local error has $L^2$ norm at most $C\lambda k^2\cdot k^{-2}$ by (41) in $L^4$. Undo the change of chart for the smaller test. The error in the vector after a common rotation has $L^4$ norm at most $C\lambda k^2$, hence the error in its square has $L^2$ norm at most $C\lambda$. The point-to-one step uses $\delta_0-w_1$ and the same proof with bounded norms. Centering removes all deterministic constants and costs at most twice the norm of the error. Sum the actual local remainders. The identities extend to bounded exterior $Y$ by integrating the interior links first. This proves (43).

Apply (43) at the first face against the second centered square and then at the second against the first local remainder and centered smooth square. At fixed cutoff all these variables are bounded. In covariance the point squares can thus be replaced by the local smooth squares with error at most
$$
 C(z h^{-4}+z^2),\qquad z=\lambda(1+\log h).
$$
The price of returning the two smooth squares to the common chart is at most $C\lambda R h\cdot h^{-2}\cdot h^{-4}$ by (41). Since $z h^2\le C\rho$ and $\lambda R h\le\rho$, the combined error is $O(\rho h^{-6})$. This double use of the exterior identity is important. A one-sided $L^2$ error multiplied by the norm of a raw square would lose powers of the separation.

For disjoint faces at this distance, $\langle Pw_h^p,w_h^q\rangle=P_{pq}$ exactly. Indeed replacing either point by its exit average changes the entry by the pairing with $\mathrm d\delta g^{[h]}$, supported away from the other weight. By (42), the common-chart covariance of the two smooth squares is $2\cdot3\cdot(2P_{pq})^2+O(\rho h^{-6})$. The paired terms internal to the two squares cancel against the product of the true means up to that same error. Finally
$$
 4\beta u_p=|F_p|^2+\beta u_p^2,\qquad \|\beta u_p^2\|_2=O(\beta^{-1}).
$$
Thus $\operatorname{Cov}(\beta u_p,\beta u_q)=3P_{pq}^2/2+O(\rho h^{-6}+\beta^{-1})$. Since $C=1-\sum_p u_p/48$ and $\beta^{-1}\le R^{-7}\le\rho d^{-6}$, summing gives (34). $\square$

## 4. The lattice term that defeats (28)

### 4.1 Expansion before integration over the cells

Put $q(x)=\sum_i x_i^4/|x|^4$ for $x\ne0$. Then uniformly over directions
$$
 \mathcal K(x)=L\left[ |x|^{-8}+(20q(x)-4)|x|^{-10}+O(|x|^{-12})\right].
 \tag{44}
$$

Here is a derivation to fix the sign and stencil. The Green function of [Gr 294–312,445ff] solves $-\Delta_{\rm lat}G=\delta_0$ and vanishes at infinity. Hence it is the inverse torus Fourier transform of $(4\sum_i\sin^2(p_i/2))^{-1}$ by integrability, the Riemann–Lebesgue lemma and the maximum principle. Use $e^{ipx}$ and inverse factor $(2\pi)^{-4}$. The two singular terms are $|p|^{-2}$ and $\sum_i p_i^4/(12|p|^4)$. The remainder is of symbol order two near zero, meaning each derivative of multiorder $\alpha$ is $O_\alpha(|p|^{2-|\alpha|})$, by Taylor expansion on rescaled annuli.

For precision multiply both terms by $e^{-|p|^2}$ on $\mathbb R^4$ and periodize. The additional constant at zero and smooth tails cost rapid decay with smooth cutoffs. With $b_0=1/(4\pi^2)$, $U=|x|^{-2}$, $V=(2q-1)|x|^{-4}$, their inverse transforms are $b_0 U$ and $b_0 V$ up to terms with second differences $O(|x|^{-8})$. Indeed for $k_t=(4\pi t)^{-2}e^{-|x|^2/(4t)}$ they are $\int_1^\infty k_t\,dt$ and $\sum_i\int_1^\infty(t-1)\partial_i^4 k_t\,dt/12$. Extending the first to zero changes it exponentially little. In the second replace $t-1$ by $t$ and extend to zero. The discarded fourth derivatives of the first have the stated second-difference decay. Substitution of
$$
 \sum_i\partial_i^4 k_t=k_t\left(\sum_i x_i^4/(16t^4)-3|x|^2/(4t^3)+3/t^2\right)
$$
and $u=|x|^2/(4t)$ gives $b_0 V$. After applying two differences, the order-two symbol remainder has order four. On dyadic shells of radius $\sigma$ its Fourier integral is at most $C_n\sigma^8(1+\sigma|x|)^{-n}$ by rescaling and integration by parts. Sum with $n>8$.

The forward-backward difference [Pe 223–225, Lt 143–144] has center $x+(e_i-e_j)/2$. Taylor expansion there gives $b_0(H_{ij}+J_{ij})+O(|x|^{-8})$, with
$$
 H=\nabla^2 U,\qquad J_{ij}=\partial_{ij} V+
 (\partial_i^3\partial_j+\partial_i\partial_j^3)U/24 .
$$
For a symmetric matrix $H$ put $\mathcal B(H)(v\wedge w)=Hv\wedge w+v\wedge Hw$. The four signed terms in [Kz 106–116] give the entry $-b_0\mathcal B(H+J)_{a_p a_q}$ at
$x+\delta_p-\delta_q$ up to $O(|x|^{-8})$, where $\delta_p=o_p+\frac12\sum_{i\in a_p}e_i-\frac12\mathbf1$. In every nonzero term one index is shared, so this is exactly the shift of the centered stencil. Conditional on a plane, the two complementary entries of $\delta_p$ range uniformly over independent signs times $1/2$. The two face sums are a product of counting averages.

After averaging, the plane sum has prefactor $16b_0^2/1536=L/96$. The eigenvalues of $H$ are $(6,-2,-2,-2)|x|^{-4}$, hence $\mathcal B(H)^2=16|x|^{-8}I_6$. The leading sum is $96|x|^{-8}$. By symmetry all odd shift orders cancel. The second-order shift contributes
$$
 \frac18\sum_{a,b,i}(\mathbf1_{i\notin a}+\mathbf1_{i\notin b})
 \partial_{ii}\big(\mathcal B(H)_{ab}^2\big)
 =\frac14\Delta(48|x|^{-8})=576|x|^{-10}.
$$
Indeed three rows exclude a given coordinate, and the same holds for columns. For the cross term, diagonalize $H$ to see $\operatorname{tr}\mathcal B(H)\mathcal B(J)=2\operatorname{tr}(HJ)+\operatorname{tr}H\operatorname{tr}J$. On $|x|=1$,
$$
 \begin{aligned}
 \operatorname{tr}(H\nabla^2V)&=8(20)V-2\Delta V=192(2q-1),\\
 \operatorname{tr}(H(J-\nabla^2V))&=
 [8(-5)(24-48q)-2(-192+384q)]/12=48(2q-1).
 \end{aligned}
$$
For the first line $\Delta V=-16(2q-1)$ on the sphere. For the second use $\sum_i x_i\partial_i^3 U=24-48q$, $\sum_i\partial_i^4U=-192+384q$ and Euler's identity on $\partial_i^3 U$. Thus the cross term is $960(2q-1)|x|^{-10}$. After division by 96 these computations give (44). Fourth-order shifts of the leading square, second-order shifts of the cross term, the squared correction and the stencil errors cost $O(|x|^{-12})$.

### 4.2 Floor cells, the derivative and its integral

Use the nonzero nonnegative real $f\in C_c^\infty$ of [I §8] supported in the sup ball of radius $1/8$ about $(1,0,0,0)$. Write $g(x)=-x\cdot\nabla f(x)$, $f_r(x)=f(x/r)$, $r=ad$, $z=y-\theta x$, and use the real bilinear forms
$$
 I(u,v)=\iint u(x)v(y)|z|^{-8}\,dx\,dy,\qquad
 J(u,v)=\iint u(x)v(y)q(z)|z|^{-10}\,dx\,dy .
$$
On this support $|z_0|\ge7/4$ and $1/4\le q(z)\le1$, so $I_f=I(f,f)$ and $J_f=J(f,f)$ are strictly positive. For $u,v\in\{f,g\}$ and $1\ll d\le R^{3/4}/4$,
$$
 \beta^2 Q(u_{ad},v_{ad})
 =\frac{L}{c_R^2}\,[I(u,v)+20d^{-2}J(u,v)]
 +O_f(d^{-4}+d^2 R^{-3/2}).
 \tag{45}
$$
The same formula follows with error $O_f(d^{-4}+(d/t)^4)$ from (33) alone for $t=\lfloor\beta^{1/40}\rfloor$, $d\le t/8$ and $N\ge16t^4$.

To prove it, change variables to $ad$ times the integration coordinates and first reflect the negative-time variable. In those coordinates the centered mesh has spacing $h=1/d$. Each gap between cell centers is $h$ times the **exact** integer gap. The factor $d^8$ from the Jacobians and field normalizations cancels the leading $d^{-8}$. Apply (34) uniformly since the contributing gaps have sup norm between $d$ and $3d$ eventually. For (33) one can take $s=\lfloor d/8\rfloor$. Each cell average of a smooth test is its value at the center plus $h^2\Delta/24$ applied there, with uniform $O(h^4)$ remainder. The product midpoint sum times $h^8$ equals its integral up to $O_f(h^4)$, by Poisson summation for smooth compactly supported integrands with a cutoff away from the singularity. Integrate both Laplacians by parts. They add $\Delta |z|^{-8}/12=4|z|^{-10}$, cancelling the $-4$ in (44). This proves (45) for the actual cell integrals. Rounding a continuum separation once in place of integrating the floor cells would change this argument.

Let $H_m(r)=l(r)^2 Q(f_r,f_r)$. Differentiate only the tests in this exact finite integral. Homogeneity gives $I(f,g)=0$, $J(f,g)=-J_f$ by differentiating the two continuum quadratics at unit dilation. Consequently at $d_0=\beta^{1/600}$,
$$
 \left.\frac{dH_m}{d\log r}\right|_{r=ad_0}
 =-\frac{40L J_f}{c_R^2 c_1^2}d_0^{-2}+o(d_0^{-2}),
 \qquad
 H_m(2ad_0)-H_m(ad_0)=-\frac{15L J_f}{c_R^2 c_1^2}d_0^{-2}+o(d_0^{-2}).
 \tag{46}
$$
The $-2lQ$ term is $O(\beta^{-1})$. Either formula contradicts (28) of [I] for every fixed $A<\infty,\eta>0$, since $d_0^{-2}=\beta^{-1/300}$ and on this octave $l\asymp\beta$. This refutation already follows from (33). It leaves the lower norm in (29) undecided.

On the other hand, for $d_0\le b'\le R^{3/4}/4$ the same calculation, with (45) applied separately to both test pairs, gives
$$
 \int_{ad_0}^{ab'}\left|\frac{dH_m}{d\log r}\right|\frac{dr}{r}
 \le C_f\left[d_0^{-2}+(b')^2 R^{-3/2}+\frac{\log\beta}{\beta}\right].
 \tag{47}
$$
This tends to zero through every $b'=o(\beta^{3/28})$. The shorter proof replaces the middle term by $(b'/t)^4$ through $b'=o(\beta^{1/40})$. In particular this is a total variation bound despite the failure of (28). It is still on shrinking physical supports.

## 5. A one-dimensional replacement for the remaining scales

This test uses exact ratios from a single Wilson measure at each level. In particular, it does not compare different volumes at a fixed physical coordinate. It separates a question about shape from a question about the location of the spectrum.

### 5.1 Which spectral moment is measured?

Use the normalized full transfer $T=K_{\rm tr}/\lambda_0$ on spatial side $2D$ as in [I §3, Rep 285–332,352–375]. The kernel includes half of each spatial action at each end and integrates the temporal links. For clarity, before the gauge projection the product of $e^{\beta\chi(x_e y_e^{-1})}$ is positive semidefinite by the tensor series of the real Hilbert–Schmidt inner product. It commutes with simultaneous spatial gauge rotations. Integrating time links applies the gauge projection, and the spatial factors sandwich the result. Strict kernel positivity on the compact space makes the largest eigenvalue simple by the absolute-value Rayleigh argument. Thus $0\le T\le1$ and $\operatorname{Tr}T^N<\infty$. These are finite-volume facts.

Let $B_{\mathbf z}$ be the one-step insertion of $C_{(0,\mathbf z)}-\mathbb E_{\rm per}C_0$ with the same normalization. It is self-adjoint by reversing the time links and exchanging endpoints. Include the periodic mean here. With eigenvalues $r_p\in[0,1]$,
$$
 c(j)=\frac{\sum_{p,q}|(B_0)_{pq}|^2 r_p^{j-1} r_q^{2D-j-1}}
                  {\operatorname{Tr}T^{2D}}\qquad(2\le j\le 2D-2).
 \tag{48}
$$
This follows by expanding the two unoccupied arcs of the trace. Terms with zero eigenvalues vanish. One nonzero value in the proved range forces strict positivity throughout this interval. Define the real interpolation by the same sum with real exponents and only positive eigenvalues. Hölder between adjacent integer times proves finiteness and log convexity. It is symmetric around $D$ and decreasing up to $D$. Joint diagonalization of the commuting spatial translations and $T$ inserts phases of modulus one in (48) at displacement $\mathbf z$. Use a complex basis of each positive eigenspace. In particular $|c(j,\mathbf z)|\le c(j)$ and $c(j)-\operatorname{Re}c(j,e_i)$ is convex in $j$, since its spectral weights contain $1-\cos p_i\ge0$ with lattice momentum $p_i$.

Set $Z(j)=\log(c(j)/c(2j))$ and
$$
 \mathcal R(j)=\log\frac{c(j)^2c(4j)}{c(2j)^3}=2Z(j)-Z(2j)
 \quad(4j\le D).
 \tag{49}
$$
Under the probability weights of (48) at $j$, this is $\log(\mathbb E_j X^3/(\mathbb E_j X)^3)$ with $X=(r_p/r_q)^j$. It is nonnegative by Jensen. Both the source amplitude and any common exponential damping cancel. Therefore the curvature by itself cannot settle the absolute mass scale. The finite circle will allow an exact last condition.

### 5.2 An explicit test and the part already paid

Choose a fixed integer $q_*>0$ so $r_*=\ell\,2^{-q_*}<L_*/8$. Let $j_0$ be the first $M2^p$, $p\ge0$, at least $\beta^{1/600}$, and $j_i=2^i j_0$ until $j_n=J=M2^{m-q_*}$. Continue this sequence through $D$ when needed. Define
$$
 L_i=l(a j_i),\quad P_i=8\log2+2\log(L_{i+1}/L_i),\quad
 E_i=\mathcal R(j_i)-(2P_i-P_{i+1})\quad (0\le i\le n-2).
$$
The $L_i$ here are scalar logarithms, unrelated to the projection coefficient $L$. Two finite-law bounds suffice along any one infinite sequence of levels, with constants independent of the levels:
$$
 \begin{aligned}
 &\sum_{i=0}^{n-2}|E_i|\le C_{\rm shape},\\
 &\sum_{k=0}^{b'-1}2^{-k-1}\mathcal R(2^k J/2)
     +2^{-b'-1}\log\frac{c(D/2)c(3D/2)}{c(D)^2}\le C_{\rm end},
 \quad b'=\log_2(D/J)=K(m)+q_* .
 \end{aligned}
 \tag{50}
$$
In the second line $2^{b'}J/2=D/2$. Its left side is exactly $Z(J/2)$ by (49) and periodic symmetry. Thus one may instead test just the **ratio** at $J/2,J$. There is no lower amplitude postulate there. This last bound is substantive even for a very small signal. The first line tests the variation of the shape and is stronger than an endpoint comparison. In particular one sufficient local estimate on the unpaid ultraviolet-to-physical interval is $|E_i|\le C L_i^{-1-\eta}$ with fixed $\eta>0$. Its sum is bounded by comparison with an integral on the arithmetic progression of logarithms.

**Proof of the consequence.** Let $D_i=Z(j_i)-P_i$. Then $2D_i=D_{i+1}+E_i$. Backward substitution gives
$$
 D_i=2^{-(n-1-i)}D_{n-1}
       +\sum_{k=i}^{n-2}2^{-(k-i+1)}E_k,\qquad
 \sum_{i=0}^{n-1}|D_i|\le2(C_{\rm end}+8\log2)+C_{\rm shape}.
 \tag{51}
$$
The bound uses $0<P_{n-1}<8\log2$. Also $D_i$ is the drop of $\log[j_i^8 L_i^2 c(j_i)]$ in one step. At the first point $j_0^8 L_0^2 c(j_0)\to L/c_1^2$ by (33), (44), (31). Exponentiating (51) proves two-sided constants for every sampled point. Monotonicity of $c$ fills each interval of ratio two, while $L_i/L_{i+1}$ is uniformly bounded. In particular for some $0<c_-<c_+<\infty$, uniformly for all large levels,
$$
 \frac{c_-}{(aj)^8 l(aj)^2}\le
 \mathcal C(j,0):=\frac{c(j)}{c_R^2 a^8}
 \le \frac{c_+}{(aj)^8 l(aj)^2},
 \qquad j_0\le j\le J .
 \tag{52}
$$
For $J\le j\le D$ the upper estimate persists with the value at $J$. The upper side alone follows with a bound on $\sum(E_i)_-$ alone, since $Z(J/2)\ge0$. For the lower side it suffices to bound $\sum(E_i)_+$ and the second line. Thus a large unknown terminal ratio cannot spoil the upper argument.

**Actual progress on (50).** Uniformly while $4j_i\le B'\le\delta R^{3/4}$ for sufficiently small fixed $\delta>0$, (34), (44) give
$$
 \log c(j)=\log L-2\log\beta-8\log j+O(j^{-2}+j^2 R^{-3/2})
$$
at the three arguments. The errors are small enough for the log by reducing $\delta$ once. Since $P_i=8\log 2+O(\beta^{-1})$ there, summing the geometric series in both directions gives
$$
 \sum_{4j_i\le B'} |E_i|
 \le C\big(j_0^{-2}+(B')^2 R^{-3/2}+\beta^{-1}\log\beta\big).
 \tag{53}
$$
This pays a bounded part of the first line in (50), vanishing for $B'=o(\beta^{3/28})$. There are still order $m$ doublings. Merely bounding each by a constant would give no uniform conclusion. No bound for the terminal ratio on (31) was obtained. Positivity and convexity alone give the lower sign in (49), which does not give either missing upper bound.

One further unconditional consequence quantifies the limit of the extension. For $j\to\infty$, $j=o(\beta^{3/28})$, (34) and (44) imply that the signed difference $Y=j\log(r_q/r_p)$ under (48) converges in law to the density $y^7e^{-y}/7!$ on $y>0$. Indeed at mesh arguments $u=k/j$ its Laplace transform is $c(j+k)/c(j)$, tending to $(1+u)^{-8}$ along any mesh approximation to fixed $u>-1$. Convex interpolation gives the upper bound between adjacent mesh points. For a lower bound interpolate the left mesh point between $u$ and a fixed earlier mesh approximation, whose coefficient tends to zero. Bounds on either side of zero give tightness and allow passage to the transform on a smaller interval. Uniqueness follows by analytic continuation and Fourier uniqueness. Hence for every fixed $\eta>0$ there is a positive $p_\eta$ with
$$
 c(k)\ge p_\eta c(j)\exp[-\eta(k-j)/j],\qquad j\le k\le D
$$
eventually, by restricting to $0<Y<\eta$. This is a lower bound on the true row out to physical times. At $ak$ fixed it is too small even after the factor $a^{-8}$. The $j$-dependent spectral tilt must be advanced as well.

## 6. The physical transfer behind the periodic experiment

### 6.1 Exact reflected vectors and the sign of energy

Write $\mathcal C(j,\mathbf z)=c(j,\mathbf z)/(c_R^2 a^8)$. For a continuous bounded positive-time slab insertion $F$ supported in steps $[0,w]$, $w<D$, let $B_F$ be its path integral with the spatial half actions at the endpoints, divided by $\lambda_0^w$. Earlier empty steps are included. Put
$$
 \mathcal V_F=B_F T^{D-w}/\sqrt{\operatorname{Tr}T^{2D}},\qquad
 \Omega_{\rm tr}=T^D/\sqrt{\operatorname{Tr}T^{2D}} .
 \tag{54}
$$
Use Hilbert–Schmidt inner product, conjugate-linear in the first variable. Extra empty steps to the right do not change this vector. Gluing the two half paths by Fubini and reversing one of them gives
$\langle\mathcal V_F,\mathcal V_G\rangle=\mathbb E_{\rm per}[\Theta F\,G]$.
Indeed their kernels integrate the two halves with the same two boundary configurations. The two square roots of each boundary weight multiply to its full weight. This extends the opposite-cut kernel formula [Rep 285–332,352–375,383–388] to occupied slabs. In particular $\|\mathcal V_F\|\le\|F\|_\infty$ and centering is subtraction of $\mathbb E_{\rm per}F\,\Omega_{\rm tr}$. The transfer acts on spatial configurations. Spatial translation acts by unitary conjugation on these kernels and leaves $\Omega_{\rm tr}$ fixed.

For an insertion shifted $j$ steps to the right, $w+j<D$, the coefficient $(p,q)$ in (54) is multiplied by $(r_p/r_q)^j$. Columns with $r_q=0$ vanish, and so do rows with $r_p=0$ when the left margin contains a free step. Assume this margin below. Define the signed physical energy $E=(\log r_q-\log r_p)/a$ on the remaining matrix units. Its nonnegative part $E_+=\max(0,E)$ defines a common contraction semigroup. It fixes the trace vector. For the centered **one-cell** insertion with time base $n\ge1$,
$$
 v_n=\frac{T^n B_0 T^{D-n-1}}{c_Ra^4\sqrt{\operatorname{Tr}T^{2D}}},\quad
 \langle v_n,U(\mathbf z)v_k\rangle=\mathcal C(n+k+1,\mathbf z).
 \tag{55}
$$
Here $U(\mathbf z)$ denotes translation by $a\mathbf z$. In particular the reflected argument is $2n+1$ although the free arc between the occupied cells is $2n$. For a slice multiplier at $n$ it would be $2n$. Formula (55) uses the periodic mean and no vacuum replacement.

For a family of fixed physical slabs of width $w=O(1/a)$, let $P_a=\max(1,\|F\|_\infty)$ grow at most polynomially in $1/a$, and assume bounded reflected norms. Set $J'=\lfloor D/2\rfloor$, $S=2aJ'$, $\Lambda_a=(2\log P_a+4\log(1/a))/S$. Then $\Lambda_a\to0$ by $K(m)\ge m$. The translate at $J'$ has norm at most $P_a$, so $\int e^{-SE}\,d\mu_F\le P_a^2$ for the spectral measure of (54). For $0\le t=ja\le T_0$ and $a$ small,
$$
 \|\mathcal V_{\tau_tF}-e^{-t E_+}\mathcal V_F\|^2
 \le(e^{T_0\Lambda_a}-1)^2\|\mathcal V_F\|^2+
 P_a^2 e^{-(S-2T_0)\Lambda_a}=o(1).
 \tag{56}
$$
Split at $-\Lambda_a$ and 0. On the far negative part use $(e^{t|E|}-1)^2\le e^{2t|E|}$. For the single step set $T_0=a$ in the bound itself. The norm error is $O(a\Lambda_a+a^2 e^{a\Lambda_a})=o(a)$. Thus physical matching with a common positive generator holds on bounded intervals for the actual periodic vectors. This does not identify the trace vector with the unique vacuum of a continuum theory.

If an earlier translate by $s_a\ge s_0>0$ has squared norm at most $M_0$, then $\int e^{2s_a E}\,d\mu_F\le M_0$ (indeed equality to the earlier norm squared when the margin remains positive). Positive tails are bounded by $M_0 e^{-2s_0 L'}$ beyond $L'>0$. Clipping leaves the negative part as zero energy. Thus $\|(1-e^{-aE_+})\mathcal V_F\|^2\le a^2 M_0/(e s_0)^2$ by maximizing $x^2 e^{-2s_0x}$. These bounds give zero-time continuity and tight physical energies without a time-zero ordinary norm.

### 6.2 What coldness adds

If (32) holds, apply [Mi 887–907,922–934] successively at this one coupling, with $\kappa=32/5$. Since $\kappa/80=2/25$,
$$
 A_\beta(D)\le\kappa^{-1}(2/25)^{D/B},\quad
 \epsilon_D=\operatorname{Tr}T^D-1\le2\kappa^{-1}(2/25)^{D/B},\quad
 \|T(1-\Pi)\|\le e^{-\log(25/2)/B}.
 \tag{57}
$$
Here $\Pi=|\Omega\rangle\langle\Omega|$ is the simple top projection. Indeed $e^{A_\beta(D)}=(\operatorname{Tr}T^D)^2/\operatorname{Tr}T^{2D}\ge\operatorname{Tr}T^D$. Each excited $r_p^D$ is bounded by $\epsilon_D$, and $2/\kappa<1$. This sharpens [I (5)] on these tori.

For an occupied slab with unused arc at least $D$, kernel domination gives $\|B_F\|\le\|F\|_\infty$. Replacing the trace by $\langle\Omega,B_F\Omega\rangle$ costs at most $2\epsilon_D\|F\|_\infty$ by trace norm and normalization, hence at most $6\epsilon_D\|F\|_\infty\|G\|_\infty$ on connected products [I (6)]. This goes to zero faster than any power of $a$ for fixed polynomial costs. So all Gram matrices of the centered fixed slabs and their fixed translates match the spatial-slice vacuum vectors $(1-\Pi)B_F\Omega$ in the limit. For (55) the vacuum vector is $T^n(1-\Pi)B_0\Omega/(c_Ra^4)$. This gives a full transfer lower energy **conditional** on (32), with physical units $m_0=\log(25/2)/\ell$. No winding-line state is used.

## 7. From one axis to a fixed smooth spacetime test

This is where a time-axis floor alone could fail. The next estimate rules out transverse escape under an earlier axis upper bound and the second reflection available under (32).

### 7.1 Second differences in the actual periodic norm

**Theorem 2.** Assume (32) along (31). At a positive integer separation $t\ge64$ with $t=O(1/a)$, let $H=\lfloor t/16\rfloor$, $M_t=\mathcal C(\lfloor t/4\rfloor,0)$ and
$$
 \epsilon=\frac{18}{5}\left(\frac{8}{c_R a^4}\right)^2
   \sqrt{\frac{2}{19}(19/160)^{2^{K(m)}}}.
$$
For every spatial coordinate $j$ and all sufficiently large levels,
$$
 0\le 2[\mathcal C(t,0)-\operatorname{Re}\mathcal C(t,e_j)]
 \le \frac{8M_t}{H^2}+\frac{\epsilon}{2}(H^2+1).
 \tag{58}
$$
In particular at $t=2n+1$ this is exactly $\|(I-U(e_j))v_n\|^2$ in (55).

**Proof.** Work in the plane of time and coordinate $j$, and suppress the other two coordinates. Let $S$ exchange the displayed time and space coordinates and put $v=(1,-1)$. For real centered normalized cube fields $Y_p=(C_p-\mathbb EC_0)/(c_Ra^4)$ at the sites used below, the source gives
$$
 \sum_{p,q}\alpha_p\alpha_q\mathcal C(q-Sp)\ge-\epsilon
 \qquad\text{when }\sum_p|\alpha_p|\le4.
 \tag{59}
$$
In this section $\mathcal C((u,x))$ means the rescaled covariance at lattice separation $(u,x)$. To verify (59), [DM 322–330,396–428] bounds the reflected expectation from below by the source loss times minus the squared sup norm. For an eventual or subsequential cold bound use the single-level [DM 250–256] with $n=D/2$, [DB 2169] and (57). Indeed $(5/32)(2/25)^u\le(2/19)(19/160)^u$ for $u=2^{K(m)}\ge1$. This avoids silently strengthening eventual coldness to the full source schedule. Each $Y_p$ costs at most $2/(c_Ra^4)$. All bases below have time ahead of space by at least two even after the indicated shifts. All links of their cubes satisfy [Cross 3328–3330]. Add a common translation along $(1,1)$ to put them inside the positive corner of side $O(t+1)<D/2$ [Cross 2380–2382]. This translation is fixed by $S$. The corner radius bound of [DM] is exactly $D/2$. Exchanging cube coordinates carries the field to the exchanged cube by [A 896ff], including inversion of an orientation since $\chi(U^{-1})=\chi(U)$. Coordinate permutation allows any $j$. The accelerated decay of $\epsilon$ beats any fixed power of $1/a$.

Use $\Delta^2 b(l)=b(l+1)-2b(l)+b(l-1)$ and $\Delta^4=(\Delta^2)^2$. Let $A(l)=\mathcal C(l,-l)$. At a point $p$ with $p_0-p_j=l$, apply (59) to $Y_{p+v}-2Y_p+Y_{p-v}$. Since $Sv=-v$, this gives $\Delta^4 A(l)\ge-\epsilon$. For $l$ within $H+2$ of $t/2$, $|A(l)|\le M_t$ by (48). All stencils invoked are within the specified margins.

If $B=\Delta^2 A$ then $B(l+h)+\epsilon h^2/2$ is convex in integer $h$ on the needed interval. Average with the symmetric weights $(H-|h|)/H^2$ for $|h|<H$. They sum to one. The weighted mean of $B(l+h)$ telescopes to $[A(l+H)-2A(l)+A(l-H)]/H^2$. Therefore at either nearest integer to $t/2$,
$$
 B(l)\le 4M_t/H^2+\epsilon H^2/2 .
$$
Choose $k=\lfloor(t-2)/2\rfloor$, $p=(k,0)$ and $q=(t-1,k+1)$. Then $q-Sp=(t,0)-v$. Apply (59) to $(Y_{p+v}-Y_p)\pm(Y_{q+v}-Y_q)$. The diagonal entries are $B(k+1), B(t-k-1)$ and the cross entry is $\Delta_v^2\mathcal C(t,0)$. Thus
$$
 |\Delta_v^2\mathcal C(t,0)|\le 4M_t/H^2+\epsilon(H^2+1)/2 .
$$
For the temporal difference $\Delta_0^2\mathcal C(t,0)$ the fourth difference is nonnegative by (48), so the same triangular bound gives at most $4M_t/H^2$. Subtract the diagonal difference from the temporal one. By spatial sign symmetry this equals the sum of $\mathcal C(s,0)-\mathcal C(s,e_j)$ at $s=t\pm1$. By the convexity in §5.1 that sum is at least twice its middle value. This proves (58). $\square$

Consequently if $ta\ge\tau>0$ and $M_t\le M_0$ uniformly on a fixed strip, one may use, for example,
$$
 G_j^2=8192 M_0/\tau^2+1,\qquad
 \|(I-U(e_j))v_n\|\le aG_j .
 \tag{60}
$$
Here $H\ge t/32$ and the error in (58) is eventually at most $a^2$. In momentum coordinates $p_j\in[-\pi/a,\pi/a]$ the same estimate gives $\int p_j^2\,d\nu_n\le\pi^2G_j^2/4$ by $1-\cos(ap_j)\ge2a^2p_j^2/\pi^2$. These are **unnormalized** measures. A floor on their mass is still needed. On the earlier shrinking window there is also a direct check independent of coldness. By (34), (44) the ratio $1-c(t,e_j)/c(t,0)$ is $O(t^{-2}+t^2 R^{-3/2})$ for $1\ll t=o(R^{3/4})$. This is $O(t^{-2})$ for $t\le R^{3/8}$. At fixed physical $ta$ this calculation no longer applies.

### 7.2 A genuine fixed bump, including time smearing

For nonnegative weights $h_a(\mathbf z)$ of sum one and $\|v_n\|\ge\sqrt{c_0}$ the proposed telescoping bound is correct:
$$
 \left\|\sum_{\mathbf z} h_a(\mathbf z) U(\mathbf z)v_n\right\|
 \ge \sqrt{c_0}-\sum_{j=1}^3 G_j\sum_{\mathbf z}h_a(\mathbf z)|a z_j|.
 \tag{61}
$$
Write $U(\mathbf z)-I$ as a telescoping sum of unit steps. The inverse step has the same norm difference, translations commute, and unitary factors preserve norms. Apply the reverse triangle inequality using the common reference vector. Use representatives near the origin. In particular no positivity of the covariance at all transverse separations is presumed.

Time smearing also requires a common reference. In (55) the exact squared distance of two neighboring vectors is
$$
 \|v_{n+1}-v_n\|^2=\Delta_0^2\mathcal C(2n+2,0)\le4 M_{2n+2}/\lfloor(2n+2)/16\rfloor^2 .
 \tag{62}
$$
Thus the same $G_0$ as in (60) suffices on a compact positive strip with the earlier bound, with a slightly smaller $\tau$ to allow rounding. This time estimate uses only the first reflection.

For specificity assume (50), (32) and (31). Choose $s_*=r_*/4$, $n_*=\lfloor s_*/a\rfloor$. By (52), $\|v_{n_*}\|^2\ge c_0>0$ eventually. In a fixed neighborhood of this time take all four $G_j$ as in (60) using the earlier upper bound (52). Fix a nonnegative smooth test $f$ of integral one in a small rectangle around $(s_*,\mathbf0)$ of coordinate radii $b_j>0$ with $\sum_{j=0}^3 G_j b_j<\sqrt{c_0}/4$. Keep the rectangle inside the strip. Its cell **integrals** $w(n,\mathbf z)$ sum to one. For every occupied cell the distances from the reference base in physical coordinates are bounded by $b_j+2a$. By (61)–(62) and the triangle inequality,
$$
 Q(f,f)^{1/2}=\Big\|\sum_{n,\mathbf z}w(n,\mathbf z)U(\mathbf z)v_n\Big\|
 \ge\sqrt{c_0}-\sum_{j=0}^3 G_j(b_j+2a)\ge\sqrt{c_0}/2 .
 \tag{63}
$$
The single $f$ works at every sufficiently large level. Choosing it first and shrinking it with the cutoff would not establish (63). This is a conditional fixed local excitation. The specific extra inputs to the telescoping argument are (59) and an earlier axis bound. The source supplies (59) under coldness. Equation (52) at a fixed physical argument remains unpaid.

## 8. What can be reconstructed, and in which Hilbert space?

### 8.1 Compactness and isotropy of the scalar pair under (32), (50)

On every strip $0<\tau\le at\le T_0$, (52), (48) control $\mathcal C(t,\mathbf z)$ uniformly. Formula (55) splits $t=n+k+1$ with $n,k$ as near as possible. Apply (60) or (62) to one vector and Cauchy–Schwarz to the other. Changing **any** one coordinate by one lattice unit changes the kernel by at most $C_{\tau,T_0} a$, uniformly in the other spatial coordinates. Use signed permutations to cover compact subsets of $\mathbb R^4\setminus\{0\}$ by such strips. Interpolate multilinearly. The floor construction and the difference of two independent floor indices differ from this interpolation by $O(a)$ on these compacts. Arzelà–Ascoli and diagonal extraction now give a continuous separation kernel $G(x)$, locally uniformly off zero. This supplies the spatial compactness that is missing from a lower bound at one axial site.

The bound in (52) and domination by the longest coordinate give $|G(x)|\le C(1+|x|^{-8})$. Signed permutations survive. For any finite set of positive-time points and real coefficients, (54) gives the first mirror in the limit. For any finite set strictly on the forward side of the exchange mirror one may round to lattice sites, translate along the mirror into the positive corner, and apply [DM] as in (59) with the actual sum of absolute coefficients. Every reflected pair stays off zero and the loss goes to zero. Assign any value at zero. These are exactly the six clauses [RO 181–220]. By [RO 1397–1402] the separation function is $O(4)$ invariant. This argument only uses the eighth-power **upper** envelope for isotropy. The lower half of (52) supplies nonvanishing. It is unnecessary to postulate the exact angular short-distance coefficient of a continuum kernel for this deduction.

### 8.2 Direct positive-energy reconstruction at order two

The following describes the scalar states, including spatial translations, beyond the one-orbit Laplace transform. It also explains the role of the mass units. Assume (31), (32), (50). In the finite spatial vacuum representation take the spectral measure of
$$
 b=(1-\Pi) B_0\Omega/(c_R a^4)
$$
for $E=-a^{-1}\log T$ and the commuting spatial translations with momenta $\mathbf p\in[-\pi/a,\pi/a)^3$ (choose the Fourier sign of $U$ accordingly). Omit the null space of $T$, invisible at strictly positive lags. Call this measure $\nu_a$. At $t>1$ in lattice units the kernel is, up to the trace error of §6.2,
$$
 \mathcal C(t,\mathbf z)=\int e^{-a(t-1)E+i a\mathbf p\cdot\mathbf z}\,d\nu_a
       +O(a^{-8}\epsilon_D).
 \tag{64}
$$
Use this on fixed compact positive time strips. The vacuum replacement is legitimate there since the unused arc exceeds $D$. All energies in (64) are at least $m_0$. For every $s>0$ the measures $e^{-sE}\nu_a$ have bounded mass by an earlier mesh value of (64). Their energy tails vanish uniformly by the bound at $s/2$. The momentum bound following (60) passes to the vacuum version since even $a^{-10}\epsilon_D\to0$. Take an odd mesh time with free time between $s/2$ and $s$ and use positivity for the further damping. This proves tightness in all four spectral coordinates.

Extract on the same subsequence, refining it at the times $1/k$, $k\ge1$. The limits are compatible by multiplication by the extra bounded continuous exponential. Thus there is a positive locally finite $\nu$ with
$$
 G(s,\mathbf x)=\int e^{-sE+i\mathbf p\cdot\mathbf x}\,d\nu(E,\mathbf p),\qquad
 s>0,\qquad \operatorname{supp}\nu\subset\{E\ge m_0\}.
 \tag{65}
$$
Pass to the limit first on compact energy and momentum sets, then use the uniform tails for the rounded times and positions. By (52), $\nu\{E\le L'\}\le eG(1/L',0)\le C(1+(L')^8)$ for $L'\ge1$. Thus $\nu$ defines a tempered distribution. Equation (63) makes it nonzero.

For completeness, rotational symmetry upgrades this to the relativistic spectrum condition. On $s>0$ the first spatial moment with exponential damping is finite by the second-moment estimate, and all energy moments there are finite. Differentiation of $G$ gives $(x_j\partial_s-s\partial_{x_j})G=0$. Insert (65). For the vector field $V_j=p_j\partial_E+E\partial_{p_j}$ this says $\int V_j(e^{-sE+i\mathbf p\cdot\mathbf x})\,d\nu=0$ (up to a constant factor). Extend to complex $s$ in the right half-plane by analytic uniqueness. For fixed real damping this sets the Fourier transform of the damped distribution $\varphi\mapsto\int V_j\varphi\,d\nu$ to zero, including the derivative of the damping. Hence the distribution vanishes. Apply it to the pullback of a compactly supported test under the flow of $V_j$ to get invariance under every real boost. Spatial rotations follow by Fourier uniqueness. A spacelike or null nonzero point could be boosted to energy below $m_0>0$, and a timelike point could be brought to rest. Consequently
$$
 \operatorname{supp}\nu\subset\{E>0,\quad E^2-|\mathbf p|^2\ge m_0^2\}.
$$
In particular the Fourier transform in real time defines a positive-energy scalar Wightman **two-point distribution**. Its commutator difference vanishes at spacelike separation as a distribution. To see this explicitly, in the coordinates $u=E^2-|\mathbf p|^2,\mathbf p$, the boost equations give $\int E\partial_{p_j}\varphi\,d\nu=0$. A distribution constant in the three momentum coordinates is a product with Lebesgue measure (test first with derivatives of compactly supported primitives of zero-integral functions in one variable, then iterate). Thus $d\nu=d\sigma(u)\,d^3p/(2\sqrt{u+|\mathbf p|^2})$ for a positive mass measure, absorbing constants. The antisymmetric transform on each shell is the Klein–Gordon sine propagator with point-supported initial velocity, supported in the light cone by finite propagation speed. Test integration over $\sigma$ is justified by the polynomial bound above.

For a smooth positive-time test the Hilbert vector is the function
$$
 \psi_f(E,\mathbf p)=\int f(s,\mathbf x)e^{-sE+i\mathbf p\cdot\mathbf x}\,ds\,d^3x
$$
in $L^2(\nu)$. Its Gram form is exactly the limiting centered reflected pair. The closure of their span is the scalar subspace. Damping and spatial shifts act there in physical units. The estimates also imply a relative $O(a)$ one-step defect for the surviving smeared vector, by (62) and (63). There is a separate invariant unit vector from constants. The lower bound in (57) excludes any extra zero-energy component in these centered limits. The exact bottom of the scalar support is not computed.

This construction carries the actual limiting two-point data under the stated finite-law inputs. It does not identify products of fields or the domain of a local field operator on the full OS space. Higher truncated correlations cannot be chosen from the two-point measure. In particular this argument does not replace the Wilson law by a Gaussian field.

## 9. The conditional expectations needed for more than two points

The local replacement in §3 gives a second result for the Wilson programme. Let $\mathcal E_r(x)$ be the sigma algebra of links whose base is at torus sup distance greater than $r$ from $x$, and write
$$
 A_r(x)=\mathbb E[C_x-\mathbb EC_x\mid\mathcal E_r(x)],\qquad
 \bar A_r(x)=r^{-1}\sum_{i=0}^{r-1} A_{r+i}(x).
$$
These are the ball and annulus operations of [An 371–372,491–508,921–931]. Their denominators are the strictly positive Wilson partition integrals at the specified exterior. They integrate all interior links, including the plaquettes meeting the boundary.

**Theorem 3.** Under the size and coupling assumptions of Theorem 1, for each fixed integer $p\ge2$ there is an $R_p$ such that at $R\ge R_p$ and $1\le r\le R^{3/4}/\log R$,
$$
 \|\beta A_r(x)\|_p+\|\beta\bar A_r(x)\|_p\le C p\,r^{-4}.
 \tag{66}
$$
Here $C$ is absolute and the threshold may depend on $p$. For $p=2$ and large $r$ in this range one also has $\|\beta\bar A_r(x)\|_2\ge c r^{-4}$ with absolute $c>0$. This is a sharp power for the annular mean in the proved range.

**Proof.** In (35) use order $p$ of [Ex 527–535] in place of order two. The cut condition becomes $16p TJ^2\le\beta$, eventually true for each fixed $p$. The normalized $2p$-moment bound on each scaled cut reading is $(2e^{50}(2e^2)^p p!)^{1/(2p)}\le C\sqrt p$. Changing frame uses fixed higher plaquette moments, so (35) holds in $L^{2p}$ with constant $C_p$. For $u=\|X_i(w_k)\|_{2p}$ apply (39) to $X_i(w_k)^{2p-1}$. By (40) and Hölder,
$$
 u^{2p}\le C_p\rho u^{2p-1}+
 (2p-1)(C k^{-4}+C_p\xi_k)u^{2p-2}.
$$
The leading $C$ is absolute because the projection has norm one and $\|w_k\|_2\le8 k^{-2}$ in counting measure. For $k\le 2R^{3/4}/\log R$, $\rho k^2=o(1)$ and $\xi_k k^4=o(1)$ uniformly. Increasing $R_p$ absorbs both $p$-dependent errors. Thus $\|X(w_k)\|_{2p}\le C\sqrt p\, k^{-2}$, also in the local frame since $C_p\lambda R k^3=o(1)$.

Now use the exterior identity (43) with $L^p$ errors. The same steps use $L^{2p}$ for the smooth leg, chart change and (39) error, giving $C_p\lambda(1+\log h)$. For $r$ large choose $r/64<h\le r/32$ dyadic. Every local chart around every face of $C_x$ fits inside the $r$ ball, so we may test (43) against all bounded $\mathcal E_r(x)$ variables. Conditional expectation is a contraction in $L^p$. The smoothed centered square costs $Cp h^{-4}$ and the local error, after multiplication by $h^4$, is $O_p(\lambda R^3(1+\log R))=o(1)$. The remaining Pauli defect costs $O_p(\beta^{-1})$ before multiplication by $h^4$. Sum the faces. Bounded radii follow directly from [Gd 3100–3105] with the $p$th root bounded by $Cp$. Average the result up to $2r$.

For the lower estimate take a second cube at distance $8r$ on the time axis. For each pair of radii in $[r,2r)$ the two interiors have no common plaquette in the action. Conditional on their joint exterior the interior integrations therefore factor, with the separate ball kernels as marginals. The other ball's links do not occur in the conditional mean at the first. Hence the covariance of the two annular means is exactly $c(8r)$. Cauchy–Schwarz, translation invariance and (34), (44) give the lower estimate. $\square$

**A direct finite-volume consequence.** For $k\ge2$ fixed cube insertions choose each radius at most one eighth of its nearest-neighbor lattice distance and at most $R^{3/4}/\log R$. Use radius zero to denote the unaveraged centered field at very close sites. Whenever the positive-radius interiors avoid the other insertions and one another's action plaquettes, the same conditioning identity and Hölder bound the absolute centered product expectation by
$$
 (C k/\beta)^k\prod_i \max(1,r_i)^{-4}
 \tag{67}
$$
with an adjusted constant. This gives actual simultaneous separated-order bounds on this range. Even on physical shells one may use the capped radii. The resulting factor $a^{-4}r_i^{-4}$ per insertion still diverges at the cap. Equation (66) leaves the larger radii in [I (4)] unpaid.

## 10. A separated Wilson fourth cumulant at the same scales

The same local argument supplies an interaction test on the same cube field and schedule. The local normalization is essential. For comparison [Four 426–440, Q4 311ff,450ff] give the cycle expression with a different error on the power window and a same-site floor. Here the sites are genuinely separated on the observation scale.

Fix four sites $z_i$ with pair distances between $d$ and $A d$ in sup norm, $A$ fixed, $d$ sufficiently large, $d\le R^{3/4}$. Let $\mathcal H$ be the three unoriented four-cycles on the four labeled vertices. Write $p_i$ for a two-face of cube $z_i$ and $P_{ij}=P_{p_i p_j}$ in lattice coordinates. Then
$$
 \beta^4\operatorname{cum}_4(C_{z_1},C_{z_2},C_{z_3},C_{z_4})
 =\frac{3}{48^4}\sum_{p_1,p_2,p_3,p_4}\ \sum_{\gamma\in\mathcal H}
 \prod_{ij\in\gamma} P_{ij}
 +O_A(\rho d^{-14}),\qquad \rho=R^{-3/2}.
 \tag{68}
$$
Take a common chart at the first cube. The condition $Ad\le R/2-2$ holds for all sufficiently large $R$ depending on $A$. The proof of (41) at each fixed even moment through order eight, as in §9, gives $C_p h^{-2}$ on the entire $h\le R^{3/4}$ window if one just keeps $C_p$. For products of up to eight components, apply (39) to the first slot after subtracting its large average. For $b$ slots, the undifferentiated error is $O(\rho h^{-2(b-1)})$ by Hölder. In (40) each error, including replacement of $P(w_h-w_R)$ by $Pw_h$, is $O(\rho h^{-2})$ times the product of the other $b-2$ norms. The main contractions are $O(h^{-4})$. Induction for even $b$ gives the pairing sum with error $O_b(\rho h^{-2b+2})$. The required Hölder exponents are at most eight for the legs. The error variables in (39)–(40) have every fixed moment.

For any subset of up to four distinct boxes, successively apply the exterior identity (43) to each centered point square. Every earlier replacement stays local to its own box, so it remains an admissible exterior factor for the next replacement. The centered smooth squares cost $O(h^{-4})$ in $L^4$. Each local error, chart change of the square, and Pauli remainder costs $O(\rho h^{-2})$ there. Thus for a product of $b'$ centered squares the total cost is $O(\rho h^{-4b'+2})$. Apply this to the fourth moment and the three products of second moments. In the pairing expansion all disconnected graphs cancel. At a vertex there are two legs of the same color, and the only connected graphs are the four-cycles. Each unoriented cycle has $2^4$ assignments of legs, three common colors and four factors $2P_{ij}$. Internal pairings cancel before the projection on disjoint supports is used. The four factors $1/4$ from the Pauli identity and four cube factors $-1/48$ give exactly (68).

For four distinct collinear times with scaled spacings bounded above and below, the leading matrix entry between planes is diagonal by §4, equal to $\pm1/(\pi^2|z_i-z_j|^4)$ with sign fixed by the plane. The sign drops out of a cycle. There are six planes and four offsets per vertex. For $z_i/d\to t_i e_0$, $d\to\infty$, $d=o(R^{3/4})$,
$$
 \beta^4 d^{16}\operatorname{cum}_4(C_{z_i}:1\le i\le4)
 \longrightarrow \frac1{1152\pi^8}\sum_{\gamma\in\mathcal H}
               \prod_{ij\in\gamma}|t_i-t_j|^{-4}>0 .
 \tag{69}
$$
For general directions the limit is the continuous angular contraction obtained from $-b_0\mathcal B(H)$ in §4. Convergence is uniform on compact separated scaled configurations. In particular one can take four fixed nonnegative smooth bumps $f_i$ of positive integrals in small disjoint neighborhoods of $e_0,2e_0,3e_0,4e_0$ on which the angular contraction is strictly positive. Let $U_m(r)$ be the fourth cumulant of the **four actual** $\Phi((f_i)_r)$, with the unweighted dilations of §4. The four Jacobians and denominator $c_R^4a^{16}$ give
$$
 \beta^4 U_m(ad)=u_f+O_f(d^{-1}+\rho d^2),\qquad u_f>0 .
 \tag{70}
$$
Here $u_f$ is the integral of that angular contraction against the four tests divided by $c_R^4$. For the rate use the entry expansion with bounded center shifts and the cell error $O(1/d)$ in scaled coordinates. Multilinearity of the cumulant and Fubini apply at each finite level. These are separated tests of exactly the kind in [M 1130–1147,1174ff]. On the moving window the actual unweighted value tends to zero. A nonzero point cumulant or a moving floor cannot be inserted as the fixed quadruple in [Three 535–537].

An amplitude-independent continuation test is now available. On the dyadic sequence in §5 use
$$
 V_i=\frac{U_m(a j_i)}{[j_i^8 c(j_i)]^2}.
$$
The denominator is strictly positive. Equations (34), (44), (70) give $V_0\to u_f/L^2$ and
$$
 \sum_{j_{i+1}\le B'}|V_{i+1}-V_i|
       \le C_f(j_0^{-1}+\rho (B')^2)
$$
for $B'\le\delta R^{3/4}$ with $\delta$ small. On the remaining steps a sufficient condition is $\limsup_m\sum(V_i-V_{i+1})_+<u_f/L^2$ with the starting $B'=o(R^{3/4})$ tending to infinity and $B'\ge j_0$. By telescoping and (52) this gives a nonzero lower bound on $U_m(r_*)$ on the same fixed four test supports. That remaining inequality is open. Centering and taking the connected combination are essential to this calculation.

## 11. Connecting the estimates to the continuum clauses

### 11.1 How to recover the actual near-axis coefficient

The two-sided constants in (52) leave possible dependence on the fractional position in an octave. The following strengthened finite test removes it. Retain (50) and coldness. For each fixed dyadic rational $u\in[1,2]$, use the phased mesh $u j_i$, integer for all large levels. Compute $E_i(u)$ exactly as in §5, using the logarithms at those points. Require
$$
 \lim_{p\to\infty}\limsup_{m\to\infty}
       \sum_{0\le i,\ 4u j_i\le 2^{-p}J}|E_i(u)|=0 .
 \tag{71}
$$
This is a tail condition for the errors at short physical radii. On the range of (53) with $B'=o(R^{3/4})$ the corresponding sum vanishes already. There is no need to ask for a rate uniform in $u$.

Here are details of the implication. At all points of a phased mesh up to $J$ the renormalized log amplitudes are bounded by (52), so the successive log drops $D_i(u)$ are bounded there. Apply (51) backward from the last step wholly below $2^{-p}J$. The effect of the last bounded drop on the **sum** of drops up to $2^{-2p}J$ is $O(2^{-p})$. The rest is bounded by the sum in (71). The initial phased amplitude has the same limit by (33). Hence at these mesh points the amplitude converges to $L/c_1^2$ in the short-radius iterated limit. Take a finite set of dyadic phases including 1 and 2 whose consecutive ratios are at most $1+\eta$. Monotonicity of $c$ sandwiches the kernel between them. The factors $j^8 l(aj)^2$ change by a ratio tending uniformly to one as $\eta\downarrow0$ on that range. Start this sandwich at $2j_0$ to avoid a left boundary. This proves the exact short-distance axis coefficient for every extracted kernel, uniformly over the limit points.

With (58) the compactness and rotation argument of §8 applies to every subsequence. For $0<4\delta\le r$, $|x|\le\delta$, $|y-r e_0|\le\delta$, the distance lies in $[r/2,3r/2]$. On this fixed compact separated set any failure of the eventual near-axis estimate would give a contradicting limit by extraction. Replacing $l(s)^2$ by $1+\log^2(1/s)$ has relative error tending uniformly to zero as $s\to0$. Thus (71) with the preceding assumptions gives precisely the coefficient
$$
 \frac{L}{c_R^2 c_1^2}=\frac9{7744}
$$
in [UV 154–156, Law 201–208, Three 231–242]. The order of limits matters. No physical equality for a fixed cutoff at arbitrarily small $r$ is used.

### 11.2 An exterior test for the higher products

Here is one way to formulate a sufficient test without a sign condition on distant correlators or a worst-case bound at all exterior link values. For every fixed $k\ge3$ and every $\delta>0$, eventually consider all $k$ floor sites $z_i$ for configurations in [Three 220–225]. Use lattice torus sup distances $d_{ij}$, $d_i=\min_{j\ne i}d_{ij}$, and
$$
 r_i=\left\lfloor\min(d_i/16,1/a)\right\rfloor,\qquad
 Y_i=1+r_i^4 |A_{r_i}(z_i)|.
$$
The sites are separated by at least $\delta/a-O(1)$ in these units (up to fixed norm conversions). None of the interior sets shares an action plaquette with another for large levels. The following test is sufficient. There is an absolute $C_0$ independent of $k,\delta$ and the level such that one can order each configuration so that for $i=1,\ldots,k$,
$$
 r_i^4\,\frac{\mathbb E[|A_{r_i}(z_i)|\prod_{j<i}Y_j]}
                  {\mathbb E\prod_{j<i}Y_j}
 \ \le\ C_0\left(1+\sum_{j\ne i}(r_i/d_{ij})^4\right).
 \tag{72}
$$
Every denominator is at least one. This measures one exterior response under a positive change of weight that only uses previous shells. Each $A_{r_j}$ depends outside its ball only on plaquettes touching the ball, by cancellation of the other factors in the conditional ratio. There is no independence of the shell data.

Indeed (72) bounds the successive ratios of $\mathbb E\prod_{j\le i}Y_j$. Multiply, then condition all insertions as in (67). Divide by $(c_Ra^4)^k$. Each resulting factor is at most an absolute constant times $1+\sum_{j\ne i}\|y_i-y_j\|_\infty^{-4}$, since the sites lie in the ball of physical radius $Na/4$ and rounding costs at most one cell per coordinate. This proves the bound [Three 218–225] from order three on. For order two, (48), (52) give that product bound directly, uniformly even for large separations in the specified ball. The claimed uniformity is important. A separate bound $k^k$ from Hölder alone cannot simply be put in a constant to the $k$th power for widely spaced points.

In the version with all $r_i$ capped at $R^{3/4}/\log R$, (72) is proved for every fixed $k$, eventually with $C_0=1$, by (66), Hölder and $\mathbb E\prod Y_j\ge1$. In fact the left side is at most $(C k/\beta)(1+C k/\beta)^{k-1}$. Removing the cap is a separate estimate. At a fixed physical separation the cap is active eventually. This identifies why the available local bound does not suffice.

### 11.3 Which reconstruction would follow?

On the full source schedule the conjunction of (32), (50), (71), the remaining positive loss budget after (70), and (72) would give the three scalar premises in [Three 531–537]. The source version of coldness quantifies over every level. The coefficient computation is for the SU(2) fundamental carrier. The smeared turn argument is at [Three 344ff,559–577]. No proof of the further tower hypothesis in [Three 1001–1018] follows from the scalar estimates. In particular an eventual or subsequential argument should not be fed to that theorem as a full schedule.

For the off-diagonal scalar OS construction, the logic can also be given directly. On each compact separated support, the product bound gives a uniform order-zero distribution bound. Diagonal extraction over a countable exhaustion and a dense set of tests gives simultaneous limits at each finite order. Bounds by powers of inverse separation permit the flat-diagonal test extension of the **limit** in [I §5]. Eventual bounds at each fixed separation give no uniform cutoff estimate as that separation goes to zero. Reflection of a fixed positive-time polynomial gives a finite sum of these limits if the kernel supports are internally separated and have a time margin. Its value is nonnegative by (54). The same argument passes to the flat tests by the corresponding seminorm estimates. Smooth test translation and rounding give strong continuity by the Gram identities. Equation (56) matches the same positive-time translates at all the orders retained. With (57), the vacuum replacement at polynomial cost gives
$$
 0\le\langle v,e^{-sH}v\rangle\le
 e^{-s\log(25/2)/\ell}\|v\|^2,\qquad s\ge0
$$
for each centered polynomial class on that span. Taking limits and completing gives uniqueness of the constant invariant line and exponential time clustering within the matched sector. This is a conditional statement on an actual common limit. It does not establish such a limit at all orders from (31).

The unmodified coincident Euclidean products need separate attention. The ordinary contact estimate [I §§4–5] excludes uniform temperedness of the unsubtracted ordinary scalar second moment on this schedule. Distributional extensions across the diagonals must specify subtraction, consistency on partial diagonals, and the effect on reflected products. Even for (65), the growth $|x|^{-8}$ permits extending away from zero by subtracting Taylor jets through degree four near zero. Indeed a remainder $O(|x|^5)$ is integrable against this singularity in four dimensions. This does not select Wilson contact coefficients. Reflection across a strict time gap never tests them at order two.

Full spacetime reconstruction still needs the common gauge-invariant generators and mixed products, their symmetries and gauge identities, appropriate all-order growth and analyticity, local commutativity and the identifications required of the stress and other rows. The distinction between polynomial closures and the full physical theory matters for a mass-gap claim. The remaining tower and non-scalar obligations are laid out in [I §§2,9]. The absolute energy label scales as $1/\ell$ by convention. No fixed physical reference observable has yet been proved stable and nondegenerate under tuning (31).

## 12. Conclusions for the next Wilson estimates

| Finite quantity | Established here | Missing at fixed physical distances |
|---|---|---|
| Signed scale derivative | (46) refutes (28). The absolute integral satisfies (47). | Integrable continuation beyond the power window |
| Time-axis curvature | (53) and the exact inverse recurrence (51) | The rest of (50), including the terminal ratio. For the exact source coefficient, also (71) |
| Reflected spatial differences | (58) on the source tori under coldness, with the actual normalization | Coldness and the earlier physical upper envelope. A positive axis floor is also needed in (61) |
| Periodic transfer | Exact (54)–(55), quantitative (56), conditional vacuum comparison (57) | Common finite physical norms and vacuum identification outside the cold hypothesis |
| Annuli and higher orders | (66)–(70) for separated sites, and (72) with capped radii | Uncapped exterior control and the continuing connected signal |
| Scalar reconstruction | Under (32), (50), the two-point spectral construction and the fixed test (63) | A proof of those inputs and a compatible full spacetime theory |

The most economical surviving scalar target in this argument is the time-axis problem (50) together with the second-mirror input. It separates the finite log curvature from the absolute location of the low energies. The established estimates pay only an initial part of that problem.

## Local sources and proof boundary

[I] denotes the companion [Contact fluctuations and physical energy in the four-dimensional SU(2) Wilson theory](./III-WILSON-CUBE-CONTACT-NOISE-AND-LOCAL-OS-ENERGY-54399941D0.md) with SHA-256 `3ec32c3890d7cfe0c95b7e2a27af715375517093e3ae588eceace560f792faf7`. Its equation (28) is superseded by §§4–5 above. The following paths are relative to `III/LEAN/aperanton/Aperanton/`. Numbers in the text are one-based source lines. The listed modules were tracked and had no Git diff against `a249012fa059fca94ca081cfb130ffe3358e029e` when checked. Hashes are SHA-256 of the local file bytes. The titles link to the corresponding sources.

The additional [Lean module](../LEAN/aperanton/Aperanton/WilsonCubePairsAcrossTheFortiethRootWindowAndTheirDilationLoss4D.lean) isolates the word-length cost, signed displaced sums and the inner-window law. It does not formalize the local Ward proof of (34), the asymptotic expansion, the second-mirror estimate or the continuum implications. The presence of a declaration in another file does not certify that the premises of that declaration hold on (31).

| Key | Source file | SHA-256 |
|---|---|---|
| L | [LatticeGaugeModel4D.lean](../LEAN/aperanton/Aperanton/LatticeGaugeModel4D.lean) | `773f44def2a15c4341fad6fb7d7a68db92b2be844b96ac0d19239901273f1d32` |
| K | [CompactSimpleGaugeData4D.lean](../LEAN/aperanton/Aperanton/CompactSimpleGaugeData4D.lean) | `aa6bfaa2b026ad19da67a0f9e1e936a2a90a9e87f6a5b3af981b34d22aeac79b` |
| A | [ContinuumO4Restoration4D.lean](../LEAN/aperanton/Aperanton/ContinuumO4Restoration4D.lean) | `6a9b8563ce7783b5dba221cbaf2542776eebb7540ef0c107d593fa553bf9e9b7` |
| Z | [RescaledScheduleGroundedBridge4D.lean](../LEAN/aperanton/Aperanton/RescaledScheduleGroundedBridge4D.lean) | `6ed5c49de425874429d2979dd6de340e9c64441a9bec0cf3b56eb88d4ea7182b` |
| FA | [FaithfulRescaledCubeField4D.lean](../LEAN/aperanton/Aperanton/FaithfulRescaledCubeField4D.lean) | `1c798bd175731a2236cf6118230e135971a0d2cd847d0a99a152cfece4538061` |
| Car | [EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D.lean](../LEAN/aperanton/Aperanton/EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D.lean) | `e7c5beec1a3ca2a225d75571706ffc1db9d766493b8cdb60e85b81b72c2f6ab5` |
| LC | [LatticeSchwingerO4.lean](../LEAN/aperanton/Aperanton/LatticeSchwingerO4.lean) | `5711925356936246cb930b115f6ec1209174d8904bd141b61b00940476977172` |
| T | [TwoLoopRescaledSchedule4D.lean](../LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean) | `875a4239266ea3b228fe05f72e99e14cd8635e331ab2633345e7ddb437509f72` |
| S | [SignedWilsonIntervals4D.lean](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean) | `8956e12e6ab47098b3bad4497f327593d2d5c3f30c82049909716b3f78aceda9` |
| W | [EndTheoremWithTheTowerHypothesisAtTheReducedSurfaceOfTheSpectralLine4D.lean](../LEAN/aperanton/Aperanton/EndTheoremWithTheTowerHypothesisAtTheReducedSurfaceOfTheSpectralLine4D.lean) | `062f47635e82c12985b5557a03ccb1ad0f7dbe9f3e9f0fc4c49087b53915007d` |
| Sl | [AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D.lean](../LEAN/aperanton/Aperanton/AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D.lean) | `e7c07c20df844a5ab3dabf429260323916efe604beb85eb4a4b74a982a2f37bc` |
| Law | [TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D.lean](../LEAN/aperanton/Aperanton/TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D.lean) | `bcd94015e717a2504d758706cd9bde2397ff62e0fdb03fa63573a2b2d59dd312` |
| DP | [DisplacedWilsonPairAtThePriceOfTwoPowers4D.lean](../LEAN/aperanton/Aperanton/DisplacedWilsonPairAtThePriceOfTwoPowers4D.lean) | `2f90fe380021646f95238aef568fefd7fa63313a96ad8798b005c1052b8498c6` |
| Cx | [CubeCovarianceAndTheGlobalLatticeProjection4D.lean](../LEAN/aperanton/Aperanton/CubeCovarianceAndTheGlobalLatticeProjection4D.lean) | `3504d1d87d775824babbcfd5a27af6b38eb955366f22c3f88621a35ac4b9052e` |
| Kz | [LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D.lean](../LEAN/aperanton/Aperanton/LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D.lean) | `7c578ccd97d58212067bbc085a6f897d94d83fdfbb09683f48e604f0e95c175c` |
| Pe | [EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D.lean](../LEAN/aperanton/Aperanton/EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D.lean) | `8646505fcc424c2c0d11335cfe8d858f8b6d0c649c6d1c002fc28f5b2ded94a1` |
| Gr | [GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D.lean](../LEAN/aperanton/Aperanton/GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D.lean) | `a0f80c4f9996648241cc2e6c41dde2ec0b794e5c38ed8af718d14e0effe7a9a7` |
| Lt | [WeitzenbockLatticeGreenTent4D.lean](../LEAN/aperanton/Aperanton/WeitzenbockLatticeGreenTent4D.lean) | `b53656b9911d4f482342a8a9c9d7e06b027b62b337ac10fafd6f05313932f364` |
| Gd | [ReflectionPlaneGaussianDominationAndBianchi4D.lean](../LEAN/aperanton/Aperanton/ReflectionPlaneGaussianDominationAndBianchi4D.lean) | `e5c163cbf41a9fc2a23c46363dc0df3f9bd0b0f3549c49d69c80c05c10f74cc3` |
| Pa | [PauliCurrentsAndTheConditionalWilsonCubeEnergy4D.lean](../LEAN/aperanton/Aperanton/PauliCurrentsAndTheConditionalWilsonCubeEnergy4D.lean) | `933621b692e025af9dc9d525d6054f9ac288fb37bafb8ee16e60e25ff1daf3e7` |
| Ax | [TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D.lean](../LEAN/aperanton/Aperanton/TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D.lean) | `3081a80854169816c6cef36013af78c12c1c0ef0e85aac0595cd06adc7939df3` |
| Ff | [ConditionalWilsonIdentitiesInTransportedPauliFrames4D.lean](../LEAN/aperanton/Aperanton/ConditionalWilsonIdentitiesInTransportedPauliFrames4D.lean) | `b6cc114346d08a0310120bdc1510aa2d8e7c521793408ba4b439b563de9d151a` |
| Ts | [TwoSpatialAveragesForTheWilsonShellEnergy4D.lean](../LEAN/aperanton/Aperanton/TwoSpatialAveragesForTheWilsonShellEnergy4D.lean) | `bcf2c511a8cc083a777e18a4328be13e9306555ac2270f728290ae1ab4cf1c6e` |
| Av | [DiscreteHarmonicAveragingOnFourDimensionalShells.lean](../LEAN/aperanton/Aperanton/DiscreteHarmonicAveragingOnFourDimensionalShells.lean) | `c1d9945cbd930805cbc6ae01062820bc53f6283994f77bcbd73cbeba407bcda0` |
| Prj | [HarmonicProjectionOfFourDimensionalLatticeCurls.lean](../LEAN/aperanton/Aperanton/HarmonicProjectionOfFourDimensionalLatticeCurls.lean) | `587f1732ec86df01e9d79b551d2ba9ef4ab5967c1acb8f6e32c76584bb06d2ef` |
| Ex | [ExponentialMomentsOfTransportedWilsonCurrents4D.lean](../LEAN/aperanton/Aperanton/ExponentialMomentsOfTransportedWilsonCurrents4D.lean) | `7b1a9a742a75dec16a49d2165f5273f89b3a8599587ade70de0a67ec44cd5466` |
| Cu | [UniformFourthMomentOfTransportedPauliCurrentsOnACut4D.lean](../LEAN/aperanton/Aperanton/UniformFourthMomentOfTransportedPauliCurrentsOnACut4D.lean) | `39a1ae6e990778cb0025c2bd98f661206d322bf7c5d3101613c8af3ba5b88f7c` |
| Tx | [TheAxialFrameOnATransportedWilsonSlice4D.lean](../LEAN/aperanton/Aperanton/TheAxialFrameOnATransportedWilsonSlice4D.lean) | `8ca41800273955c96bc04948d05015557c574f89dbca7613bdabd32356a1baac` |
| Slx | [SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D.lean](../LEAN/aperanton/Aperanton/SlicingTheHarmonicWilsonAverageInAllThreeSpatialDirections4D.lean) | `ddb3a056934391e2506d9372d1dd8ece463e3b2398813e49790292ba4ed368ee` |
| Si | [WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D.lean](../LEAN/aperanton/Aperanton/WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D.lean) | `543cc7cd9ef121dee4c4d70ab7bf4f1998d5b721c14e7f98de609feeb7eb2495` |
| Pl | [TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.lean](../LEAN/aperanton/Aperanton/TheFourthMomentOfASignedWilsonAverageFromAnOuterShell4D.lean) | `926bf0e25513a6f599c9121a467d23966b0dbd5858379a80e82b0eaa856a36ae` |
| Ln | [TheFourthMomentOfAWilsonShellAverageByLines4D.lean](../LEAN/aperanton/Aperanton/TheFourthMomentOfAWilsonShellAverageByLines4D.lean) | `e2337ef34a2366d7ebc116cc613bdeafc174816922533ad29455e5f810bc9b51` |
| LP | [TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D.lean](../LEAN/aperanton/Aperanton/TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D.lean) | `39e15c6456908d44c3aa37e438a2f02138e6f636a2fca894a970c04eaec456ec` |
| Rep | [NormalizedReplicaIdentityForTheWilsonMeasure4D.lean](../LEAN/aperanton/Aperanton/NormalizedReplicaIdentityForTheWilsonMeasure4D.lean) | `f15a197c271eb17a484478faae3b18bb8ceacb72c02b16b6ae457249f099668f` |
| Mi | [MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean) | `9f2bcbea0b4aff91bb61faee0fd13371815783b73dfec17be105c433b9f40c0f` |
| DM | [SecondMirrorOfTheCubeOfAColdBoxAndAlongAColdSchedule4D.lean](../LEAN/aperanton/Aperanton/SecondMirrorOfTheCubeOfAColdBoxAndAlongAColdSchedule4D.lean) | `39cbdac6209335c6ff5db1bf86beb63c5674a827d3951002e49f37210ac4958d` |
| RO | [O4InvarianceOfAFunctionOfOneSeparationFromItsPositivityInTwoMirrors4D.lean](../LEAN/aperanton/Aperanton/O4InvarianceOfAFunctionOfOneSeparationFromItsPositivityInTwoMirrors4D.lean) | `b7abb00819623edbb2663760ce37d20faa97acf01df5799097daa4a3945ee258` |
| DB | [FifteenDoublesOfABoxAndTheBarOneTenth4D.lean](../LEAN/aperanton/Aperanton/FifteenDoublesOfABoxAndTheBarOneTenth4D.lean) | `67cec2ef9d2480b19cd765012dee84721cbf56e042535e50d7e4b0e6e0b78120` |
| Cross | [SecondMirrorOfTheCrossedBoxAndTheEndlessWorld4D.lean](../LEAN/aperanton/Aperanton/SecondMirrorOfTheCrossedBoxAndTheEndlessWorld4D.lean) | `6970d624d5789a20f07f8035228105f68d25b964803e4dab1977b8f199febc10` |
| Tp | [TransportedWilsonPlaquettesOnAnEntireSlice4D.lean](../LEAN/aperanton/Aperanton/TransportedWilsonPlaquettesOnAnEntireSlice4D.lean) | `841324a76f1149afd7e6a6281fd39543968925d0f4628d1a7b5b99e603c4248e` |
| An | [UVCompositeOperatorLocalization4D.lean](../LEAN/aperanton/Aperanton/UVCompositeOperatorLocalization4D.lean) | `dc211f9f5ab03e2713199203da787ee2957d4333e167004813623d7a32034511` |
| Three | [EndTheoremFromThreeStatementsOnTheCorrelatorsOfTheCubeField4D.lean](../LEAN/aperanton/Aperanton/EndTheoremFromThreeStatementsOnTheCorrelatorsOfTheCubeField4D.lean) | `9dde3059822872aa333f1710142fc4b0037b67d986a932808a20826381f5b161` |
| Four | [ConnectedFourPointFunctionOfFourWilsonCubesInOneAxialChart4D.lean](../LEAN/aperanton/Aperanton/ConnectedFourPointFunctionOfFourWilsonCubesInOneAxialChart4D.lean) | `5a7325c047914ffecb0dccc0b8fa36e9c853924ebff1df6684e3ecf85dcb6f60` |
| Q4 | [FourCubeLawOnThePowerWindowAndTheFourthCumulantOfOneCube4D.lean](../LEAN/aperanton/Aperanton/FourCubeLawOnThePowerWindowAndTheFourthCumulantOfOneCube4D.lean) | `a40ea3578f033ea29b5e2fd76ea20e195ad29005f81dcd5f4c0111bb722e3567` |
| UV | [UVShortDistanceAFAndAnnulus4D.lean](../LEAN/aperanton/Aperanton/UVShortDistanceAFAndAnnulus4D.lean) | `84081cf3fdf0096d312954e7e32b6cd02608b574368fc7d506c0039163ed5bc6` |
| M | [ClayMillenniumSpec4D.lean](../LEAN/aperanton/Aperanton/ClayMillenniumSpec4D.lean) | `23d36e8ef67b02067ed7bbed3713a28ee85d4210333346083a35fbfb84e44fda` |
