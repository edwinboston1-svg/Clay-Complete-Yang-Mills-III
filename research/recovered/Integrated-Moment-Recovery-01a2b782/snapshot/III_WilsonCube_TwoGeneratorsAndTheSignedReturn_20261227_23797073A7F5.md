# Two Wilson heat-bath generators and the signed return of a cube

**27 December 2026 · Supplement to [§10 of the exterior variance paper](III_WilsonCube_ExteriorVariance_20261227_23797073A7F5.md)**

The factor of two in the question is correct. I give the exact endpoints in §1. I keep the signed second difference in the history calculation, including the projected charges on both ends. The main paper estimate below on the physical row is
$$
 \boxed{\quad
 \beta^2 V_r\ \lesssim\ \max(r^{-8},\,\beta^{-16/9}),\qquad
 f_X(t)+d_X(t)+t^2\langle BX,e^{-tB}BX\rangle+F_B(2/t)
       \ \lesssim\ \beta^{-7/9}\quad(t\ge 2\exp(\beta^{5/6})).
 \quad}                                                            \tag{1}
$$
Here $d_X$ is the **squared** signed band norm, and $f_X$ is an undifferenced return. These bounds are uniform for all integer $r\ge1$ and the indicated real times. The second estimate uses $s=\lfloor\beta^{1/8}\rfloor$. At fixed physical length this gives $V_R=O(\beta^{-34/9})$. The request for $d_X(t)=O(s^8/t^4)$ remains open. Section 6 gives a necessary alternative between a late signed signal and a terminal signal if the proposed axial two-point law holds.

The inputs are the ordinary finite Wilson integrals. I use [the moving-collar paper](III_WilsonCube_TheMovingCollarAndTheCostOfOnePotential_20261227_23797073A7F5.md) (MC), [the exchange paper](III_WilsonCube_SignedPoissonHistoriesAndInteriorExchange_20261227_23797073A7F5.md) (EX), [harmonic alignment](III_WilsonCube_HarmonicAlignmentAndSignedPathEnergy_20261227_23797073A7F5.md) (HA), and the paired insertion and third differentiation in [physical cuts §6](DOCS/III-WILSON-PHYSICAL-CUTS-AND-CONDITIONAL-NOISE-01A2B687.md#L313) (PC, commit `228d179147`). The improvement in (1) uses a comb rooted at the observed face, a corrected paired profile, and the distance of **the first** connection factor to this root. PC's bound (A24) alone stops at $r^5/\beta\to0$. Here the radius reaches $c\beta^{2/9}$. These are analytical proofs. A check of finite projection identities in Lean would not certify the differentiations, moment estimates or spectral calculus.

## 1. Which operator and which window

The reference law is product probability Haar on positive links tilted by $\exp(\beta\sum_p\chi(U_p))/Z$ with $\chi=2\operatorname{Re}$ for unit quaternions. For the 24-face cube $f=\sum_{p\in\mathcal C}\chi(U_p)/48$ use
$$
 S_r=\mathbb E[f\mid\mathcal E_r]-\mathbb E f,\quad
 V_r=\|S_r\|_2^2,\quad X=\beta s^4 S_s .
$$
The exterior $\mathcal E_r$ observes links **based** at torus sup distance $>r$. The conditional weight divides by $Z_r(w)=\int \exp(\beta A_r(u,w))\,du$, where $A_r$ sums faces meeting the interior and $w$ is exterior. The exterior density is $e^{\beta A_{\rm out}(w)}Z_r(w)/Z$. Thus $V_r$ is the variance of the normalized predictor under that marginal. The complementary variance pays the error of predicting $f$ inside a fiber.

Use $P=P_0,Q=P_1$ under this one unrestricted law. The predicate [`mask`](LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L173) selects the **refreshed** links. Projection $P_i$ retains the union of $(s+2k,s+2k+2]$ in base distance for $k\ge0,\ k\equiv i\bmod 2$. The normalized conditional integral is an orthogonal projection by Fubini. For $s\ge1$ all cube links are inside. Exterior action terms independent of the integration variables cancel, and all the other faces only need the two adjacent exterior layers. This is [`shell_collar`](LEAN/aperanton/Aperanton/FirstRetainedContributionToTheWilsonShellGains4D.lean#L182), hence $PX=X$ and $(2P-I)X=X$. Since $Q$ retains a subset of the exterior of $s+2$ containing its first collar, the tower property gives $QX=\beta s^4 S_{s+2}$. No axial coordinate is conditioned on here.

Write $D_i=2P_i-I$, $J=(D_0+D_1)/2=P+Q-I$ and
$$
 H=I-(P+Q)/2,\quad L=I-J=2H,\qquad C=PQP,\quad B=I-C
                      \quad\text{on }\operatorname{ran} P .
$$
The symbol $L$ **in the original §10** denotes today's $H$. The random choice of a bath is $I-H$. Neither generator is the physical Euclidean time transfer. For $P$-fixed vectors $\langle Y,CY\rangle=\|QY\|^2$ and $0\le C\le I$. Direct multiplication gives $[P,J^2]=0$ and $J^2=PJP=C$ on the first range. In particular $B=L(2I-L)=4H(I-H)$ there. Only the products have to preserve that range.

Use spectral measures at $X$ of total mass $\|X\|^2$. For the measure $\lambda$ of $J$, its image $\sigma$ under squaring and bounded Borel $g$, the last identities give
$$
 \int z g(z^2)d\lambda(z)=\langle X,PJP g(J^2)X\rangle=\int y g(y)d\sigma(y).
$$
At $y>0$ the two weights sum to one and their difference is $\sqrt y$. Thus the branch $J=+\sqrt{1-b}$ has weight $(1+\sqrt{1-b})/2$. This proves for **closed** lower tails and $0\le w<1$, $v=2w-w^2$,
$$
 F_L(w)=F_H(w/2)=\int_{[0,v]}\frac{1+\sqrt{1-b}}2\,d\mu_B(b),
 \qquad (1-w/2)F_B(v)\le F_L(w)\le F_B(v).                         \tag{2}
$$
The zero atom transfers exactly. At $w=1$ include the entire $b=1$ atom because the branches coincide there. For $0\le a\le w\le d<1$ match the $B$ window $[2a-a^2,2d-d^2]$ using $w=1-\sqrt{1-v}$. For bounds of the form $K s^8$ times the fourth power of the argument the following constants suffice.
$$
 K_L=(2-a)^4 K_B\le16K_B,\qquad K_B=\frac{2K_L}{(2-d)^5}\le2K_L .
$$
These are opposite directions. With $T=R_{\max}^2$ the original windows are
$$
 \begin{array}{c|c|c}
 \text{operator}&\text{interval}&\text{constant from §10 (33)}\\ \hline
 H &[1/T,1/s^2]&K_H\\
 L &[2/T,2/s^2]&K_H/16\\
 B &[4(1-1/T)/T,\,4(1-s^{-2})/s^2]&K_H/[256(1-s^{-2})^5].
 \end{array}
$$
Use $s\ge2$ here. A $B$ estimate on the *numerical* $H$ interval suffices as well. The part of the forward image above $s^{-2}$ has $u=w/2\ge 1/(4s^2)$, so $\|X\|^2\le C_0$ suffices there at price $256C_0$. Conversely extend below the matched lower endpoint to $1/T$ by monotonicity of the $H$ estimate at $1/T$ and (2), at price $K_H/(1-1/T)$. The common range consists only of constants by equivalence with product Haar and the disjoint retained sets. Thus $F_B(0)=0$ here, with no uniform conclusion on $F_B(1/T)$.

## 2. Charges before estimates

For nonnegative integers $i$, $C^iX=(PQ)^i X$, since the final $P$ fixes $X$. Each letter samples an actual conditional Wilson field. Use
$$
 \Delta=\beta s^4(S_s-S_{s+2}),\quad g=BX=P\Delta,\quad
 a_i=\langle X,C^iX\rangle,\quad c_i=\langle g,C^ig\rangle
       =a_i-2a_{i+1}+a_{i+2}\ge0 .
$$
In a word with endpoints $\Delta$ use $P C^i P$, including at lag zero. The equality $QX=\beta s^4 S_{s+2}$ does not iterate to a rule of moving the radius in the mask. The baths remain fixed. For $T_t=e^{-tB}=e^{-t}\sum_{i\ge0}t^i C^i/i!$, let $f_X(t)=\langle X,T_tX\rangle$ and $\mathcal C_X(w)=\langle g,T_w g\rangle$. The **signed** test is exactly
$$
 \begin{aligned}
 d_X(t)&=\|(T_t-T_{2t})X\|^2=f_X(2t)-2 f_X(3t)+f_X(4t)\\
 &=\int_0^t\!\!\int_0^t \mathcal C_X(2t+x+y)\,dx\,dy\\
 &=\sum_{m,i,k\ge0}\Pr(N_{2t}=m)\Pr(N_t>i)\Pr(N_t>k)c_{m+i+k}.
 \end{aligned}                                                       \tag{3}
$$
The counts in the product are independent Poisson lengths of the indicated means. Use $f_X''=\mathcal C_X$ for the integral, and expand both factors $I-C^{N_t}$ by telescoping for the sum. The weights total $t^2$. In particular $t^2\mathcal C_X(4t)\le d_X(t)\le t^2\mathcal C_X(2t)$ by monotonicity. On $1\le tb\le2$ the signed multiplier is at least $h=e^{-2}-e^{-4}$. Thus $d_X(t)\le K^2s^8/t^4$ at $t=2^{i+1}/v$, $0\le i<p$, implies
$$
 F_B(v)\le F_B(v/2^p)+K^2s^8 v^4(1-16^{-p})/(15h^2).
$$
For $1/T\le v\le1/s^2$ take $p=\lfloor\log_2(vT)\rfloor$. The first term costs at most $e^2f_X(T)$. All of this is exact before the Wilson estimate. A single global inverse is unnecessary.


## 3. An estimate for the paired reading in a tree rooted at the face

### 3.1 Volumes and the differentiated tree

Take either a cube of side $N_*$ or the rectangle $(N_*/2,N_*,N_*,N_*)$. Require all sides divisible by four, $\beta$ sufficiently large, $\beta\le\min_i N_i$, $j_*=\lfloor\log_2 N_*\rfloor\ge30$ and $\beta\le j_*+1$. This includes the cubic sequence in §6, and the two periodic laws of HA §7 whenever these conditions hold. All constants below are uniform in these parameters. Work separately in each probability law.

Let $n$ be dyadic, $1\ll n\lesssim\beta^{2/9}$, and allow a fixed multiple of $n$ for chart margins. Write
$$
 \epsilon=\beta^{-1/2}\lesssim n^{-9/4},\quad A_l=\sqrt l\,\epsilon,\quad
 A=A_n\lesssim n^{-7/4},\qquad B_0=nA\lesssim n^{-3/4}.
$$
All stochastic estimates below hold in every fixed finite $L^p$ norm with a constant depending on $p$. Write $O_p$ in this sense. All charts are local and nonwrapping. Take a particular face $p_0$ of the cube and a coordinate comb **starting at its base**. Append legs in a fixed axis order with either sign as needed to reach $x$. Put $g_x$ equal to this ordered product, $\widehat U_e=g_x U_e g_y^{-1}$ for $e=(x,y)$, and $Y_i=\epsilon^{-1}\operatorname{Im}(g_{x_i}U_i g_{x_i}^{-1})$ for a face $i$ based at $x_i$. The first axis will be a long direction in the plane of $p_0$. Every plane contains such a direction.

In a box of radius $O(l)$ about this root one has
$$
 \|Y_i\|_p\lesssim_p1,\qquad \|1-\widehat U_e\|_p\lesssim_p A_l.       \tag{4}
$$
For the second bound, remove the last nonzero coordinate later in the ordering than the link direction, until the link is on the tree. On each run the transverse edges are tree edges. The imaginary sum of its faces has norm $O_p(\epsilon\sqrt l)$ by the straight-run estimate in HA §2. Even on a negative run start the cut test at the smaller end, take positive prefixes and reverse the product or the sum as required. One common rotation leaves the length unchanged. Real terms and the unit-prefix product remainder cost $O_p((l+l^2)\epsilon^2)$, absorbed since $l^3\lesssim\beta$. This proves (4) with at most three runs.

For a deterministic real one-form $v$ use the left derivative with generator $\epsilon v_e g_x^{-1}a g_x$ for a unit color $a$. If the start path reads the very link being varied, it ends with its inverse, so $g_x=g_y U_e^{-1}$. This component is the **right** derivative with generator $\epsilon v_e g_y^{-1}a g_y$ independent of $U_e$. Every other component has an independent left axis. Thus the product Haar divergence still vanishes, also on a fiber when $v$ is supported on its integrated links. In the path derivative $D_{v,a}g_x=\epsilon c_x(v)a g_x$ the coefficient is the signed sum along that path. The inverse step contributes with a minus sign by the same right-derivative identity. These observations extend MC (B2)–(B6) verbatim with signed paths. The comb need never be a function of the exterior.

For clarity we record the local bounds used below. Take the compact kernels $g_l^{\rm G}$ and $a_l=\delta-\Delta_{\rm lat}g_l^{\rm G}$ of MC part C and PC (A27), with $g_1^{\rm G}=0$. Use $v_i^u=d^*(g_u^{\rm G}*e_i),\,b_i^u=d(g_u^{\rm G}*e_i)$ for a unit face impulse, and write $D_i^u=D_{v_i^u,a}$ with the axis specified by the integrand. Here $d$ is the lattice exterior derivative. With $\langle x\rangle=1+|x|_\infty$ the joint absolute kernel is at most $C\langle x-x_i\rangle^{-3}$, the first differences cost $C\langle x-x_i\rangle^{-4}$, and all supports have radius $2u+O(1)$. In particular its absolute sum on a bounded number of straight legs is bounded. The $k$th differences of $a_l$ for $0\le k\le2$ are $O(l^{-4-k})$ by the cutoff product rule and the inverse-Laplacian difference estimates of PC (A27), using two further differences on the annulus. The constant region cancels the impulse for $l>1$.

Write $Y_a(w)=\sum_i w_i a\cdot Y_i$, $\mathcal P$ for full expectation or conditional expectation minus full expectation, $V_i(v)=\sum_{e\subset\partial i}|v_e|$. For $w-w'=dv+d^*b$ the exact identity is
$$
 \begin{aligned}
 2\mathcal P[(Y_a(w)-Y_a(w'))F]&=\mathcal P[D_{v,a}F+Z_a(v,b)F],\\
 Z_a(v,b)&=\sum_\nu \lambda_\nu\,a\cdot(H_\nu\times Y_{i_\nu})+J_0.
 \end{aligned}                                                       \tag{5}
$$
Each $H_\nu$ is the imaginary part of a framed link or $\epsilon Y_q$ near $i_\nu$. Total absolute coefficient at a site is bounded by a constant times nearby $|v|+|b|$. If the stencil is within $O(l)$ of the root, $\|J_0\|_p\lesssim_p A_l^2(\|v\|_1+\|b\|_1)$. Indeed the differentiated full-trace density gives the linear score $-2Y_a(dv)$ and the prefix rotations on a face. The three-cell identity gives the remaining $dY$ terms by comparing the two orders of the three face swaps. Expanding each bounded prefix to first order leaves two connection factors, controlled by (4) and Hölder as in MC (B5). This keeps the group Bianchi identity. No independence of plaquette variables is used.

By MC (B2)–(B4) the derivative of $Y_i$ equals
$$
 (dv)_i a+2\epsilon c_{x_i}(v)a\times Y_i+O_p(A_l V_i(v)),
$$
with parallel error $O_p(A_l^2 V_i(v))$. For a point derivative of axis $u_0$, $D_i^u H_\nu=\alpha u_0+O_p(\epsilon A_l)$ and $|\alpha|\lesssim\epsilon$ when $H_\nu$ is in this smaller box. For dependence on a path the bound follows from the absolute kernel sum along that path. In particular a factor $h=a\cdot(H_\nu\times u_0)$ costs only $O_p(\epsilon A_l)$ upon differentiation on axis $u_0$.

### 3.2 Two preliminary readings

For an array $w$ on one plane orientation in a box of radius $O(l)$, $|w_i|\lesssim l^{-4}$, one has
$$
 \|Y(w)\|_p\lesssim_p l^{-3/2}+l A.                                  \tag{6}
$$
Indeed use HA §2 on $O(l)$ slices, each of squared mass $O(l^{-5})$, with positive paths from a lower corner on the slice. The full-tree transport differs after one rotation per slice by a path of length $O(l)$ in framed links, costing $O_p(lA)$ after summation. This uses the improved dense-cut proof in HA §2, valid since $\beta\gtrsim n^{9/2}$, and the [joint plaquette bound](LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean#L440) for the actual side tuple. Formula (6) permits deterministic signed weights. When the box is within $O(l)$ of the root replace $A$ by $A_l$.

Define $S_{i,a}^{u}=2Y_a(a_u*e_i)+Z_a(v_i^u,b_i^u)$. Equation (5) then gives
$$
 2\mathcal P[(a\cdot Y_i)F]=\mathcal P[D_i^u F+S_{i,a}^u F].
                                                                    \tag{7}
$$
With a dyadic $u\asymp n^{2/3}$, (6) and the crude bound $O_p(uA)$ on $Z$ give $\|S_{i,a}^u\|_p\lesssim_p n^{-1}$ since $uA\lesssim n^{-13/12}$. In the estimates of moments in this section (7) is used in the full law.

Here is a useful consequence. For $W=\sum_i w_i b\cdot M_iY_i$ with $\|w\|_1\lesssim1$, fixed unit $b$, $\|M_i\|_p\lesssim_p D_*$, $\|D_j^u M_i\|_p\lesssim_p\epsilon$ and $\|D_j^u W\|_p\lesssim_p K_*$ for each Cartesian axis and all the needed $j$, one has
$$
 \|W\|_p\lesssim_p\epsilon+D_* n^{-1}+\sqrt{D_* K_*}.               \tag{8}
$$
All hypotheses are used at sufficiently high fixed orders. For an even moment $q\ge p$, expand one $W$ in $\mathbb E W^q$ and apply (7) to each component of $Y_i$. Differentiating $M_i$ costs $\epsilon$, the term with $S_{i,a}^u$ costs $D_*/n$, and differentiating $W^{q-1}$ gives $(q-1)D_* K_*$ after Hölder. The factors left are $\|W\|_q^{q-1}$ and $\|W\|_q^{q-2}$ respectively. Divide for nonzero norm and solve the quadratic.

### 3.3 The actual pair of electric insertions

Suppose first that the first coordinate of the comb is a long direction in the tested plane. Call it time. For $w=a_l*e_i$ in the $O(l)$ root neighborhood, use the profile
$$
 u_z=(3w_z-w_{z+e_0})/4,\qquad
 u_z+u_{z+e_0}=w_z-\tfrac14(w_z-2w_{z+e_0}+w_{z+2e_0}).
$$
Its squared mass is $O(l^{-4})$. Use [`exp_square`](LEAN/aperanton/Aperanton/AnnulusMomentsOfThePairedWilsonElectricFieldAtEveryRadius4D.lean#L160) at $R=l$, after a constant rescaling. The time period is even, at least $2^{j_*}$, and the product of the three transverse periods is at most $2^{3(j_*+1)}$. The hypotheses on $\beta$ hold by §3.1. Permuting coordinates sends each face to that face or its inverse and preserves the full real character. For the vector reading choose the time-first orientation, reversing the imaginary sign if necessary.

There is an orientation issue on inward spatial tree edges. Simply using the other endpoint's site frame on the same plaquette could introduce a **bare Haar link**. Instead split the array by the sign of the spatial coordinate $x_i$ of the positive $i$-edge, measured from the root. The split commutes with time shifts. On $x_i\ge0$ keep the original geometry. For $x_i<0$ reflect the entire $i$-coordinate, sending the tested spatial edge $e=(x,y)$ to the positive edge from the reflected $y$ to the reflected $x$. This permutation and inversion of the links preserves product Haar and the action on either torus. Transport the profile with the edge and reverse its sign. The reflected rooted comb pulls back to the same signed paths. In the original variables the reversed face based at $y$ is
$$
 U'_p(y)=U_e^{-1} U_p(x)^{-1} U_e,\qquad
 Y'_p(y)=-\operatorname{Ad}_{\widehat U_e^{-1}}Y_p(x).
$$
This follows by writing the four letters in time-first order. It is the **framed** link that now compares the readings. Apply the electric estimate separately to the two arrays. Splitting did not differentiate an indicator in the time direction.

To verify [`Earlier`](LEAN/aperanton/Aperanton/SimultaneousElectricCurrentBoundsOnThePeriodicWilsonLattice4D.lean#L467) in either chart, rank each spatial tree edge by the depth of its farther endpoint in that slice and place all other edges above all these ranks. At every tested spatial edge take the start frame. Each active tree edge now points outward. Its start path uses only lower ranks and temporal links, as does the path to a tested non-tree edge. Include all prefixes in the ranks. Reading frames off the support and its temporal halo may be constant. The maps are continuous. In the convention of [`insertion` and `current`](LEAN/aperanton/Aperanton/SimultaneousElectricCurrentBoundsOnThePeriodicWilsonLattice4D.lean#L185) take the inverse of the chosen frame times a fixed rotation for the desired Cartesian axis.

After division by $-2\epsilon$, the two coefficients on a temporal plaquette at $z$ read $u_z$ times its component and $u_{z+e_0}$ times its component in the next frame carried back along the temporal link. The exponential-square estimate gives $O_p(l^{-2})$ for their sum, since the trace of the spin insertion is $-2$ times the imaginary component. After the sign correction, relative to the original start frame each rotation differs from the identity by a matrix $M_z=O_p(A_l)$. It traverses at most a temporal edge and the spatial edge in the displayed reversal identity, both in framed coordinates. Each point derivative of $M_z$ is $O_p(\epsilon)$ by the bounded path sums. All signs, supports and ranks are fixed in advance.

Bound each of the resulting two weighted errors by (8) with $D_*=A_l$. Differentiating the error sum gives
$$
 K_*\lesssim \epsilon+A_l\big((1+\log(2l))l^{-4}+A_l\big).
$$
Here the deterministic contact uses the inverse fourth power summed against the bounded array, and the other derivatives of $Y_i$ cost $O_p(A_l)$. In particular $A_l\epsilon\lesssim l^{-4}$, $A_l^3\lesssim l^{-4}$ and $A_l/n\lesssim l^{-2}$. Thus both errors are $O_p(l^{-2})$. The second-difference profile remainder has $\ell^1$ norm $O(l^{-2})$ and uses just (4). We have proved
$$
             \|Y(a_l*e_i)\|_p\lesssim_p l^{-2}.                      \tag{9}
$$
This step uses both endpoint frames even when their weighted difference is small.

### 3.4 A weaker reading in any orientation at the outer scale

For $i$ anywhere within a fixed multiple of $n$ of the root, in the original comb, we need only
$$
                 \|Y(a_n*e_i)\|_p\lesssim_p n^{-7/4}.               \tag{10}
$$
Choose a second rooted comb with a long direction of this face first. It satisfies (9) at $l=n$. For the difference take $M_i=\operatorname{Ad}_{g'_{x_i}g_{x_i}^{-1}}-I$, using indices $i$ throughout the array. This costs $D_*=B_0$ by (4) along the second path in the first frame. As in PC (A33), a point derivative on axis $a$ has leading term $2\epsilon(c'_{x_i}-c_{x_i})[a]_\times$ and error $O_p(\epsilon B_0)$. Indeed each differentiated occurrence on the second path has a prefix differing from one by $O_p(B_0)$, and the signed path coefficients are deterministic and absolutely summable, also for inverse letters.

In (8) use
$$
 K_*\lesssim \epsilon(n^{-3/2}+nA+B_0)
       + B_0\big((1+\log(2n))n^{-4}+A n^{-3}+\epsilon\big)
       \lesssim n^{-3}.
$$
The leading frame derivative uses (6) with deterministic path weights. For the derivative of $Y_i$ the inverse cube against the array costs $O(n^{-3})$, and the path term is bounded by $C_p\epsilon$. Retaining the inverse cube here saves a power over using the worst connection error for every face. Thus (8) costs at most $C_p(n^{-9/4}+n^{-7/4}+n^{-15/8})$. This proves (10). In particular a change to an arbitrary orientation has not been charged at the accuracy of (9).


## 4. Three differentiations inside the actual fiber

Take $r$ large and $n$ dyadic with $r/128<n\le r/64$ and $n\lesssim\beta^{2/9}$. Put $\mathcal P=\mathbb E[\cdot\mid\mathcal E_r]-\mathbb E$. For the rooted face $p_0$ telescope from $w_1=e_{p_0}$ to $w_n$, $w_l=a_l*e_{p_0}$, by successive doublings. In (5) take the difference of the stencils at $2l,l$ and $F=Y_a(w_l+w_{2l})$ for each Cartesian axis $a$. Then $\|F\|_p\lesssim_p l^{-2}$ by (9), the stencil has mass $O(l)$, entries $O(l^{-3})$ and all its connection factors cost $A_l$. Every differentiated link below lies inside the fiber, since the successive displacements are bounded by $4l+2n+2u+O(1)<r$ for $u\asymp n^{2/3}$. Undifferentiated frames are allowed to depend on the conditioning variables.

The left side of (5) is twice the conditional contrast of a difference of squares. The leading derivative of $F$ on the right is deterministic and disappears. Its parallel error costs $O_p(A_l^2 l^{-3})$ and $J_0 F$ costs $O_p(A_l^2/l)$. These terms sum to $O_p(\epsilon^2\log(2n))$ over dyadic $l$. With a corner at distance of order $n$, the same calculation would pay $A^2$ even at $l=1$.

The remaining terms are $\mathcal P[h(e_\alpha\cdot Y_i)F]$ with total absolute coefficient $O(l)$, $h=a\cdot(H\times e_\alpha)=O_p(A_l)$. Here $e_\alpha$ denotes a color coordinate. Apply (7) at $i$ with axis $e_\alpha$ and size $n$. The derivative of $h$ costs $\epsilon A_l$ and the leading contact with $F$ vanishes because $h(e_\alpha\cdot a)=0$. Uniformly in a later derivative center $j$, point scale $\le n$ and unit axis $b$, the derivative of $F$ differs from $(b\cdot a)\langle d v_j,w_l+w_{2l}\rangle$ by
$$
 O_p(R_l),\qquad R_l=A_l l^{-3}+\epsilon(l^{-3/2}+l A_l).            \tag{11}
$$
Indeed the inverse cube averaged over the array costs $l^{-3}$, and the signed path coefficient times the array satisfies the local version of (6). The smooth part of $S_{i,e_\alpha}^n$ costs $n^{-7/4}$ by (10). Its direct remainder costs $nA^2$. Thus at this stage, excluding only its linear cross products, the cost per doubling is
$$
 C_p l\left[\epsilon A_l l^{-2}+A_l R_l
               + A_l(n^{-7/4}+n A^2)l^{-2}\right].                 \tag{12}
$$

The linear terms still to pay are
$$
 \sum_j\lambda'_j\mathcal P[h h'_j(e_\gamma\cdot Y_j)F],\qquad
 h'_j=e_\alpha\cdot(H'_j\times e_\gamma)=O_p(A),
$$
with bounded multiplicities or with coefficients grouped in absolute value by site. The mass at $y$ is at most $C\langle y-x_i\rangle^{-3}$ by (5), and the total is $O(n)$. Use (7) a third time at $j$ with axis $e_\gamma$ and dyadic $u\asymp n^{2/3}$. Retain the position of $H$ in the first factor $h$ while summing over $j$.

* The new $S_{j,e_\gamma}^u$ costs $n^{-1}$ and the derivative of $h'_j$ costs $\epsilon A$ by the cancellation along the differentiation axis.
* For the derivative of $h$ the leading axis need not cancel. For each leg $\pi$ of either path to $H$, or a local edge in the derivative, one has
$$
 \sum_j|\lambda'_j|\sum_{e\in\pi}|v_j^u(e)|
 \lesssim\sum_{e\in\pi}\langle x_e-x_i\rangle^{-2}\lesssim1 .
$$
Indeed convolution of two inverse cubes in four dimensions costs an inverse square by splitting into the two half-distance balls and successive outer shells. The inverse square is summable along each straight leg. This is PC (A38) also for a negative leg. The exact edge or face derivative then gives $\sum_j|\lambda'_j|\|D_j^u h\|_p\lesssim_p\epsilon$. This summation saves the full factor $n$.
* For the derivative on $F$, the leading contacts cost $\sum_j|\lambda'_j||\langle d v_j^u,w_l+w_{2l}\rangle|\lesssim l^{-2}$ by bounding the inverse fourth power by the inverse cube and averaging the preceding convolution over the array. The remainder pays $n R_l$.

Including the original $O(l)$ mass, this gives the additional cost
$$
 C_p l\left[A_l A l^{-2}+n\epsilon A_l A l^{-2}
       +\epsilon A l^{-2}+ A_l A l^{-2}+n A_l A R_l\right].           \tag{13}
$$
All products are estimated by Hölder in the ordinary law after the conditional identities. In particular $\|\mathcal P Z\|_p\le2\|Z\|_p$ never requires a moment bound at a selected exterior.

Here is the power check. Over the dyadic steps,
$$
 \sum_l A_l/l\lesssim\epsilon,\qquad
 \sum_l l A_l R_l\lesssim\epsilon^2\log(2n)+\epsilon^3 n^3.
$$
The latter follows by substituting $A_l=\epsilon\sqrt l$. Since $nA\lesssim1$, (12)–(13) and the first two costs are bounded in total by
$$
 C_p\big[\epsilon^2\log(2n)+\epsilon^3 n^3+
          \epsilon(n^{-7/4}+n A^2+A+n\epsilon A)\big]\lesssim_p n^{-4}.
$$
In the two terms at equality the cost is $\epsilon n^{-7/4}$ or $\epsilon A$. The final squared reading costs $O_p(n^{-4})$ by (9). Sum the Cartesian components and use
$\beta(2-\chi(U_i))=|Y_i|^2+\beta(2-\chi(U_i))^2/4$ with error $O_p(\beta^{-1})$ by the one-face bound. The base of each face is within one of the cube center. Repeat the calculation with its own tree for each of the 24 terms, with coefficient $-1/48$. We conclude
$$
 \|\beta S_r\|_p\lesssim_p r^{-4}\quad(1\le r\le c\beta^{2/9}),\qquad
 \|\beta S_r\|_p\lesssim_p\beta^{-8/9}\quad(r\ge c\beta^{2/9}).       \tag{14}
$$
Bounded radii use the one-face estimate and the second range uses nesting at the last integer of the first range. The constants in (14) may depend on the fixed order. No uniform factorial assertion over $p$ is used. At $p=2$ this proves the first part of (1). This proof has used the original cube with its original conditional law throughout.

## 5. A signed exchange at the larger inner radius

### 5.1 The actual boundary and prices

Let $m$ be maximal below $c'\beta^{2/9}$ with $m\equiv s\bmod4$, choosing $c'>0$ small enough for (14) and the fixed chart margins below. This section uses the corner comb of HA §§3,5, with chart length $n\asymp m$ chosen a large fixed multiple of $m$ and $C_0 n^{9/2}\le\beta$. Its array estimate HA (3) applies through $n^{3/4}$. We must adjust the **path** proof, since one of the remainders there is no longer absorbed at length $m$.

Apply HA (6)–(7) with smoothing size dyadic comparable to $m$. For the smoothed curl use HA (3) at size comparable to $m^{3/4}$, since the $\ell^2$ norm of the smoother is $O(m^{-2})$. This costs $O_p(\epsilon m^{-3/2}+A^2)$ on the curl. The $O(m)$-face line construction of the scalar potential thus costs $O_p(\epsilon/\sqrt m + m A^2)$ on an edge. For the other part of the potential use the same Green gradient. Along a path of $d\le C m$ edges in a bounded number of straight runs its signed array has $\ell^1$ norm $O(dm)$ and $\ell^2$ norm $O(\sqrt d)$ by the inverse-square convolution above. Normalization by $Cdm$ uses HA (3) with length of order $(m\sqrt d)^{1/2}\lesssim n^{3/4}$. The signed part therefore costs $O_p(\epsilon\sqrt d)$. Exponentiating the potential costs $O_p(m A^2)$ on one edge by HA (7), since the potential is $O_p(m A)$ and its gradient $O_p(A)$. Thus the resulting local frame satisfies
$$
 \|1-U_e^c\|_p\lesssim_p\epsilon,\qquad
 \|1-U_\pi^c\|_p\lesssim_p\epsilon\sqrt d + d m A^2 .               \tag{15}
$$
Here $m A^2\lesssim m^2/\beta\lesssim\epsilon$. The product remainder $O_p(d^2\epsilon^2)$ is absorbed by the first term. The last term displayed in (15) must be kept.

Draw $U,U'$ conditionally independently with the same exterior $w$ of $I_m$ and its actual marginal. In each copy there are $4(2m+1)^4$ refreshed positive links of real dimension three. The two interior densities together divide by $Z_m(w)^2$. Align the two local frames by a single left constant at $(m+1,\ldots,m+1)$ and take their ratio $h$ on the boundary of $[-m,m+1]^4$. The low incoming endpoints as well as the high endpoints are fixed. Exterior paths of length $O(d)$ in boundedly many runs connect distinct boundary points distance $d$ apart by EX §3.1. Thus (15) bounds $\|h_b-h_{b'}\|_p$ by the same right side. Cap failure at chordal distance $1/2$ from one costs $C_p m^3(\epsilon\sqrt m+m^2 A^2)^p$.

Write $\mathcal D$ for the Euclidean Dirichlet-to-Neumann energy of $h$, counting each edge once. The depth averages in HA §6.2 use coefficients of total difference $O(1/d)$ on adjacent vertices at depth comparable to $d$, with common support diameter $O(d)$. Subtract one common boundary value and use (15). The edge cost in norm is $O_p(\epsilon/\sqrt d+m A^2)$, including boundary edges at $d=1$. There are $O(m^3)$ edges per depth. Minimality of the harmonic extension gives
$$
 \|\mathcal D\|_{p/2}\lesssim_p
 D_m:=m^3\big(\epsilon^2\log(2m)+m^3 A^4\big).                       \tag{16}
$$
On the cap the harmonic extension has scalar part at least $7/8$. Radial normalization multiplies its energy by at most $(8/7)^2$ by the chord identity in HA §6.1. This uses no extension assertion on the complement or in another topological class.

Use $z=\beta^{1/100}$. Require the cap, $\mathcal D\le z^2 D_m$, and all needed framed links within $z\epsilon$ of one in both copies. The failure probability and the log of the one-sided density bound on invariant tests at **each** splice are respectively at most
$$
 \begin{aligned}
 q &\le C_p[(1+m^4)z^{-p}+m^3(\epsilon\sqrt m+m^2 A^2)^p],\\
 L_m' &\le C[m^3\log(2\beta)+z^2(m^3+\beta D_m)]
       \lesssim \beta^{7/9+1/50}\log(2\beta).
 \end{aligned}                                                       \tag{17}
$$
The first is Markov and a union bound. For the second, the normalized extension $G$ prescribes the change $g_x^{-1}G_xg'_x$ on free vertices $[-m+1,m]^4$ only. Randomize there in Haar balls of radius $\epsilon$ as in EX §3. Exchange the inside of layer $l$ at fixed gauge. Pure face terms in the two configurations are permuted. For mixed faces square the sum of the four framed deviations, each at most $C z\epsilon$ plus the corresponding edge variation of $G$. Their total cost in the action is at most $C z^2(m^3+\beta D_m)$ since each edge has bounded multiplicity and the whole graph energy bounds any seam. The exterior links stay fixed. These outputs are genuine link fields and satisfy every plaquette identity. At fixed gauge both the gauge change and swap preserve Haar and the same two normalizers. Only $O(m^3)$ site balls near the seam require the factor $C\epsilon^{-3}$ each. Deeper changes are ordinary gauge transformations of the invariant test and farther ones have no effect. As in EX (7), integrate in the randomized gauges before changing variables and discard success restrictions only after bounding the action. Finally $\beta D_m\lesssim m^3\log(2m)+m^8/\beta$ gives (17). Even with the extra cost in (15), $7/9+1/50<5/6$.

### 5.2 Both signs under one law

Put $X_m=\beta s^4 S_m$, $D=P(I-Q)$ so $DD^*=B$ on the first range. Both $X,X_m$ are $P$-fixed by the collar rule and the congruence of the radii. The two-copy identity and EX (8) give
$$
 X=X_m+D J_m+e_m,\quad
 \|J_m\|\le2(m+1)e^{L_m'/2}\|X\|,\qquad \|e_m\|\le2\|X\|_4 q^{1/4}.
                                                                    \tag{18}
$$
In detail the signed weight on success is $(X(U)-X(U'))/2$ times the difference of the two adjacent splice laws, summed on $P$-retained layers, then averaged over site gauges. Against a $P$-fixed test $G$ only these layers can change its value, and there $QG$ stays fixed. This gives $D J_m$ by duality and the density price in (17). Hölder applied before telescoping on failure gives the other term. The estimate uses the unconditional joint experiment. No mixing of the alternating masks has been assumed.

Use $g_m=BX_m$ with the **original** $B$ and $r_m=B(DJ_m+e_m)$. At each $w=2t+x+y$ the integrand in (3) is exactly
$$
 \langle g_m,T_w g_m\rangle+
 2\langle g_m,T_w r_m\rangle+\langle r_m,T_w r_m\rangle .             \tag{19}
$$
In particular the signed diagonal is not estimated by splitting $T_tX$ from $T_{2t}X$. For $w\ge\exp(\beta^{5/6})$,
$$
 w\|T_{w/2}r_m\|\lesssim w^{-1/2}\|J_m\|+\|e_m\|=O_a(\beta^{-a})
 \quad\text{for every fixed }a>0 .
$$
The multipliers are $wb^{3/2}e^{-wb/2}$ and $wb e^{-wb/2}$ by $DD^*=B$. Use (14) at $s$ to bound $\|X\|_4$ and take $p>400(a+3)$ in (17). Since $\|X_m\|^2\lesssim s^8 m^{-8}\lesssim\beta^{-7/9}$ by (14), the cross term and last term in (19) together cost $O_a(\beta^{-a}/w^2)$ for every fixed $a$. Consequently
$$
 w^2\mathcal C_X(w)=w^2\mathcal C_{X_m}(w)+O_a(\beta^{-a}),\qquad
 d_X(t)=d_{X_m}(t)+O_a(\beta^{-a}).
$$
The same comparison for $f_X(t)$ and $F_B(2/t)$ follows from the bounds $O(t^{-1/2})$ on the multipliers $e^{-tb/2}\sqrt b$ and $1_{b\le2/t}\sqrt b$. Together with $w^2\mathcal C_{X_m}(w)\lesssim\|X_m\|^2$ and (3) these prove (1). In particular the bound for the undifferenced bottom is independent of the vanishing atom. By (2) the same estimate holds for $F_L(1/t)=F_H(1/(2t))$.

For the rectangular and full-period laws the argument runs twice at the same coupling. In [the common-slab comparison](DOCS/WILSON_SIGNED_WINDOWS_AND_TRANSFER_PURITY_20261227_615C4A_6F42.md#L507), let $D_{\rm slab}$ be the normalized density of the full-period slab relative to the half-period slab. Once its two end slices lie outside $I_m$,
$$
 \langle D_{\rm slab}-1,X^h-X_m^h\rangle_h=0,\qquad
 |\langle D_{\rm slab}-1,S_s^h\rangle_h|
 \lesssim \|D_{\rm slab}-1\|_{2,h}\,\beta^{-17/9}.
$$
The first equality is the tower property, and (14) gives the second. A shared exterior receives the slab tilt once. The remaining collar carries the entire signed slab response. The time-derivative formula there still pays the four-dimensional volume. No identification with a transfer acting on time cuts or frozen labels has been used.


## 6. A finite test at the scheduled scales

Use $M\ge1$ integral, $\ell,\delta_*>0$ fixed, $N_j=2^{1+2j}M$, $a_j=\ell/(2^j M)$,
$$
 c_1=11/(6\pi^2),\quad
 b_j=b_{\rm in}+j c_1\log 2+c_1(51/121)\log(b_{\rm in}/c_1+j\log2)+u_j,
$$
where $b_{\rm in}\ge2c_1,\ u_j\ge-c_1,\ u_j\to0$. At sufficiently large $j$ the hypotheses of §3.1 hold at $\beta=b_j$. Put $R_j(\delta)=\lfloor\delta/(16a_j)\rfloor$, $R_{\max}=R_j(\delta_*)$, $T=R_{\max}^2$. Thus $\log T\asymp\beta$ and $s^8\asymp\beta$. In particular every fixed positive power of $T$ eventually exceeds the time threshold in (1).

Here is a direct bound of the spatial variance by **signed** histories and one endpoint. Fix $2s\le R\le R_{\max}$, $k_*=1+\lfloor(R-s)/6\rfloor$, and $t_i=T/2^i$. For any $q\ge0$ with $t_q\ge1$ one has
$$
 \boxed{\displaystyle
 \beta^2 s^8 V_R\ \le\ e f_X(T)
 + h^{-2}\sum_{i=0}^q \min\{1,(4t_i/k_*^2)^6\}\,d_X(t_i)
 + (2t_q/k_*^2)^6\|X\|^2 .}                                        \tag{20}
$$
To prove this, use §10 (34)–(35) for $J$ with the normalized Fejér polynomial cubed,
$$
 p(\cos\theta)=\left(\frac{\sin(k_*\theta/2)}
                         {k_*\sin(\theta/2)}\right)^6 .
$$
Indeed its degree is $3(k_*-1)\le(R-s)/2$. In the recurrence of alternating reflections, [`clip_pair` and `wave_outer`](LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L163) preserve the pairing with $S_R$ through that degree. The first step uses $D_0X=X$. Hence $\langle p(J)X,S_R\rangle=\beta s^4 V_R$, so $\beta^2s^8 V_R\le\|p(J)X\|^2$ also when $V_R=0$. At $J=1-2u$ its squared multiplier is bounded by $\min(1,(k_*^2 u)^{-6})$. Both branches satisfy $b=4u(1-u)\le4u$. The interval $b\le1/T$ costs at most $e f_X(T)$. On $1/t_i<b\le2/t_i$ use the signed multiplier of (3), then on the remaining tail use $b>2/t_q$. This proves (20) including any atoms.

Choose $q$ maximal with $t_q\ge s^2$ and define
$$
 M_j(q)=\max\{T^4 f_X(T)/s^8,\ \max_{0\le i\le q}t_i^4 d_X(t_i)/s^8\}.
$$
For $x_i=t_i/R^2$ and $A_*=4R^2/k_*^2\le576$, sum $x_i^{-4}\min(1,(A_*x_i)^6)$ on the two sides of $1/A_*$. The result is at most $(16/15+4/3)A_*^4$ by two geometric sums. Since $\|X\|^2=O(1)$, (20) yields
$$
 \beta^2 R^8 V_R\lesssim M_j(q)+(s/R)^4 .                            \tag{21}
$$
This use of a maximum loses no factor equal to the number of bands. For $s\le R<2s$ use (14) directly.

There is a sharper conclusion at fixed $0<\delta\le\delta_*$. Take $R=R_j(\delta)$, fix **any** $0<\alpha<1/3$, and now stop at $q$ maximal with $t_q\ge T^\alpha$. Since $R^2\asymp_\delta T$, the last term of (20) after multiplying by $R^8/s^8$ costs $O_\delta(T^{6\alpha-2}/s^8)=o(1)$. Thus only late times are needed. In particular for any fixed $\rho\ge\delta$, the canonical pair $G_j(\rho)$ of MC (S6) satisfies
$$
 16(\delta/24)^8 b_j^2 |G_j(\rho)|
 \le b_j^2 R^8 V_R\lesssim_\delta M_j(q)+o(1).                        \tag{22}
$$
The first inequality is the [separated Wilson pair floor](LEAN/aperanton/Aperanton/WilsonShellEnergyFromOneSeparatedPair4D.lean#L135), with each centered half-trace cube multiplied by $a_j^{-4}/4$ and **no** further $\beta$. Its proof uses disjoint fillings given the exterior and translation invariance. It is independent of the alternating updates.

**Conditional consequence.** If a positive absolute lower bound on one such pair holds eventually, then either the normalized terminal term or at least one of the late normalized signed differences is $\gtrsim_\delta b_j^2$ at each sufficiently late level. In particular if $T^4 f_X(T)/s^8=o(b_j^2)$ the signal must occur in a signed difference. By (3) it then forces $t_i^6\mathcal C_X(2t_i)/s^8\gtrsim_\delta b_j^2$ at one such time. This conclusion requires a physical floor, for example the unproved positive-coefficient `TwoPointAxisLaw` as explained in MC §3. It is not an unconditional disproof of (33). The lower cost for a single $B^{-2}$ potential in MC (S4) has a different quantifier and does not imply a loss on an individual band.

**Unconditional consequence for the signed signal.** Over any subset of these late dyadic times,
$$
 \sum_i d_X(t_i)\le f_X(2t_q)\lesssim\beta^{-7/9}.
$$
Indeed for $y=e^{-tb}\in[0,1]$, $y^2(1-y)^2\le y^2-y^4$, and the upper differences telescope. There are order $\beta$ indices between $T^\alpha$ and $T$, so some squared difference is $O(\beta^{-16/9})$ there. This does not give the uniform estimate in (21).

### What remains to prove

On the unrestricted diagonal a sufficient fixed-normalization test is
$$
 \mathcal C_X(2t_i)\lesssim s^8 t_i^{-6},\qquad
 f_X(T)\lesssim s^8 T^{-4},\qquad T\ge t_i\ge s^2 .
$$
The deterministic-lag version in EX (4) can be used for the first test, with its Poisson tail. Under (19) the presently paid return is $O(\beta^{-7/9} t_i^{-2})$. Even the error that is smaller than any fixed inverse power of $\beta$ in §5.2 need not be below $s^8 T^{-4}$. Discarding that error at physical precision would require another estimate. The signed second difference removes atoms at zero, and it cannot measure the whole lowest interval.

For the running normalization of §9 (30), allow a factor $b_j^2/b_{(j-k)_+}^2$ on each squared right side, $k=\lfloor\log_2\sqrt{t_i}\rfloor$ and likewise at $T$. At fixed physical separation that factor is of order $b_j^2$, so (22) has a different implication there. For general $R$ the weights in (20) are summable after this substitution. Relative to $k_R=\lfloor\log_2 R\rfloor$ the ratio is bounded by $C(1+|k-k_R|)^2$ since $b_l\asymp1+l$, and the two geometric sums still converge. The terminal coefficient also decays as $(R^2/T)^4$. This yields a sufficient running variance bound, without asserting a sum of positive stepwise losses.

For restriction to the source's sparse event use $|V_r-p_S V_r^S|\le4(1-p_S)$ from MC (S5). The second price there at a physical row radius $R$ is $(2M)^4 e^{-3R^4/2}$. For (14) the first price $e^{-d b_j}$ suffices as well. The original updates have only been used under the unrestricted law. No exponent-26 theorem is used. A coupling condition $r^{26}\le\beta$ narrows $r^{16}\le\beta$, and the matching short-distance profile in the first paper §3 excludes a uniform $r^{-26}$ decay of $\beta^2V_r$ on that row. Neither polynomial coupling window reaches fixed positive physical length.
