# Four interior integrations and successive exchanges of Wilson fillings

**27 December 2026 · A further estimate for the signed histories of [Two Wilson heat-bath generators and the signed return of a cube](III_WilsonCube_TwoGeneratorsAndTheSignedReturn_20261227_23797073A7F5.md) (TG, `d3de21a510`)**

All estimates are for the actual unrestricted periodic SU(2) Wilson measure with full-trace density. I use the operator conventions and spectral masses of TG §§1–2, the conditional identities of TG §3.1 and the schedule of TG §6. The earlier calculations [PC §6](DOCS/III-WILSON-PHYSICAL-CUTS-AND-CONDITIONAL-NOISE-01A2B687.md#L313), [MC parts B–C](III_WilsonCube_TheMovingCollarAndTheCostOfOnePotential_20261227_23797073A7F5.md), [HA §2, §§5–7](III_WilsonCube_HarmonicAlignmentAndSignedPathEnergy_20261227_23797073A7F5.md) and [EX §3](III_WilsonCube_SignedPoissonHistoriesAndInteriorExchange_20261227_23797073A7F5.md) supply the local and exchange constructions. This paper gives the proof of the changes at the longer scale. The analytic estimates are not formalized in Lean.

## 1. Result and normalization

Use either side tuple $(N,N,N,N)$ or $(N/2,N,N,N)$, all periods divisible by four, $j_*=\lfloor\log_2 N\rfloor\ge30$, $1\ll\beta\le\min(j_*+1,\min_i N_i)$. The implicit lower threshold on $\beta$ can depend on any fixed moment order requested. Constants are independent of the volume. Use probability Haar on positive links tilted by $\exp(\beta\sum_p 2\operatorname{Re}U_p)/Z$. With $f=\sum_{p\in\mathcal C}\chi(U_p)/48$ the average of 24 half-traces, $S_r=\mathbb E[f\mid\mathcal E_r]-\mathbb Ef$ reads the exterior of the closed ball of **link bases**. Put $V_r=\|S_r\|_2^2$. The following bounds hold.
$$
 \begin{aligned}
 \|\beta S_r\|_p &\lesssim_p r^{-4}+\beta^{-1}\log(2r)
                      &&(1\le r\le c\beta^{1/4}),\\
 \beta^2 V_r &\lesssim \max\{r^{-8},\,\beta^{-2}\log^2(2\beta)\}
                      &&(r\ge1).
 \end{aligned}                                                     \tag{1}
$$
Here and below $c>0$ is a sufficiently small fixed number. The first line holds for each fixed finite $p\ge2$. In particular the short spatial upper bound is uniform through $c(\beta/\log(2\beta))^{1/4}$. For $s=\lfloor\beta^{1/8}\rfloor$, $X=\beta s^4 S_s$, let $P,Q$ retain the even and odd collars of thickness two starting just beyond $s$. Write $B=I-PQP$ on the first range, $T_t=e^{-tB}$ and $F_B(v)=\|1_{[0,v]}(B)X\|^2$. For a numerical $C$ sufficiently large,
$$
 \boxed{\quad F_B(2/t)+\langle X,T_t X\rangle+
       \|(T_t-T_{2t})X\|^2+t^2\langle BX,T_t BX\rangle
       \ \lesssim\ \frac{\log^2(2\beta)}{\beta},
 \qquad t\ge \exp(C\beta/\log(2\beta)).\quad}                       \tag{2}
$$
Under the physical schedule $\beta=b_j\sim (11\log2/(6\pi^2))j$, $N=2^{1+2j}M$ and $R=\lfloor\delta/(16a_j)\rfloor$, $a_j=\ell/(2^j M)$, this includes every $t\asymp R^2$ eventually, for every fixed $M\ge1$ integral and $\delta,\ell>0$. It gives $V_R=O(b_j^{-4}\log^2(2b_j))$. All four terms in (2) are at the inner normalization. A bound of order $s^8/t^4$ for the squared difference is still much smaller.

## 2. Estimates for deterministic arrays and changes of frame

### 2.1 Setup

Let $n\le c_0\beta^{1/4}$ be a large dyadic length and work in charts of fixed multiple of $n$. Put
$$
 \epsilon=\beta^{-1/2}\lesssim n^{-2},\qquad
 A_l=\epsilon\sqrt l,\quad A=A_n\lesssim n^{-3/2}.
$$
Use $O_p$ for a bound in every fixed $L^p$ norm, with constants allowed to depend on that order. We take finitely increased orders whenever applying Hölder. Any coordinate comb starts at its specified root with a fixed order of signed coordinate legs. Write $g_x$ for the path product, $\widehat U_e=g_x U_e g_y^{-1}$, $Y_i=\epsilon^{-1}\operatorname{Im}(g_{x_i} U_i g_{x_i}^{-1})$. For vectors of face coefficients use $Y(w)=\sum w_i Y_i$. Within distance $O(l)$ of the root the edge cost is $A_l$ by TG (4). Throughout the chart use $A$. The proof there only needs $n^3\lesssim\beta$. The dense slice assertion of HA §2 requires $\beta\ge C n^4$ for the path moments up to order $n$, hence the small $c_0$ including all fixed margins. For higher orders in the mismatch that proof uses ordinary telescoping. It also requires the side hypotheses of §1, which give the actual joint plaquette estimate. These facts justify using TG (6) at the new lengths.

Use the compact lattice Green stencils $v_i^d,b_i^d$ and smoothing $a_d$ of TG §3.1. In spatial sums write $k_\alpha(x)=\langle x\rangle^{-\alpha}$, $\langle x\rangle=1+|x|_\infty$. The stencil entries cost $C k_3$ and their first differences cost $C k_4$, centered at $i$. All derivatives below are the Haar derivatives in TG (5)–(7) including the factor $\epsilon$. For a unit color $b$ and a point stencil in a specified comb, $D_j^d$ has left axis $g_x^{-1} b g_x$ on edge $(x,y)$. When the path ends with that edge reversed, its component is the independent right derivative from $y$. The point identity in that comb is
$$
 2\mathcal P[(b\cdot Y_j)F]=\mathcal P[D_j^d F+S_{j,b}^d F],\qquad
 S_{j,b}^d=2Y_b(a_d*e_j)+\sum_\nu\lambda_\nu b\cdot(H_\nu\times Y_{i_\nu})+J.
                                                                    \tag{3}
$$
Here $e_j$ is the face impulse, $\mathcal P$ is full expectation or the contrast with the exterior as in TG, $H_\nu$ is a neighboring framed link imaginary part or $\epsilon Y_q$, the coefficient mass at $x$ is at most $C k_3(x-x_j)$ within radius $2d+O(1)$, and $J=O_p(d A^2)$. A local connection bound replaces $A$ whenever all the terms lie in that smaller chart. The identity follows from the score and the two orders of three face swaps in MC (B5)–(B6). In particular the remainder has a bound in the true law and will never be differentiated. All differentiations in a conditional contrast are on interior links.

### 2.2 A preliminary point estimate independent of the ambient comb

In any box of radius $O(l)$ in the chart, $1\le l\le n$, choose a point scale $v\asymp\sqrt l$ dyadic. Uniformly in the center $j$ and the orientation,
$$
                         S_{j,b}^v=O_p(l^{-1}).                      \tag{4}
$$
In fact for the smoothing choose a local comb rooted at $x_j$ with a long axis of the face first. Use the paired electric theorem [`exp_square`](LEAN/aperanton/Aperanton/AnnulusMomentsOfThePairedWilsonElectricFieldAtEveryRadius4D.lean#L160) and the corrected profile of TG §3.3 at size $v$. Split by the sign of the transverse spatial coordinate and reflect the inward array as proved there. This is necessary to read each active frame from lower-ranked spatial edges. The two insertions, divided by $-2\epsilon$, have total norm $O_p(v^{-2})$. The second weight difference has $\ell^1$ norm $O(v^{-2})$. Here the frame errors can be charged directly at $O_p(A_v)$ using (4) of TG. Thus the smooth reading costs $O_p(v^{-2}+A_v)$ in this local frame. Rotate the result once by the ambient path to the local root. The remaining discrepancy costs $O_p(v A)$ by telescoping ambient links along the local paths. The other terms in (3) cost $O_p(vA)$ as well. Since $v A\lesssim l^{-1}$, this proves (4) directly, without a prior estimate for a large array.

### 2.3 Derivatives of the frame corrections

Fix a deterministic array on one orientation, supported in an $O(l)$ box, $|w_i|\lesssim l^{-4}$. A preliminary estimate is
$$
                  \|Y(w)\|_p\lesssim_p l^{-3/2}+lA .                \tag{5}
$$
Use the slice calculation in TG (6), with positive paths on each slice from its lower corner, then rotations and the crude frame error. This works for every deterministic choice of signs. In particular it is uniform after multiplying the entries by arbitrary bounded deterministic coefficients.

We describe a class of matrices $M_i$ for which a better estimate applies to the correction $\sum w_i M_iY_i$. Use any path with a bounded number of straight legs and length $O(l)$ from $z$ to $x_i$, preceded by the ambient path to $z$, and compare its rotation with the ambient path to $x_i$. In ambient coordinates the relative group element is the product of the framed links on the short path. Its adjoint minus identity is $O_p(lA)$. The same holds for sums with deterministic coefficients of bounded total absolute mass at each $i$, and for the inverse relative rotation minus identity. For the comparison between two rooted combs sharing a root, both taken within distance $O(l)$ of it, the same statements hold with $A_l$.

For every point derivative **in the ambient comb**, on any Cartesian axis and at any size used here, the derivative of such a matrix is
$$
                    D_j^v M_i=\epsilon K_{ji}+O_p(\epsilon l A)       \tag{6}
$$
with deterministic matrices $K_{ji}$ of bounded size. Indeed differentiate the prefix, each path occurrence and the final inverse path. The absolute sum of the coefficients $v_j^v$ over all legs is bounded by summability of $k_3$ on a line. In the leading part every conjugation by a framed prefix is the identity and each signed coefficient is deterministic. Replacing that prefix rotation costs $O_p(lA)$, including a reversed edge or inversion of the rotation. The prefix along the ambient tree has identity framed transport. This proves (6) with its local version, also for bounded sums whose coefficients are fixed before sampling the links.

For a scalar component $W$ of $\sum_i w_i M_iY_i$, suppose $\|M_i\|_p\lesssim_p D_*$ and (6) holds, with $lA$ replaced in the error by the applicable path bound $E_*$. Using (5) on the deterministic term in (6) gives
$$
 \|D_j^v W\|_p\lesssim_p
 K_*=\epsilon(l^{-3/2}+lA+E_*)+
 D_*\big((1+\log(2l))l^{-4}+A l^{-3}+\epsilon\big).                \tag{7}
$$
The terms in the last parentheses come from $d v_j^v$, the rotated-axis error bounded by $A k_3$ and the change of the path to a face. Sum $k_4,k_3$ against $|w|$ for the first two. In the root neighborhood replace $A$ by $A_l$.

Now expand one factor in an even moment of $W$ and use (3) with $v\asymp\sqrt l$ in the ambient comb. On the right the derivative of $M_i$ is bounded by $C_p\epsilon$, the point coefficient costs $O_p(l^{-1})$ by (4), and the derivative on each other factor uses (7). Exactly as in TG (8), Hölder and a quadratic inequality give
$$
                  \|W\|_p\lesssim_p\epsilon+D_*/l+\sqrt{D_*K_*}.     \tag{8}
$$
In particular $D_*=E_*=l A\lesssim l^{-1/2}$ gives $K_*\lesssim l^{-5/2}$ and $\|W\|_p\lesssim_p l^{-3/2}$.

### 2.4 Three consequences

**Arbitrary dense readings.** In the slice proof of (5), first align each positive lower-corner path by the ambient path to that corner. Sum the slice norms $O_p(l^{-5/2})$ over $O(l)$ slices. The remaining difference is one array of the form in (6)–(8), since the summation box and the corner-to-site legs have diameter $O(l)$. Consequently
$$
                            \|Y(w)\|_p\lesssim_p l^{-3/2}.           \tag{9}
$$
This holds for a box anywhere in the chart. The same bound holds if $Y_i$ is acted on by a bounded deterministic sum of relative rotations from §2.3, since the constant terms use (9) and their errors use (8).

**Smooth reading in its own plane.** In a comb with a long direction of the face first, within $O(l)$ of its root, one has
$$
                         \|Y(a_l*e_i)\|_p\lesssim_p l^{-2}.          \tag{10}
$$
Repeat the paired construction in §2.2 at $l$. Here the two frame corrections must be integrated. Each is a bounded path of one or two framed edges, by TG §3.3, so $D_*=A_l$, $E_*\lesssim l A_l$ in (6)–(7). Hence $K_*\lesssim l^{-5/2}$ and $D_* K_*\lesssim l^{-4}$. Equation (8) pays $O_p(l^{-2})$ as required. The rank condition used on the inward spatial part is secured by reversing the actual edge and its face. Replacing a site frame alone by a neighbor's frame would fail this estimate.

**A smooth reading deep in the array.** Let $u\asymp n^{3/4}$ be dyadic. Uniformly for all orientations and centers in the chart,
$$
                       \|Y(a_u*e_j)\|_p\lesssim_p n^{-3/2}.          \tag{11}
$$
Use (10) at the center $j$ with a local comb. Rotate it by the ambient path to that center. For the correction (8) applies with $l=u$ and $D_*=E_*=uA\lesssim n^{-3/4}$. In (7) one gets $K_*\lesssim n^{-11/4}$, so both $D_*/u$ and $\sqrt{D_* K_*}$ are at most $C n^{-3/2}$. Alternatively (9) alone for the correction would be too weak at $u$.


## 3. Point derivatives in a different comb

Root both combs at the base of the observed face. Superscripts $1,2$ specify the comb, and $R_x=\operatorname{Ad}_{g_x^1(g_x^2)^{-1}}$ sends second-frame vectors into the first. Thus $Y_i^1=R_{x_i}Y_i^2$. Within distance $O(l)$ of the root one has
$$
 \|R_x-R_y\|_p\lesssim_p |x-y|_1 A_l,\qquad
 \|D_j^d R_x\|_p\lesssim_p\epsilon
       \sum_{e\in\pi_x^1\cup\pi_x^2} k_3(x_e-x_j).                  \tag{12}
$$
The first inequality follows by comparing the same original link in the two frames, then following a short path. In the second sum count occurrences. It is the product rule along the two paths, valid for a derivative in comb 2. A constant-order neighborhood of each path may be used below.

Fix a first-frame unit vector $a$, $H$ a first-frame connection factor in (3) within bounded distance of $i$, and $b$ a Cartesian unit vector of the second frame. Write $R_i=R_{x_i}$ and
$$
 h_b=a\cdot(H\times R_i b),\qquad
 F=Y_a^1(w_l+w_{2l}),\qquad w_l=a_l*e_{p_0}.
$$
Here $i$ is within $O(l)$ of the common root. For a derivative at $i$ in frame 2 with axis $b$,
$$
                         \|D_i^d h_b\|_p\lesssim_p\epsilon A_l.      \tag{13}
$$
To check this, write the derivative of a first-frame path as the sum of its signed edge coefficients times the axes $R_{x_e} b$. This uses the base of the **positive** link even for reversed tree steps. Replace these axes by $R_i b$. The cost is $O_p(A_l)$ before the factor $\epsilon$, because $\sum_{e\in\pi} k_3(x_e-x_i)(1+|x_e-x_i|)\lesssim1$ on a bounded number of legs. For a nearby link or face the same estimate holds on its bounded local stencil. The remaining derivative of $H$ is a multiple of $R_i b$ up to $O_p(\epsilon A_l)$ by the quaternion product rule. The parallel part disappears against $R_i b$. For the derivative of $R_i$ itself use (12) and $H=O_p(A_l)$. This proves (13), including $H=\epsilon Y_q^1$. At a general center $j$, without any cancellation,
$$
 \|D_j^d h_b\|_p\lesssim_p\epsilon\sum_{e\in\Gamma_i} k_3(x_e-x_j), \tag{14}
$$
where $\Gamma_i$ consists of a bounded number of segments and local edges. This follows by differentiating every occurrence, including the change of comb in $h_b$.

The derivative on the smoothed factor at any center $j$, any axis $b'$ of frame 2, has the form
$$
 D_j^d F=(a\cdot R_i b')\langle d_{\rm lat}v_j^d,w_l+w_{2l}\rangle
                       + O_p(E_l),\qquad
 E_l=A_l(1+\log(2l))l^{-3}+\epsilon l^{-3/2}.                       \tag{15}
$$
Here $d_{\rm lat}$ means the exterior derivative, and the superscript $d$ is the smoothing length. To prove (15), for a face in the array first replace all its local axes by the rotation at its base. The cost against the array is $O_p(A_l l^{-3})$ by the inverse cube bound. Replacing the rotation at its base by $R_i$ in the leading contact costs $O_p(l A_l(1+\log(2l))l^{-4})$ by (12) and the inverse fourth power. The remaining path term differentiates the path of comb 1 to each face base. It is a sum of cross products with $Y^1$ using the coefficients $\pm v_j^d(e) R_{x_e} b'$ along that path, times $2\epsilon$. Their absolute scalar coefficient sum is bounded at each face. In frame 1 the matrices $R_{x_e}$ are inverse relative rotations of paths from the common root, with both paths in the $O(l)$ box. The last assertion of (9), applied with these deterministic signed coefficients, costs $O_p(\epsilon l^{-3/2})$. This proves (15). In particular the random rotation in the derivative of the path was included before taking its norm.

## 4. The conditional proof

Take $r$ sufficiently large, $r/128<n\le r/64$, and first consider $n\le c_0\beta^{1/4}$. Use $\mathcal P=\mathbb E[\cdot\mid\mathcal E_r]-\mathbb E$. Repeated applications of (3) below are separate uses of integration by parts inside one conditional integral. The stencils that are varied stay within $4l+2n+2u+2v+O(1)<r$ of the cube center for $l\le n/2$, $u\asymp n^{3/4}$ and $v\asymp n^{1/2}$ dyadic. Take $u,v\le n$ throughout. The bounded operator estimate $\|\mathcal P G\|_p\le2\|G\|_p$ is used after the identities.

**First differentiation.** At $p_0$ use the comb with a long direction of its plane first. Telescope from $w_1=e_{p_0}$ to $w_n$ as in TG §4. At a doubling, $F$ in §3 costs $O_p(l^{-2})$ by (10), and the contrast of the squared difference in the sense $Y_a^1(w_l)^2-Y_a^1(w_{2l})^2$ is given by TG (5) divided by two. The deterministic derivative contact is killed by the contrast. The parallel derivative remainder and the quadratic connection remainder cost
$$
 C_p(A_l^2 l^{-3}+A_l^2/l).
$$
This uses only connection factors near the root. The sum of these prices is at most $C_p\epsilon^2\log(2n)$. What is left consists of terms with total absolute coefficients $O(l)$ and integrands $a\cdot(H\times Y_i^1)F$.

**Second differentiation.** Choose the second comb with a long direction of the plane of $i$ first, with the same root, separately for each such term. Write $a\cdot(H\times Y_i^1)=\sum_b h_b(b\cdot Y_i^2)$ and use (3) at $i$ with size $n$ in the second comb. Retain the sum over the three axes. The leading derivative contact from (15) has coefficient
$$
                  \sum_b h_b(a\cdot R_i b)=a\cdot(H\times a)=0 .
$$
The same frame is used for all three axes of this sum. Equation (13) bounds the derivative of $h_b$. The smoothed term is now $O_p(n^{-2})$ by (10), and $J=O_p(n A^2)$. Including the first coefficient mass, the cost apart from the new linear terms is
$$
 C_p l\left[\epsilon A_l l^{-2}+ A_l E_l+
          A_l(n^{-2}+n A^2)l^{-2}\right].                          \tag{16}
$$

**Third differentiation.** The new terms, for each original index, have integrands $h_b h'_j (b'\cdot Y_j^2) F$ with $h'_j=b\cdot(H'_j\times b')$ and coefficients bounded in site mass by $C k_3(x_j-x_i)$, total $O(n)$. Use (3) in the second comb at $j$ with size $u\asymp n^{3/4}$. For $d_j=|x_j-x_i|_\infty$,
$$
 \|h'_j\|_p\lesssim_p\epsilon(\sqrt l+\sqrt{1+d_j}),\qquad
 \|D_j^u h'_j\|_p\lesssim_p\epsilon A .
$$
The derivative uses axis $b'$ so its parallel part cancels. For the derivative of the first factor retain the local size of $h'_j$. From (14),
$$
 \sum_j|\lambda'_j|\|(D_j^u h_b)h'_j\|_p
                  \lesssim_p\epsilon^2(\sqrt l+1).                 \tag{17}
$$
Indeed $k_3*k_3\lesssim k_2$, $k_{5/2}*k_3\lesssim k_{3/2}$ by splitting into balls of half the separation and outer dyadic shells. Both are summable on every leg of $\Gamma_i$. The same two convolutions, using $k_4\le k_3$ for the derivative contact in (15), give
$$
 \sum_j|\lambda'_j|\|h'_j\|_p
       |\langle d_{\rm lat} v_j^u,w_l+w_{2l}\rangle|
              \lesssim_p \epsilon(\sqrt l\,l^{-2}+l^{-3/2}).
$$
Here each inverse power was summed against an array of diameter $O(l)$ and height $O(l^{-4})$. For the remainder of (15) one can use $A$ and the entire mass $O(n)$. The smooth term in (3) now uses (11). Thus, excluding its new linear terms, the total cost at this differentiation is at most
$$
 C_p l\left[
 A_l n A (n^{-3/2}+u A^2)l^{-2}
 + n A_l\epsilon A l^{-2}
 +\epsilon^2(\sqrt l+1)l^{-2}
 + A_l\epsilon l^{-3/2}
 +n A_l A E_l
 \right].                                                          \tag{18}
$$

**Fourth differentiation.** In each remaining term there is an extra factor $h''_k=b'\cdot(H''_k\times b'')$ and one component $b''\cdot Y_k^2$. For each $j$ the $k$ coefficients have site mass bounded by $C k_3(x_k-x_j)$ and total mass $O(u)$. Apply (3) at $k$ with size $v\asymp\sqrt n$ and axis $b''$ in the second comb. The **whole** $S_{k,b''}^v$ costs $O_p(n^{-1})$ by (4). The derivative on $h''_k$ costs $\epsilon A$ by parallel cancellation. For each fixed $j$ the derivative on $h'_j$ costs $C_p\epsilon$ after summing the $k$ coefficients, since the line estimate (14) holds for its own paths and $k_3*k_3$ is summable along a line. The same bound holds on $h_b$ with its paths fixed at $i$. The leading contact in (15) costs $O(l^{-2})$ after the $k$ sum, uniformly in $j$. Here one may use $A$ for both later connection factors. These contributions give
$$
 C_p l\left[
 n u A_l A^2(n^{-1}+\epsilon)l^{-2}
 + n\epsilon (A_l A+A^2)l^{-2}
 + n A_l A^2 l^{-2}+ n u A_l A^2 E_l
 \right].                                                          \tag{19}
$$
This closes the expansion without differentiating a remainder, truncating a field or replacing a conditional measure.

**Summing the estimates.** The dyadic sums obey
$$
 \sum_l A_l/l\lesssim\epsilon,\qquad
 \sum_l l A_l E_l\lesssim \epsilon^2\log(2n),
$$
since the two terms of the latter sum are bounded by $C\epsilon^2((1+\log(2l))/l+1)$. The fourth term in (18) after multiplication by $l$ costs $C_p\epsilon^2$ per doubling. For the other terms use
$$
 nA^2\lesssim n^{-2},\quad n A(n^{-3/2}+u A^2)\lesssim n^{-2},\quad
 n u A^2\lesssim n^{-5/4},\quad nA\lesssim1 .
$$
For example $n\epsilon A^2\sum l^{-1}\lesssim \epsilon n^{-2}$ pays the derivative on $h_b$ in (19). Thus the total price is $O_p(\epsilon^2\log(2n)+\epsilon n^{-2})$, with $\epsilon n^{-2}\lesssim n^{-4}$. The final squared reading costs $O_p(n^{-4})$ by (10). Use the exact trace correction and one-face estimate as in TG §4, of cost $O_p(\beta^{-1})$, sum the three axes, and then all 24 faces with coefficient $-1/48$. Bounded radii follow from the same one-face estimate. This proves the first assertion of (1). For the second, stop at an integer of order $(\beta/\log(2\beta))^{1/4}$ and use nesting. No statement about the exterior law being Gaussian occurs in the argument.


## 5. Charging failed exchanges to successive predictors

### 5.1 A frame at the larger scale

Let $s< m\lesssim(\beta/\log(2\beta))^{1/4}$. For any $s\le d\le m$ take an ordinary positive corner comb with ample chart margins of order $d$ around the box of radius $d$. Fix the constant so the estimates above apply to this enlarged chart. We need a frame $g^c$ satisfying
$$
                        \|1-U_e^c\|_p\lesssim_p\epsilon              \tag{20}
$$
on that box and a fixed additional margin, including the paths joining fixed boundary vertices. Here the claim is about the ordinary law. The frame is allowed to depend on the full input.

Here are details because a uniform array bound on a single large shell would not suffice. Use the compact one-form decomposition of HA §5 with $\alpha_e=\operatorname{Im}\widehat U_e$, $A_d=\sqrt d\,\epsilon$ and smoothing length $d_0$ dyadic of order $d$. One has $d_{\rm lat}\alpha=\epsilon Y+O_p(A_d^2)$ by expansion of the four framed links. Write
$$
 \alpha=d_{\rm lat}\phi_0+
 d_{\rm lat}^*(g_{d_0}^{\rm G}*d_{\rm lat}\alpha)+a_{d_0}*\alpha .
$$
Here $\phi_0=d_{\rm lat}^*(g_{d_0}^{\rm G}*\alpha)$ and the kernels act on base coordinates. Estimate $d_{\rm lat}^*(g_{d_0}^{\rm G}*Y)$ on one edge by dyadic shells $h$ of the inverse cube. Each shell has entries bounded by $C h^{-3}$ on a box of radius $O(h)$, so (9) costs $C_p h^{-1/2}$, summable over dyadic $h$ starting at one. The bounded inner stencil uses one-face moments. This is why (9) allowed boxes away from the root. The error costs $O_p(d A_d^2)$ by the full kernel mass.

Let $\phi_1$ be the path sum of $a_{d_0}*\alpha$ from a fixed corner by coordinate legs. Its gradient differs from that field by the sum of $O(d)$ smoothed curls on the ribbons between consecutive coordinate paths. By (9) this costs $O_p(d(\epsilon d^{-3/2}+A_d^2))$. Thus $\phi=\phi_0+\phi_1$ has norm $O_p(d A_d)$, gradient $O_p(A_d)$, and $\alpha-d_{\rm lat}\phi=O_p(\epsilon+d A_d^2)=O_p(\epsilon)$. Left multiply the comb frame by $\exp(\phi_x)$. The quadratic error on an edge is $O_p(d A_d^2)$ by the difference estimate for two exponentials of imaginary quaternions in HA (7). Since $d^2\epsilon\lesssim1$, this proves (20).

### 5.2 One exchange

Take two independent conditional completions given the same exterior $w$ of radius $d$ with its true marginal. Each completion integrates $4(2d+1)^4$ SU(2) links. Together their conditional normalizer is $Z_d(w)^{-2}$ multiplying the two unnormalized weights. The shared marginal is $e^{\beta A_{\rm out}(w)}Z_d(w)/Z$ times exterior product Haar. The frames in (20) are auxiliary. Align at the common high corner by left multiplying the primed frame by a constant. On the boundary of $[-d,d+1]^4$ the relative frame $h$ is fixed by the two frames. The low incoming endpoints belong to this boundary. Only $[-d+1,d]^4$ is free.

As in EX §3.1, exterior-base paths with lengths $O(|b-b'|_\infty)$ join distinct boundary vertices. Reverse traversals use the fixed positive edge. The marginal estimate (20) and the equality of the original path products give
$$
 \|h_b-h_{b'}\|_p\lesssim_p \epsilon |b-b'|_\infty .
$$
Let $\mathcal D_d$ be the squared Dirichlet energy of the harmonic extension of $h$ in $\mathbb R^4$, counting each unoriented graph edge once. Then
$$
 \|\mathcal D_d\|_{p/2}\lesssim_p d^4\epsilon^2,\qquad
 \Pr\{\max_b |h_b-1|>1/2\}\lesssim_p d^3(d\epsilon)^p.              \tag{21}
$$
For the first inequality use the competitor of HA §6.2. At depth $k$ its boundary weights are proportional to $(4-|x-b|_\infty/k)_+$, with normalizer comparable to $k^3$. Neighboring averages have difference coefficients of total absolute mass $O(1/k)$ supported at mutual distances $O(k)$. Subtract a common boundary value. Each edge difference costs $O_p(\epsilon)$, including the boundary. Sum the squares over $O(d^4)$ edges and minimize. The second estimate is the union bound at the aligned corner. On the cap, radial normalization increases the energy by at most $(8/7)^2$ since the scalar component is at least $7/8$ by the maximum principle. This step makes no assertion on topology off the cap.

Use a threshold $z_d=m/d$. Require the cap and require the sum of $\mathcal D_d$ and **all** squared edge deviations in the two frames in the exchange box and fixed neighboring layers to be at most $z_d^2 d^4\epsilon^2$. By (20)–(21) and Minkowski the price of failure for any fixed $p\ge4$ is
$$
 q_d\le C_p[(d/m)^p+d^3(d\epsilon)^p].                              \tag{22}
$$
A maximum bound on all the individual edge deviations would instead lose the number of edges in the first term. The right side may exceed one in the last step. No lower bound on the success probability is needed.

Use the normalized extension on free vertices, identity site change elsewhere, with independent Haar balls of radius $\epsilon$ at the free vertices as in EX §3.1. The change $\gamma_x=g_x^{-1}G_xg'_x$ agrees with the identity on the boundary and leaves every exterior link fixed. Exchange the two interiors through successive layers of base distance. At any splice and on success the sum of the output deficits on mixed faces in the two fields is at most $C(z_d^2 d^4+d^3)\epsilon^2$. Indeed each mixed deficit is bounded by four times the sum of its squared edge deviations. Perturbed deviations are controlled by original deviations, the normalized extension gradient and the radius of the Haar balls. Each edge has bounded incidence. Unmixed terms are permuted, and input deficits are nonnegative. Thus the **one-sided** comparison on invariant tests has log cost at most
$$
                  L_d\le C(z_d^2 d^4+d^3\log(2\beta))\le C' m^4    \tag{23}
$$
when $m\asymp(\beta/\log(2\beta))^{1/4}$. The logarithmic term pays for at most $C d^3$ small-ball densities on a layer of fixed thickness. For precision, integrate over fixed gauges, with success and ball indicators held until the action price is taken. Changes away from this layer do not affect the invariant test or the mixed character. Haar preservation of the fixed gauge and swap leaves the two conditional normalizers unchanged. Drop the indicators on the output side and integrate out the other completion, as in EX (7). The comparison concerns actual links and satisfies all cube constraints. The harmonic minimizer alone would not be a density comparison.

### 5.3 The summation, with the original two masks

Choose $d_0=s$ in this subsection and recursively let $d_{i+1}$ be the least integer $\ge 2d_i$ congruent to $s$ modulo four. Stop at the last $m=d_J\le c'(\beta/\log(2\beta))^{1/4}$. Eventually $J\ge1$, $m$ is comparable to this threshold and $2d_i\le d_{i+1}\le3d_i$. Put $X_i=\beta s^4 S_{d_i}$, so $X_0=X$. Every $X_i$ is $P$-fixed by the true collar property. For $d=d_{i+1}$ the endpoint weight in the exchange of §5.2 is now $(X_i(U)-X_i(U'))/2$. By nesting $\mathbb E[X_i\mid\mathcal E_d]=X_{i+1}$. With $D=P(I-Q)$, EX (8) gives
$$
 X_i-X_{i+1}=D J_i+e_i,\quad
 \|J_i\|\le2(d+1)e^{L_d/2}\|X_i\|,\qquad
 \|e_i\|\le2\|X_i\|_4 q_d^{1/4}.                                    \tag{24}
$$
Indeed against an invariant $P$-fixed test only $P$-retained layers can change the test, and there its $Q$ projection is unchanged. Push the successful signed weight along the two adjacent splices with opposite signs, average over the site gauges and use (23) and Cauchy to obtain the current. On failure use Hölder at the two endpoints **before** the layer sum. There is no tensor product of the different exchanges and no assumption of mixing between them.

By (1), $\|X_i\|_4\lesssim(s/d_i)^4$ up to $m$. In (22) take, for example, $p=32$. Then
$$
 \begin{aligned}
 \sum_{i<J}\|e_i\|&\lesssim
 \sum_{d=d_{i+1}} (s/d)^4\big[(d/m)^8+d^{3/4}(d\epsilon)^8\big]\\
 &\lesssim (s/m)^4[1+m^{3/4}(m\epsilon)^8]\lesssim(s/m)^4 .
 \end{aligned}                                                       \tag{25}
$$
The sum is geometric toward its upper end. The cost of the last failures is paid at the **previous predictor's** size. A single exchange charged at $X_0$ would not prove (25). We have constructed
$$
 X=D J+E,\qquad
 \|J\|\le \exp(C_1m^4),\quad
 E=X_J+\sum_{i<J}e_i,\quad \|E\|\lesssim(s/m)^4 .                    \tag{26}
$$
This is a first-difference representation. All currents use the same $P,Q$ and one Wilson law even though the conditional pair experiments vary with $i$.

For $g=BX$ use the exact charge $g=P\beta s^4(S_s-S_{s+2})$. There is a signed calculation at both ends. Put $g_E=BE$, $g_J=BDJ$ and $w=2t+x+y$. Then
$$
 \begin{aligned}
 \|(T_t-T_{2t})X\|^2
   &=\int_0^t\!\!\int_0^t\left[
          \langle g_E,T_w g_E\rangle+2\langle g_E,T_w g_J\rangle
                     +\langle g_J,T_w g_J\rangle\right]\,dx\,dy .
 \end{aligned}                                                       \tag{27}
$$
This is TG (3) applied **before** estimating any lag, so the double difference of the actual alternating-update histories has already been taken. Since $DD^*=B$, the norm $w\|T_{w/2}g_J\|$ is bounded by $C w^{-1/2}e^{C_1m^4}$, using $w b^{3/2}e^{-wb/2}$. For $g_E$ use $w b e^{-wb/2}$ to obtain $C(s/m)^4$. The cross term in (27) is bounded by their product times $2/w^2$. For the undifferenced return and the bottom use $e^{-tb/2}\sqrt b$ and $1_{b\le2/t}\sqrt b$ on the current, both bounded by $C/\sqrt t$. At the times in (2) these current contributions are bounded by $C(s/m)^4$ in norm upon increasing the constant in the time exponent. Since $(s/m)^8\lesssim \log^2(2\beta)/\beta$, this proves (2), including the undifferenced interval. The bound for $F_L(1/t)=F_H(1/(2t))$ follows from TG (2).

## 6. Remaining signed response

In the full cube and half-period rectangle the two calculations have distinct marginal laws and normalizers. For [the common slab density](DOCS/WILSON_SIGNED_WINDOWS_AND_TRANSFER_PURITY_20261227_615C4A_6F42.md#L507) $D_{\rm slab}$ with cuts outside $I_m$, $\langle D_{\rm slab}-1,X_i-X_{i+1}\rangle_h=0$ for every step by nesting. The common exterior tilt is used once. Consequently
$$
 |\langle D_{\rm slab}-1,S_s^h\rangle_h|
 \lesssim\|D_{\rm slab}-1\|_{2,h}\,\beta^{-2}\log(2\beta).
$$
The identity with the signed complete-star observable in [the Ward paper §3](DOCS/WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md) concerns a projected response and does not replace the predictor in (27). The four-dimensional volume in the derivative of the partition ratio is still present.

At fixed physical separation the sparse restriction of the variance inherits (1) by $|V_R-p_S V_R^S|\le4(1-p_S)$ and $1-p_S\le(2M)^4 e^{-3R^4/2}$ from MC (S5). No claim about the masks under restriction is needed. The remaining test in TG §6 is to bound the charged return by $C s^8 t^{-6}$ at twice the dyadic times and to pay the independent terminal return at order $s^8 T^{-4}$, with the stated running factors for the running version. Equation (27) gives only $C\log^2(2\beta)/(\beta t^2)$ for the charged return itself. At $T\asymp 4^j$ the residual cost in (26) still exceeds the required physical accuracy. Neither a vanishing zero atom nor a small contribution of the exchanged part can remove the remaining charge.
