# Entropy of the two growing Wilson heads before and after projection

27 December 2026. Paper proof. The normalization is the finite full-trace Wilson probability throughout. The calculation identifies a bulk term in the two relative entropies that are subtracted to form the contact entropy. Its cancellation does not give a fixed contact price.

Use these equations and source pins under `LEAN/aperanton`.

* [E (1)–(2)](ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md#L9), [ring (12)–(13)](ContactEntropiesFromWilsonStripsInAnAnnulus4D.md#L167) at `34af929792045badd73e408e0a35fc22c7490bbe`.
* [S (12)–(16)](SphericalTransportAndTheProjectedWilsonScore4D.md#L155) at `84e48a50134b597d92572511f0bce8e3d4904718`.
* [Stopped rows §§3–5](StoppedRoughRowsAndDivergenceOfTheSignedWilsonScore4D.md#L63) at `2c1824f3e619b8eb9c388961ddaf9c0819f1bcde`. The smaller exceptional event there has an integrated price for endpoint comparisons. The identities below use uncut normalized contact densities.

## 1. Statement

Take $N,R,\beta$ on E §1's physical sequence, at fixed head $h=(1,k,l)$ with $(k,l)=(1,2)$ or $(2,3)$, sign $\epsilon=\pm1$, fixed $c_h>0$ and fixed $0<\delta\le r_*$. In particular $N>8R+8$, $4\mid N$ and
$\beta=c_1\log R+O_\delta(\log\log R)$ with $c_1=11/(6\pi^2)$. All assertions are for sufficiently late cutoffs, uniform in placement, exterior and contact. The constants in the errors may depend on the fixed parameters. Set
$$
 M=\lfloor R/2\rfloor+1,\quad d=M^4,\quad \lambda=32R/c_h,\qquad
 Y=\epsilon\sum_{v\in z+\{0,\ldots,M-1\}^4}E_h(v),\quad F=16d-Y .
$$
Here $E_h$ is the raw electric field paired with the difference of the transported and present magnetic fields as in E (1). The source in that equation is
$S=\lambda(16d-\epsilon d\,\mathsf W E_h(0)-F)$.
Use $C$ for all links based at radius $\lfloor3R/5\rfloor$ and $y$ for the exterior beyond $\lfloor4R/5\rfloor$. In $\nu_y$ fill through that latter radius with ordinary Wilson weights. Define $y_*$ as a maximizer of $\nu_y e^S$ for this sign. Put $\nu_*=\nu_{y_*}$, $D_y=B_y-B_{y_*}$ for the change in crossing log weights, and
$$
 d\nu_t=\frac{e^{(1-t)S+tD_y}}{\nu_* e^{(1-t)S+tD_y}}\,d\nu_*,
 \quad A=D_y-S,\quad
 g_t=\frac{d\nu_t^C}{d\mu},\qquad \mu=\nu_*^C .                          \tag{1}
$$
Thus $\nu_0$ is tilted at the anchor and $\nu_1=\nu_y$. The two contact densities are $T,f_y$ of E, with $r_y=\mu(T f_y)$ and $o_y=\mu\min(T,f_y)$. $D_y$ is constant on a source patch for fixed other links. The estimates of §§2–5 are independent of the maximizing property.

There exists a finite deterministic number $e_{h,\epsilon}$ such that, for any fixed $\rho_0>0$ and $c>0$, uniformly for $R^{\rho_0}\le w\le cR$,
$$
 -\log \mathbf E_{\rm base} e^{-wF}
   =3d\log w+\beta e_{h,\epsilon}d+O(d\log\log R).                         \tag{2}
$$
The base can be the ordinary filling at either boundary, with or without $C$ fixed at any specified value. It can include any interpolated boundary factor $e^{tD_y}$ with its own denominator. Even conditioning on all links outside the source cube's internal edges works. The constants are
$$
 e_{112,\epsilon}=4,\qquad 8-2\sqrt2\le e_{123,\epsilon}\le8.               \tag{3}
$$
For F123 we give a convergent finite-box variational specification, with error $O(1/n)$ for cell side $n$. The coefficient of $d\log w$ comes from two independent quaternion coordinates per site under the **reference** product Haar measure. Dropping the Wilson energy in (2) would change the leading answer.

In particular both the full endpoint KL and the hidden KL at **every** contact have the same leading term
$$
 \begin{aligned}
 D(\nu_0\Vert\nu_1)&=(3+c_1 e_{h,\epsilon})d\log R+O(d\log\log R),\\
 D(\nu_0(\cdot\mid C=c')\Vert\nu_1(\cdot\mid C=c'))
   &=(3+c_1 e_{h,\epsilon})d\log R+O(d\log\log R).
 \end{aligned}                                                           \tag{4}
$$
The second line must be integrated against $g_0\,d\mu$ for the KL chain rule. Section 6 identifies the signed cross-time term exactly and gives a surface-size comparison. Neither error in (4) is of the size needed for the physical gap argument.

## 2. The source cube and its Haar coordinates

Translate $z$ to zero. Let $\Lambda=\{0,\ldots,M\}^4$ and let $\mathcal Q$ sum $|1-U_p|^2=2-2\operatorname{Re}U_p$ over all faces with vertices in $\Lambda$. All source links are internal edges of $\Lambda$, including the transporters and top faces. At most $C M^3$ other faces meet these edges, since such a face touches a boundary vertex. Dropping them changes a log ratio of normalized positive integrals by at most $C\beta M^3$. This is uniform with all noninternal links held. The ordinary internal denominator after shifting the constants out is between
$\exp[-C d(1+\log\beta)]$ and one. For the lower bound use product caps of radius $\beta^{-1/2}$ about the identity. Each cap has normalized Haar mass at least $b_0\beta^{-3/2}$, $b_0=8/(3\pi^3)$, and each internal chord is at most $4/\sqrt\beta$. There are at most $C d$ edges and faces. These two costs are within the error in (2).

For the internal integrals fix time gauge by transporting each spatial slice along its time columns from slice zero. At fixed time links, spatial Haar is unchanged by the left and right multiplications. The time links become one and the remaining integrand, including $F$, is unchanged by gauge invariance. This step is made **after** pricing the crossing weights. It is not a gauge change of the held exterior.

At spatial base $x\in\{0,\ldots,M-1\}^3$ in that gauge denote the spatial links on slice $j$ by $U_i^j(x)$. Define
$$
 A_j(x)=U_1^{j+1}(x)U_1^j(x)^{-1},\qquad B_j(x)=U_{kl}^j(x).
$$
For the $M$ temporal transitions the source uses the electric $A_j$, present $B_j$ and next $B_{j+1}$. Under product Haar all $A_j(x)$, $0\le j<M$, and $B_j(x)$, $0\le j\le M$, are mutually independent Haar. Indeed along each time column of direction-1 links keep the initial link, and change successive coordinates to their increments. For the magnetic faces condition first on all links other than direction $l$. Along each increasing $k$ line a magnetic face determines the next $l$ link by
$$
 U_l(x+\hat k)=U_k(x)^{-1} B(x) U_l(x) U_k(x+\hat l).                   \tag{5}
$$
This is a triangular change with a Haar isometry at each step. The magnetic coordinates have joint product Haar law independent of the given other directions, also when $k=1$. Unused links are integrated out. The assertion does not apply to the restored Wilson law.

At each site the two nonnegative losses are $8(1-\sigma\,\operatorname{Im}A\cdot\operatorname{Im}B)$ for $(\sigma,B)=(-\epsilon,B_j),(\epsilon,B_{j+1})$. Each equals
$$
 4\left(|\operatorname{Im}A-\sigma\operatorname{Im}B|^2+
                 (\operatorname{Re}A)^2+(\operatorname{Re}B)^2\right)
 \ge 2|A-\sigma B|^2 .                                                    \tag{6}
$$
Thus $F\ge0$. For each $x$ the variables form a path
$B_0,A_0,B_1,A_1,\ldots,A_{M-1},B_M$.
Successively integrating leaves and using $\int e^{-2w|q-p|^2}dq\le Cw^{-3/2}$ for any unit $p$ gives
$$
 \int e^{-wF}dU\le (C w^{-3/2})^{2d}.                                     \tag{7}
$$
For the one-link integral use Haar angle density $(2/\pi)\sin^2\theta$ and $|q-p|\ge2\theta/\pi$. This counts the repeated magnetic face only once as a variable. The chain has two constraints per transition.

## 3. The Wilson energy near saturation

For F112 the electric and magnetic faces in (6) contribute at least $4d-C\sqrt{d F}$ to $\mathcal Q$ by Cauchy, counting the present magnetic face once. There is an exact saturation with these two contributions equal to $4d$ and other internal costs $O(M^3)$. Use the quaternion circle with angles denoted by their real arguments, modulo $2\pi$. Put
$$
 a_j(x)=(-1)^{j+x_2}\pi/2,\qquad
 \theta_1^j(x)=-a_j(x)/2+\mathbf 1_{\epsilon=-1}\pi x_2,\qquad
 \theta_2=\theta_3=0 .
$$
The electric angle is $a_j$. The 12 angle is $-a_j-\mathbf1_{\epsilon=-1}\pi=-\epsilon a_j$ modulo $2\pi$ and the next angle has opposite sign. This checks the two head signs separately. Set $e_{112,\epsilon}=4$.

For F123 define a cell with $n^3$ spatial vertices in each of two slices, $n\ge2$. Use temporal identity and free spatial edges in the two slices $U,V$. Its energy is the sum of the three types of temporal deficits between corresponding edges and half of each slice's spatial energy. At bases in $\{0,\ldots,n-2\}^3$ impose exactly
$$
 A=V_1 U_1^{-1}\ \text{pure imaginary},\qquad B_U=-\epsilon A,\qquad
 B_V=\epsilon A .                                                         \tag{8}
$$
Here $B$ is the 23 face. Write $e_n$ for the minimum energy divided by $n^3$. This compact constrained set is nonempty. In the same circle take $a_j(x)=(-1)^{j+x_2}\pi/2$, $\theta_1=-a_j/2$, $\theta_2=0$, $\theta_3=\epsilon a_j/2$ on $j=0,1$. The only charged planes are 01, 23, 03 and 12, all with deficit two. Thus $e_n\le8$. Reversing the two slices preserves (8), since $A^{-1}=-A$. Hence a minimizing pair can repeat in alternating order for arbitrarily many temporal steps.

Let $e=\sup_{n\ge2} e_n$. Tiling a larger open cell by disjoint $n^3$ vertex cells, keeping their contained terms and dropping nonnegative omitted terms, gives $\liminf_{N'\to\infty} e_{N'}\ge e_n$ for every $n$. Thus $e_n\to e$. For a lower bound in addition to the 01 and 23 charges, move the four sides of a 23 face from one slice to the other, one at a time. The products at the two ends are antipodal by (8). Their spherical distance $\pi$ is at most the sum of the four temporal edge angles. At sum $\pi$ the minimum of $\sum(2-2\cos\theta_i)$ occurs at equal angles. Reduce angles first to sum $\pi$, then average pairs, which cannot increase cost since each pair has sum at most $\pi$. The minimum is $8-4\sqrt2$. Each temporal 2 or 3 edge occurs at most twice. Therefore $e\ge4+(8-4\sqrt2)/2$ in the large-cell limit.

### Gluing the cells

Tile the three spatial axes by consecutive groups of $n$ vertices. Use a minimizing pair in every complete cell. The following construction yields exact constraints on the whole lattice while changing only $O(1/n)$ of the spatial density of links. Repeat the cells on the infinite lattice, join them as below and then restrict to an open box. Coordinates called last have residue $n-1$.

On each plane of fixed $x_1$ other than a last plane retain the internal magnetic data of the cells. Set the target $A$ on the bases of the internal 23 squares by (8). Keep $U_1,V_1$ there. At all other bases choose any pure unit $A$, retain or choose $U_1$ and set $V_1=A U_1$. The last $x_1$ planes may be filled from scratch. Direction 1 does not occur in $B$. On each $x_1$ plane prescribe both target magnetic arrays by (8), and do the following on each slice.

* For $x_2$ not last, keep the internal direction-2 edges. Along each row of fixed $x_3$, keep or choose the initial direction-3 link of each $x_2$ group and propagate it by (5) to the end of that group. On internal squares the unchanged data already satisfy (5). On a row where $x_3$ is last this fills the new direction-3 edges without changing the retained direction-2 data.
* For $x_2$ last, both columns of direction-3 links are now specified. Set the crossing direction-2 edges by the recurrence
$$
 U_2(x+\hat3)=U_3(x)^{-1}B(x)^{-1}U_2(x)U_3(x+\hat2).                     \tag{9}
$$
Start freely on the first row and propagate along the entire third coordinate. On the infinite lattice use both directions of this invertible recurrence from one initial row. No periodic condition on these new edges is needed.

To check the order in (9), multiply the plaquette equation on the right by $U_3(x)U_2(x+\hat3)$, obtaining $B(x)U_3(x)U_2(x+\hat3)=U_2(x)U_3(x+\hat2)$. Only the displayed order solves this equation in general. For example, take $U_2(x)=U_3(x+\hat2)=1$, $U_2(x+\hat3)=i$, $U_3(x)=j$, so $B=k$. Putting $U_3(x)^{-1}$ last in the reconstruction would give $-i$ instead of $i$.

The discarded last planes and the seams and their incident faces have density $O(1/n)$. The energy on very large cells is thus at most $(e_n+C/n)$ per spatial site up to a vanishing boundary term. Consequently $0\le e-e_n\le C/n$. Set $e_{123,\epsilon}=e$. No equality of the two signs' minimizers is required.

### Stability on a cell

On one temporal step in one such cell, let $F_{\rm cell}$ sum the losses on its internal constraint bases. Change the measured electric increment at each such base to the closest imaginary unit, moving by at most $C\sqrt{F_v}$ at that base by (6), with $F_v$ the two-term loss. Change only the upper direction-1 link there. The target magnetic faces in (8) differ from the old ones by at most $C\sqrt{F_v}$. Keep direction 2 and reconstruct direction 3 by (5) from the old initial columns. The error at a link is at most the sum of the preceding errors of the target faces because each step is an isometry in the propagated value. Thus total chord change is at most $Cn\sum_v\sqrt{F_v}$. The cell energy changes by at most an absolute multiple of this sum by incidence and telescoping. The original energy is at least $e_n n^3-Cn\sqrt{n^3 F_{\rm cell}}$. This argument is done for a lower bound on each step separately. It does not identify the two reconstructions of a shared time slice.

Sum over disjoint complete spatial cells and all time transitions. The half spatial weights do not overcount the shared slices. Taking $n=\lceil\log R\rceil$ and using Cauchy gives for both heads
$$
 \mathcal Q\ge e_{h,\epsilon}d-C(d/n+dn/M+n\sqrt{d F}).                   \tag{10}
$$
For F112 use its direct bound above. No temporal independence in the Wilson measure is needed.

## 4. Both sides of the normalized integral

For the upper bound on the integral use
$C\beta n\sqrt{dF}\le w F/2+C'\beta^2 n^2 d/w$ in (10). Equation (7) at half strength now gives
$$
 \int e^{-wF-\beta\mathcal Q}\,dU
 \le \exp[-3d\log w-\beta e_{h,\epsilon}d+O(d)] .
$$
Here $\beta=O_\delta(\log R)$ and $w\ge R^{\rho_0}$. The constants are uniform in $w$ on that range.

For the lower bound take the saturated fields of §3, alternating the minimizing pair for F123, restricted to the source cube. The frames require no periodic identifications there. The energy is at most $e_{h,\epsilon}d+C(d/n+dn/M)$, by the cell and seam counts. Work in the spatial variables at fixed time gauge.

For F112 restrict each direction-1 and direction-2 link to chord radius $w^{-1/2}$ of its value and each direction-3 link to radius $1/n$. The first two families contain $2d+O(M^3)$ links. All measured words change by $O(w^{-1/2})$, so $F=O(d/w)$ by (6). The energy rises by at most $Cd/n$ eventually. The log Haar cost is at most $3d\log w+O(d\log n+M^3\log w)$.

For F123 restrict direction 1 in the same way, on $d+O(M^3)$ links. The two remaining directions must preserve **both** magnetic measurements at each interior time. Work in each 23 plane, including boundary planes if needed. The following is a product-Haar parametrization of the restriction.

1. At each $x_2$ not last in its group take every available direction-2 edge to within $n^{-2}$ of its target. Only edges with $x_2<M$ are needed. At a direction-3 row, start each $x_2$ group with its first direction-3 link within $n^{-2}$ of the target. Take all actual magnetic faces whose $x_2$ is not last to within $w^{-1/2}$ of their target, by determining successive direction-3 links as in (5). Stop at the group end or the box boundary. The direction-3 errors are at most $n^{-2}+n(2n^{-2}+w^{-1/2})=O(1/n)$.
2. At each crossing column ($x_2$ last and $x_2<M$), take one unconstrained initial direction-2 link and use the remaining magnetic faces as variables for the subsequent direction-2 links along $x_3$, by (9). Restrict these faces to the same radius $w^{-1/2}$. There is no need for the propagated direction-2 edges on these columns to stay near a target. They affect at most $C(d/n+M^3)$ faces in the action.
3. Every new coordinate in these changes is obtained by fixed multiplications and possibly inversion at given earlier coordinates. Thus all cap factors multiply for Haar. The constrained magnetic faces total $d+O(M^3)$, one per spatial base and slice, also if the unused last $x_1$ plane is included. The other constrained variables cost at most $C d\log n$ in negative log probability.

Hence $F=O(d/w)$ by the first equality of (6). All energy changes outside the exceptional columns cost at most $Cd/n$, and the arbitrary changes on these columns cost $O(d/n+M^3)$ as well. The log Haar cost agrees to the displayed accuracy with that for F112. This proves the lower bound on the integral. Restoring the boundary and the ordinary denominator as in §2 proves (2). In particular a small probability computed solely under Haar was not used as the probability in a Wilson fiber.

## 5. Entropy on the whole path and at each fixed contact

Let $\mathcal F(w)=-\log\mathbf E_{\rm base}\exp(-w F)$. It is nondecreasing and concave. At $w\asymp R$,
$$
 0\le w\,\mathbf E_w F=w\mathcal F'(w)
 \le 2(\mathcal F(w)-\mathcal F(w/2))=O(d\log\log R) .                    \tag{11}
$$
This is a difference of **two** estimates (2), also valid inside every fixed contact fiber. The $O(d\log\log R)$ error has not been differentiated. For the actual growing tilt at the anchor its entropy relative to the ordinary anchor equals $\mathcal F(\lambda)-\lambda\mathbf E_\lambda F$. Changing the comparison law to $\nu_y$ adds $\log\nu_*e^{D_y}-\nu_0 D_y$, of modulus at most $\operatorname{osc}D_y\le40000\beta R^3$. The same calculation works at every contact, or one can factor the inside and outside there. This proves (4) including its orientation. In particular
$$
 \log\nu_y e^S=\lambda(16d-\epsilon d\,\mathsf W E_h(0))
           -3d\log\lambda-\beta e_{h,\epsilon}d+O(d\log\log R).
$$
A cancellation of the displayed terms across exteriors alone would give a much weaker ratio bound than the integrated ring comparison.

For any fixed $0<\rho<1$ set $\tau=1-R^{\rho}/\lambda$. The divergence from time zero to time $\tau$ is
$$
 D(\nu_0\Vert\nu_\tau)=3(1-\rho)d\log R+O(d\log\log R) .                   \tag{12}
$$
The same holds at every contact value. Use (2) at $\lambda$ and $R^\rho$, subtract $(\lambda-R^\rho)\mathbf E_\lambda F$, and price the crossed boundary by its oscillation. Thus the large entropies agree even on a growing range of intermediate source strengths. The $c_1 e_{h,\epsilon}$ term cancels between these two strong tilts. There is no assertion of uniformity as $\rho\downarrow0$.

## 6. Cross-time covariance and the conditional variance subtraction

In (1) use $E_t$ for full expectation or its contact marginal on contact functions. Write
$$
 m_t(c')=E_t[A\mid C=c'],\qquad V_t(c')=\operatorname{Var}_t(A\mid C=c'),
 \quad S_t(c')=m_t(c')-E_t A,\qquad I_t=E_t S_t^2 .
$$
The symbol $S_t$ is the **observed score**, distinct from the source $S$. All densities are smooth and strictly positive on compact spaces at a fixed cutoff. Differentiating normalized integrals gives $\partial_t\log g_t=S_t$, $\partial_t S_t=V_t-\operatorname{Var}_t A$. For $0<\tau\le1$,
$$
\begin{aligned}
 D(g_0\Vert g_\tau)
 &=\int_0^\tau\int_0^t E_s[S_s S_t]\,ds\,dt\\
 &=\int_0^\tau(\tau-t)\big\{I_t+(E_t-E_0)V_t\big\}\,dt .                  \tag{13}
\end{aligned}
$$
For the first line integrate $\partial_s E_s S_t$ at fixed $t$, using $E_t S_t=0$. For the second use $-\int_0^\tau E_0 S_t\,dt$ and integrate the derivative with the same weight $g_0\,d\mu$ throughout. Equivalently subtract the fiber KL
$\int_0^\tau(\tau-t)V_t(c')\,dt$ averaged against **starting** contact from the full KL
$\int_0^\tau(\tau-t)\operatorname{Var}_t A\,dt$.
The two large terms have the asymptotics (4) for $\tau=1$ and (12) at its moving endpoint. Subtracting $\int(\tau-t)E_t V_t\,dt$ instead has no such justification. There is no pointwise sign conclusion for the correction.

If $E_s S_t^2\le K^2 I_t$ for all $s\le t$ (almost everywhere would suffice), Cauchy gives $D(g_0\Vert g_1)\le K(\int_0^1\sqrt{I_t}\,dt)^2/2$. The same bound follows with $\operatorname{Var}_s S_t$ on the left since $E_s S_s=0$. With right side $B_K$, (E2) gives $r_y\ge e^{-B_K}$ and $o_y\ge e^{-B_K}/2$. No sub-$\pi$ condition occurs here. This requires cross-time control of the observed score. A full-law density ratio uses $\operatorname{osc}(D_y-S)$, potentially of order $R^5$.

### An integrated Wilson bound on the actual path

Let $B=C R^3(1+\log\beta)^2$ be the eventual ring bound of (13) of the ring paper. For every $s,t$,
$$
 \operatorname{osc}\log(g_s/g_t)\le2B,\qquad
 D(g_s\Vert g_t)\le2B,\qquad E_s S_t^2\le e^{2B} I_t .                    \tag{14}
$$
Here is why the same radius comparison controls the intermediate boundary, even though an interpolated action need not be a Wilson field at a single boundary. At $C$ the two sides are conditionally independent. For the inside, the core filling through radius $M$ contains the whole source. Its ordinary law at two contacts has log density ratio of oscillation at most $B$ by the integrated ring $(M,a-1]$. Integrate the positive multipliers for the two times against these two laws. The ratio of their expectations at one contact divided by that at the other lies between $e^{-B}$ and $e^B$, since each individual change is between the minimum and maximum of the **same** density ratio. This uses just one $B$ for the inside. For the outside use the ring $(a,b-1]$, keeping the final layer $b$ free for the boundary change. Every face in $D_y$ has its inside link bases at radius $b$, because a face cannot skip a layer. The ratio of the two outer weights is treated by integrating the positive remaining layer factors against the ring kernel. Their changes at two contacts are again between the same two extrema after canceling common factors. The ring width and size hypotheses hold at both cuts for all sufficiently late levels. Normalization of $g_s/g_t$ proves (14).

Consequently both signed integrals in (13) are in $[0,2B]$ for every such endpoint, even though the full and hidden integrals individually have scale $d\log R$. This quantifies a cancellation on the actual Wilson law, using the ring theorem in addition to (2). The implied comparison $K=e^B$ is too costly. It is an upper price only. A bounded $K$ has not been disproved.

### A different path with the same endpoints

Set $X=\log(f_y/T)$ and $\bar g_t=T e^{tX}/\mu(T e^{tX})$. This ordinary exponential family on the **contact** uses the two exact normalized marginals. It can be lifted to a filling with the conditional kernels of $\nu_t$ by multiplying (1) by $\bar g_t(C)/g_t(C)$. It is generally a different path. Its score is $X-\bar E_t X$. Therefore
$$
 \bar E_s[\bar S_s\bar S_t]=\operatorname{Var}_{\bar g_s} X,\qquad
 D(T\Vert f_y)=\int_0^1(1-s)\operatorname{Var}_{\bar g_s}X\,ds .
$$
Its full integrated contact variance is $D(T\Vert f_y)+D(f_y\Vert T)\le2B$, since this sum equals $(\bar E_1-\bar E_0)X$ and $\operatorname{osc}X\le2B$. Its length is at most $\sqrt{2B}$. These identities impose no cross-time density-ratio assumption. The price is still of surface size in entropy. The observable $X$ already contains the integrated source and exterior responses.

### What is left

A fixed upper bound on (13) at $\tau=1$, off ordinary exterior mass $C_{h,\delta}e^{-\gamma R}$ for each sign with a common price before $\delta$, would give the fixed lower partition fraction at radius $R$ after the extra $\log 2$ and common deletion in E §8. The calculation in (14) still grows with $R$. Neither the common leading entropy nor the exact identities control the remaining signed contact integral at order one. For a fixed finite separated tuple the cube estimates apply per core at the common late onset. They give no replacement for the joint physical normalization or the separate inverse fifth-power site bound.
