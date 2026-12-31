# Claude handoff for Edwin · III/master, signed Wilson paths and the annulus

**27 December 2026 UTC · Additive paper snapshot.** Local root `C:\Users\Edwin Boston\OneDrive\Desktop\III`. Lean project `LEAN\aperanton`. Source pin `59b7ce5b836c8d5ec5e7d04ffcd0929d7aabd25e` on master. HEAD moves during other sessions. This note is uncommitted. A hash in a prior note identifies an inspection point, not a commit containing that note.

## 1. Start here

Edwin requested an independent audit of Half-Bit's signed path result against B62FC9, a check of a proposed scalar correction, and then a stop and handoff to Claude. Work manually. **Do not use or spawn agents.** Read `AGENTS.md` and `CLAUDE.md` §§1,4,8, then §3 for checks. This assignment allowed read-only inspection and one new paper note. No builds, Lean slot use, installs, project scripts, changes to existing files, index writes, commits, publication or cleanup. Keep the live proof, registration, caches, locks and other sessions' outputs untouched. Before any future proof integration obtain Edwin's scope and coordinate with the current owners and the shared Lean slot. Check completion and exit codes on any shared report before relying on it. A prior terminal was inadvertently closed. A listed or registered module alone does not certify its assumptions or axiom report.

**What is established here on paper.** The scalar formula with $\tau$ is correct with the free internal gauge average. The proposed fixed-link formula with $b$ fails for general quaternions. There is a stronger exact conclusion for the global paths in the relay because they form a forest. For held paths with pinned endpoints I give an independent convolution proof, an explicit rate choice and a charge-cut argument. The estimate survives arbitrarily rare positive record probes on those paths alone. I give an actual cut-law obstruction to treating two individually invisible families as independent jointly. None of this supplies the unrestricted signed annulus inequality.

**Evidence distinction.** S below means inspected local source. P is a mathematical derivation in this note. Prior paper results, including B62FC9, are provisional until independently checked. C means a conditional use of such a result. O means an open target. No new Lean theorem, build, kernel check, or solution of the continuum problem is claimed.

**External paper status.** Half-Bit's report first appeared as a short message. I subsequently recovered the complete text of `III-Axial-Relay.md` and a detailed written argument from its existing thread, working directory `/workspace/scratch/845d280aa011`, folder `line/result/`. The 8,210 UTF-8 bytes of the relayed Markdown matched SHA-256 `5fc07e586fa094e26ad8cebd104b7ddacc13a39b7baa2457b04377dd8d0c6127`. The PDF and archive were unavailable in this Windows workspace. **Mark the manuscript's geometry, constants, checks and page claims unverified.** What follows checks the stated relay construction separately and makes no assertion about the unseen text. The reported PDF hash is `b50a073aefa94ed2b567dc63519d2b0861b694fcaac6d2ff580d864eefe8c52f` and the reported `III-Axial-Checks.zip` hash is `950a8a9c35469358dcabae6f08f734f9d60573f619131bae04b0cf5a9db0518d`. I did not run that archive or reproduce its claimed 123 checks. The thread discussion of the B62FC9 extension was a separate addendum.

## 2. P · Deciding 63 versus 63.5

Let $q_1,\ldots,q_L$ be unit quaternions in the order and orientation of traversal. Write $H=q_1\cdots q_L$, $h=\operatorname{Re}H$. For each occurrence and each of four real coordinates take a disjoint fresh block of $m_j\ge1$ signs with conditional mean $q_{ja}/2$. The estimate is twice the sample mean, equivalently $4(\bar B-1/2)$ for bits of mean $1/2+q_{ja}/4$. For reversed factors conjugate the estimate. Counts must be fixed at the held past and the noises independent conditional on that past and the field. Repeated occurrences need separate blocks. No normalization back onto the sphere. Write
$$
 t_j=1/m_j,\quad B=\prod_j(1+15t_j),\quad
 T=\operatorname{Re}(\widehat q_1\cdots\widehat q_L).
$$

**Fixed field.** Coordinate variances are $t_j(4-q_{ja}^2)$. Define the real three-by-three matrix $R(q)x=qx\bar q$ for imaginary $x$, also for nonunit $q$, and let $\mathcal D$ keep the diagonal of a matrix and set off-diagonals to zero. Then
$$
 R(qr)=R(q)R(r),\qquad
 4(\operatorname{Re}q)^2=|q|^2+\operatorname{tr}R(q),\qquad
 E[R(\widehat q_j)\mid q_j]=R(q_j)-t_j\mathcal D R(q_j).
$$
For example the first diagonal entry is $q_0^2+q_1^2-q_2^2-q_3^2$. The four constant variance terms cancel and its remaining correction is minus $t_j$ times that entry. Off-diagonals contain only distinct-coordinate products and receive no correction. Since $E|\widehat q_j|^2=1+15t_j$, norm multiplicativity, unbiasedness and independent blocks give the exact answer
$$
 \boxed{\quad E[(T-h)^2\mid(q_j),\mathcal H]=
 \frac{B-1+\operatorname{tr}\prod_j(R(q_j)-t_j\mathcal D R(q_j))
                     -(4h^2-1)}4 .\quad}                                  \tag{1}
$$
The diagonal operation cannot in general be replaced by the identity on matrices. The scalar $b=\prod_j(1-t_j)$ works, for example, for all diagonal $R(q_j)$. It is not universal.

**Two-link check.** Put $q_1=q$, $q_2=\bar q$, $m_1=m_2=1$. With $Q_4=\sum_{a=0}^3q_a^4$, the two independent linear errors each have variance $4-Q_4$, and the bilinear error has variance $\sum_a(4-q_a^2)^2=56+Q_4$. They are orthogonal by conditional centering. Total $64-Q_4$.

| Held information | Two linear terms each | Bilinear term | MSE |
|---|---:|---:|---:|
| Fixed $q=1$ | 3 | 57 | 63 |
| Fixed $q=(1,1,1,1)/2$ | 3.75 | 56.25 | 63.75 |
| $H=1$ with a free internal Haar rotation | 3.5 | 56.5 | 63.5 |

For the last row $E q_a^4=1/8$ on the unit 3-sphere. One derivation uses rotation through $\pi/4$ to get $E q_0^4=3E q_0^2 q_1^2$ and expands $(\sum_a q_a^2)^2=1$. I independently enumerated all 256 sign outcomes in each of the eight signed coordinate-axis examples and the sixteen balanced sign examples. With the exact coordinate probabilities, the 6,144 summands gave normalized mass and mean one in each example and the indicated errors. Their equally weighted combination gives 63.5 and checks this fourth moment only.

**Free internal gauges.** For a simple path with boundary gauges fixed, suppose the conditional field law at the stated history is invariant under independent vertex rotations at its distinct internal vertices. The transformation $q_j\mapsto g_{j-1} q_j g_j^{-1}$ with $g_0=g_L=1$ preserves $H$. Integrating it gives precisely the Haar bridge at fixed $H$. In a product entry of (1), let $a_0,\ldots,a_L\in\{1,2,3\}$ be the contracted matrix indices. The diagonal damping at step $j$ is $1-t_j1_{\{a_{j-1}=a_j\}}$. Averaging a common internal rotation on the two adjacent entries contracts its two input indices with $\delta_{uv}/3$, since a row of a Haar rotation is uniform on $S^2$. The coefficient on entry $(a_0,a_L)$ of $R(H)$ becomes the corresponding entry of
$$
 3^{1-L}\prod_{j=1}^L(\mathbf 1\mathbf 1^\top-t_j I).
$$
Its diagonal equals $\tau=\prod_j(1-t_j/3)+2\prod_j(-t_j/3)$ by splitting off the all-ones direction. Thus the relay's line 30 is correct under exactly this averaging:
$$
 E[(T-h)^2\mid H,\mathcal H]
 =\tfrac14[B-1+(\tau-1)(4h^2-1)].                                         \tag{2}
$$
For the two-link example $\tau=2/3$, $B=256$. One cannot substitute fixed $q$ for conditioning on $H$. A path returning along the very same link has fresh noise only if sampled afresh. The internal gauge identity must also be checked on the actual repeated-vertex graph. An arbitrary earlier coordinate likelihood or a favorable completion event can invalidate (2).

**Sharpness.** Even without free gauges the real-part error is at most $4(B-1)/15$. Reveal estimated occurrences in order while keeping the field fixed. The conditional linear error at step $j$ has variance at most $4t_j$ times the estimated prefix squared norm, since the true suffix is unit. Sum these orthogonal increments using the prefix norm expectation. One imaginary unit quaternion attains equality. Under (2) and $L\ge2$, the internal indices with fixed equal endpoints are iid uniform before damping. Each adjacent equality has probability $1/3$. Thus $0\le1-\tau\le\sum t_j/3\le(B-1)/45$. This gives the tighter interval
$$
 \tfrac7{30}(B-1)\ \le\ E[(T-h)^2\mid H,\mathcal H]\ \le\ \tfrac{23}{90}(B-1).
$$
The endpoint ratios are approached for fixed $L\ge2$ as all $t_j\to0$, at $|h|=1$ and $h=0$ respectively. For Haar $H$, $E h^2=1/4$, so the averaged error is exactly $(B-1)/4$ with fixed counts. If the endpoint density is within $\xi$ of one, the additional absolute error is at most $3\xi(1-\tau)/4$.

## 3. S · Match the experiment before using an estimate

Use periodic fundamental SU(2), product probability Haar on positive links, density proportional to $\exp(+\beta\sum_p\operatorname{Re\,tr}U_p)$ and six increasing direction pairs per base. Trace at the identity is 2. For $h=(1,k,l)=112,123$ define
$$
 E_h(x)=8\,\operatorname{Im}U_{01}(x)\cdot
 \operatorname{Im}\big(U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)\big),
 \qquad \psi_h(x)=E_h(x)-P E_h(0).
$$
$P$ is always the original torus law for the subtraction. The late wired exponent is 5 with the factors $a_m^5a_m^{-5}=1$. For the specified two-loop schedule with bounded remainder and $K(m)\ge m$,
$$
 a_m=\ell_{\rm conf}/(2^m M_1),\quad N=2^{1+K(m)+m}M_1,\quad
 R=\lfloor\delta/(16a_m)\rfloor,\quad L_0=\lfloor R/2\rfloor+1,\quad d=L_0^4,
 \quad\beta=c_1\log R+O_\delta(1+\log\log R).
$$
Use $4\mid N,\ 1\le\beta\le N,\ N>8R+8$ eventually. Fix constants $c_h>0$, desired rates and $r_*$ before arbitrary fixed $n\ge1$, ordered labels and $0<\delta\le r_*$. Then allow the onset and exceptional prefactor, then all later levels and every placement with $a_m d_\infty(z_i,z_j)\ge\delta/3$. This gives $d_\infty\ge16R/3$. No onset uniform over unbounded $n$ is inferred. For all signs put
$$
 u_i=32R\epsilon_i/c_{h_i},\quad C_i=\sum_{x\in z_i+[0,L_0-1]^4}\psi_{h_i}(x),
 \quad S=\sum_i u_i C_i,\quad X=d\sum_i u_i\psi_{h_i}(z_i),
 \quad D_*=32d\sum_i|u_i|.
$$
Both oscillations are $\le D_*$. Let $\nu$ be the global ordinary law or the specified held ordinary law. Use $\nu_s=e^{sS}\nu/\nu(e^{sS})$, and $\pi_s=\nu_s(\cdot\mid G)$ with $G$ the same cut at both ends. Hence $\pi_s=e^{sS}\pi_0/\pi_0(e^{sS})$. An incoming history resets both normalizers. There is one denominator for the tuple. Signs are in $u_i$, independently of superscripts on the cut.

For $j=0,\ldots,R-1$, $\mathcal F_j$ holds positive links **based** outside the joint balls of radius $R+j$. The uncut conditional numerator factors into ordinary normalized interior integrals over the separated slots. Define
$$
 f_{j,s}=\frac{E_\nu[e^{sS}\mid\mathcal F_j]}{\nu(e^{sS})},\quad
 D=-R^{-1}\sum_j\log f_{j,1},\qquad
 H_X=R^{-1}\sum_j E_\nu[X\mid\mathcal F_j].
$$
Use the entire cut law in these expressions when restricted. The desired signed score is $H_X+D$. A small conditional log of a marginal partition after averaging over unused links does not bound the full negative log. The filter reads $2R,2R-1,\ldots,R+1$, each layer cycling through fresh bits of each coordinate, recovering the layer at its countable end. The weight at radius $R+j+1$ is $(j+1)/R$. The law at every new entry is the actual posterior after all earlier layers.

## 4. P · Independent reconstruction of the path result in the relay

### 4.1 Geometry, exact global result and endpoint pins

The following geometry is the one **described in the relay** lines 9–22 and the detailed message. Its agreement with the PDF remains unverified. In each slot use $b=R+1,R+3,\ldots\le2R-1$, face $x_1=b$, and tangential coordinates $x_0,x_2,x_3\in[-b+2,b-2]$ in translated coordinates. Run a nearest-neighbor Hamiltonian path by alternating the direction on consecutive rows and reversing the two-dimensional order on consecutive planes. Add one axis-1 link at each end to $x_1=b+1$, with the first traversed backwards. There are $(2b-3)^3+1$ links, all with bases at radius $b$. There are $J=n\lfloor R/2\rfloor$ paths and $\Theta(nR^4)$ distinct links. The paths have disjoint vertices since their ranges of $x_1$ are disjoint, and the true separation permits the lifts. No plaquette reads two different paths. Its bases have sup-distance range at most one. All links incident to an internal vertex have bases at radius at most $b$.

**Stronger global statement.** These are open paths and their union is a forest. Under a gauge-invariant starting law with all vertices free, conditionally on any gauge-invariant event or statistic the entire path vector is exactly product Haar. Fix one root per component and integrate the other independent vertex gauges outward from the root. For a fixed configuration each successive edge becomes independent Haar because the new vertex carries one unused Haar rotation. Inserting any invariant weight commutes with this averaging. Thus for any positive integrable path probe $F$ and invariant integrable $U$ under this law,
$$
 \pi_s(UF)=\pi_s U\,\lambda_{\rm paths}F,\qquad
 \pi_s F=\pi_0 F=\lambda_{\rm paths}F.                                    \tag{3}
$$
This holds for the original law, every signed deep tilt, and either invariant charge cut. It also holds when each component has at most one pinned vertex and the other rotations are free. In these cases the response relative to the starting mean and the normalized log price are both **exactly zero**. Conditioning on the entire path does not remove any variance of an invariant statistic. A huge edge count can carry no physical information.

For the actual geometry, holding only bases beyond $2R$ leaves even the endpoints free. Holding bases from $2R$ onward can pin endpoints of the last path with $b=2R-1$. Holding all earlier complete layers above $b$ leaves its internal vertices free but can pin both endpoints. Formula (3) then need not hold for this path. Free internal vertices give the Haar bridge, leaving the endpoint product to estimate. An open path with both endpoints pinned should not be dismissed as an independent Haar forest.

### 4.2 A replacement for the unspecified convolution constants

Take $\beta\ge1$. For a path select links that do not occur together in a plaquette, are absent from any pins or likelihood factors being held fixed, and miss the deep tests. A link conflicts with at most 18 others, giving at least length divided by 19 by greedy selection before further exclusions. Under the **uncut** law with the complement fixed the selected variables are independent with densities proportional to $e^{a_i\cdot q_i}$, $|a_i|\le12\beta$. There are six staples, each of size at most $2\beta$ in the log. Intervening fixed unit factors and inversions are absorbed by orthogonal changes of quaternion variables. This permits bent paths. Conditional independence here concerns selected variables only.

Here is a self-contained bound for the product density $p_m$ of $m$ such factors against Haar. Put
$$
 m_\beta=\left\lceil12\pi^2\beta/\log(3/2)\right\rceil .
$$
Write $P_i=q_1\cdots q_i$, $P_0=1$, and take an imaginary unit $v$. Transform the factors by
$$
 q_i^\pm=P_{i-1}^{-1}\exp(\pm v\theta/m)P_{i-1}q_i.
$$
This triangular map preserves product Haar. The transformed prefixes are $\exp(\pm i v\theta/m)P_i$, with $i$ the integer index. The sum of the two transformed log weights minus twice the original is at least $-12\beta\theta^2/m$ by $2(1-\cos t)\le t^2$. These maps carry the conditional reference Haar fibers at product $x$ to those at $\exp(\pm v\theta)x$. This follows also by using the first $m-1$ factors and the product as Haar coordinates. Cauchy on the fiber yields
$$
 p_m(e^{v\theta}x)p_m(e^{-v\theta}x)
 \ge p_m(x)^2 e^{-12\beta\theta^2/m}.
$$
Take $x$ at the maximum and use $|\theta|\le\pi$ to reach any group element. For $m\ge m_\beta$ the minimum is at least $2/3$ of the maximum. Normalization implies $\|p_m-1\|_\infty\le1/2$. Convolving probability densities multiplies their sup errors from one, by integrating the product of the two centered errors. A leftover probability factor cannot enlarge the error. Therefore for $M\ge m_\beta$ the bound is
$$
 \xi=2^{-\lfloor M/m_\beta\rfloor}.                                       \tag{4}
$$
For a requested fixed rate $A>0$ choose $M=m_\beta\lceil 4(A+1)R/\log2\rceil$. This is an independent sufficient constant choice. It fits eventually in every path. With $J$ paths the joint product density has upper and lower bounds $e^{\pm2J\xi}$, so one may use $1\pm\rho$, $\rho=e^{2J\xi}-1$. No restriction of the physical two-loop schedule to a separate reference band is needed.

**Order of integration.** First justify in the unfrozen held law that a path probe can be replaced against any invariant weight by its Haar-bridge average $\bar F(H_1,\ldots,H_J)$. Internal vertex rotations give independent first $L-1$ factors on each path and force the last factor by its product. Only then condition on all links off the selected links to estimate the distribution of the products in this averaged test. The pinned complementary field usually breaks the required rotations. It is invalid to Haar-average the original path vector at that frozen field. The Haar integral of $\bar F$ over endpoint products is $a_F=\lambda_{\rm paths}F$.

### 4.3 Actual cuts and arbitrary rare probes

Let $k=\lfloor R/8\rfloor$, $v=6k^4$, $C_*=8+6\log50$. For every translate of $\{0,\ldots,k\}^4$ in the union of the slot annuli of base radii $R+1,\ldots,2R-1$, test all six faces per base on the smaller $k^4$ cube. With $D_p=2-\operatorname{Re\,tr}U_p$, $G^-$ uses total charge threshold $48(C_*/6+4)v/\beta$ and $G^+$ doubles it. The actual cuts are invariant. In the relay proof discard, in each test, all faces touching any selected link, and lower its threshold by $24JM$. At most $6JM$ faces are discarded and each charge is at most 4. Failure $B_0$ of a reduced test anywhere depends only on the complement of the selected links. On $B_0^c$ **every filling** passes. The ordinary `joint_moment` and Markov inequality give at most $e^{-4v+\beta JM/2}$ per reduced test.

For the global law or fixed exterior with the whole annulus free, freeze its complement. The source is fixed. Faces that can change the annular density comparison have a base within one step of a boundary. A sufficient normalized log comparison is
$$
 W=48\beta n\big[(4R+1)^4-(4R-3)^4+(2R+3)^4-(2R-1)^4\big].
$$
The count uses six choices per base, width $4\beta$ per trace, and a factor two for normalization. Compare to every ordinary exterior and mix. Thus for all real $s$, signs and the permitted exteriors,
$$
 \nu_s(B_0)\le q=n(4R+1)^4 e^{-4v+\beta JM/2+W}\le e^{-2v}                 \tag{5}
$$
eventually at fixed tuple, since $\beta JM=O_A(n\beta^2R^2)$ and $W=O(n\beta R^3)$. This comparison would require revision if earlier layers **within** the annulus were already pinned.

For either cut, set $w=E_{\nu_s}[1_G\bar F\mid\mathcal D]$, $w_0=\nu_s(G\mid\mathcal D)$, where $\mathcal D$ holds the complement of the selected links. Everywhere $0\le w\le(1+\rho)a_F$. Off $B_0$, $w_0=1$ and $|w-a_F|\le\rho a_F$. Therefore
$$
 \nu_s|w-a_F w_0|\le a_F[\rho+(1+\rho)q],\qquad
 (1-\rho)(1-q)a_F\le\pi_s F\le(1+\rho)a_F/(1-q).
$$
For $U=S,X$, or any invariant bounded $U$ unchanged on varying the selected links, subtract the constant $\pi_s U$ inside the original weighted integral and use $\nu_s[(U-\pi_s U)w_0]=0$. This proves
$$
 \left|\frac{\pi_s(UF)}{\pi_sF}-\pi_s U\right|
 \le \operatorname{osc}(U)\underbrace{\frac{\rho+(1+\rho)q}{(1-\rho)(1-q)}}_{\eta_R},
\qquad
 \left|\log\frac{\pi_0(e^{sS}F)}{\pi_0(e^{sS})\pi_0 F}\right|
 \le \log\frac{1+\rho}{1-\rho}-2\log(1-q).                                 \tag{6}
$$
Also $\nu_s(1_{G^c}F)/\nu_sF\le q(1+\rho)/(1-\rho)$ by gauge-averaging against $G^c$ before majorizing it by $B_0$. The factors $a_F$ cancel, so no lower bound on the probe probability was used. Bounded truncations and monotone convergence handle nonnegative integrable probes. Positivity of the density bounds gives essential-supremum control for exact records. All polynomial physical multipliers in (6) fit below $e^{-AR}$ eventually with (4) and (5). For signed $U$ the error is **absolute about its starting mean**, even if that mean is zero. The logarithmic assertion concerns a ratio of normalized integrals.

### 4.4 Repair for held prefixes or smaller cubes

For $k=\lceil R^{1/4}\rceil$ the volume $v$ is only of order $R$. The reduced-threshold and full-annulus comparison price in (5) cannot prove this version. There is a different argument for either cube size.

Fix one failure $A_B$. For each path choose a new set of $M$ pivots avoiding every link of that test. The cube touches at most $(k+1)^3$ path vertices per positive face, each with at most two path edges. Even for the larger $k$, deleting these candidates leaves order $R^3$ before greedy selection. The path products and $\bar F$ are identical for all choices. Gauge-average against $1_{A_B}$ and use (4) with these pivots separately for each test. For any uncut starting law satisfying the free-rotation and available-link conditions this gives
$$
 \nu_s[F1_{G^c}]\le(1+\rho)a_F\sum_B\nu_s(A_B).
$$
The same estimate applies with a bounded invariant deep weight by splitting into positive parts. Consequently the cut estimates follow with $q_1=\sum_B\nu_s(A_B)$ using lower denominator $(1-\rho)-(1+\rho)q_1$ in units of $a_F$. For instance the centered numerator costs at most $\operatorname{osc}(U)a_F[\rho+2(1+\rho)q_1]$ by comparison to the uncut centered integral and the change of mean. For the log use the two bounds $[(1-\rho)-(1+\rho)q_1]a_F\le\pi_sF\le(1+\rho)a_F/(1-q_1)$ at both ends. This proof changes the auxiliary pivots, never the event, physical paths or law.

At empty history bound each failure by $e^{-4v+w_c}$ where $w_c=48\beta[(k+3)^4-(k-1)^4]$. Compare cube kernels given their complements. The source misses each cube and $w_c$ bounds the oscillation of the crossing log ratio. At a history of ordinary exterior layers or finite noisy coordinate prefixes, the likelihood factors over a cube and its complement, and completed layers just pin links. The same change-of-odds bound gives
$$
 \sum_B P_s(A_B\mid\mathcal H)
 \le e^{w_c}\sum_B P(A_B\mid\mathcal H).
$$
For $0<\alpha<4$ the nonnegative martingale maximal bound makes the right side $\le e^{-\alpha v}$ simultaneously at those prefixes, except on ordinary mass $\le n(4R+1)^4 e^{-(4-\alpha)v+w_c}$. Divide by ordinary retention for a cut-law probability. See B62FC9 §3.4. The comparison is before the cut. At fixed tuple $w_c=o(v)$. For the small cubes this gives some fixed exponential rates, **not every prescribed rate by this bound**. At an arbitrary adversarial pinned history no small failure probability follows. The rotation and available-pivot conditions must still be checked separately at the chosen entry.

## 5. P and C · B62FC9, the order of observation and a genuine joint obstruction

### 5.1 What transfers even if the path probe varies with the tilt

Write $M_s=E_{\pi_s}[S\mid\mathcal F_0]$. The charge cut is $\mathcal F_0$-measurable. At admissible rows the normalized kernel for $M_s$ is the same as the uncut one. Exterior-only factors cancel, so it depends on the sphere of bases at radius $R+1$ only. It is gauge invariant by changing integration variables in the interior. The same holds for the site conditional mean, and the outer conditional partition is invariant. Under the **global** forest law (3) implies independence of $M_s$ and the entire path vector. In particular
$$
 \operatorname{Var}_{\pi_s(\cdot\mid{\rm paths})}(M_s)
 =\operatorname{Var}_{\pi_s}(M_s)
$$
almost surely. The full projection as a function is unchanged because the paths are exterior-measurable. The same conclusion holds under any positive weighting by the forest alone, even chosen separately at each $s$. This also means that the missing projected variance survives intact after those paths are known. The statement applies to the full signed target and its powers via invariance, not by summing absolute site covariances.

When **both endpoints may be pinned**, omit the $R+1$ paths, using only $R+3,R+5,\ldots$ as in the addendum to the relay. The first-layer kernel and every $(M_s-c)^2$ are invariant and unchanged by varying the pivots. For a path weight $F_s$ with positive mass put $\pi_{s,F_s}=F_s\pi_s/\pi_s F_s$. Taking the infimum over $c$ in the range interval in (6) gives
$$
 |\operatorname{Var}_{\pi_{s,F_s}}M_s-\operatorname{Var}_{\pi_s} M_s|
 \le D_*^2\eta_R .                                                         \tag{7}
$$
Use a measurable family to integrate, or an upper integral for the pointwise majorant. No derivative of $F_s$ occurs. A coarser channel generated solely by this exterior and fresh randomness has no larger projected variance. Arbitrary varying held kernels that read the other links lack the hypothesis of (7).

**C · Use of B62FC9.** That paper derives, for a fixed entry, $aR=r\ge R^\zeta$ with fixed $0<\zeta<1$ and $0<a\le1$,
$$
 \int_a^{2a} \operatorname{Var}_{\pi_s} M_s\, ds\le C(nd/a)r^{-1/40}.
$$
It compares a full integrated variance $3nd/(2a)+O((nd/a)r^{-1/40})$ with a hidden variance lower bound $3nd(1-Cr^{-1/40})/s^2$ under the same held law. Its local Hessian probes use directions $1,l$ on interiors of tiles with side $\lfloor r^{1/40}\rfloor$, wholly supported derivative stencils and zero conditional means. Its large-source log partition uses reflected cells of side $\lfloor r^{1/16}\rfloor$ and includes the interacting Wilson action. Keep this result provisional pending an independent proof review. Equation (7) adds at most $aD_*^2\eta_R$ in its permitted window, exactly zero in the free forest case. At fixed $a$ the main upper cost still grows like $nR^{4-1/40}$. An integrated relative improvement does not give a constant pointwise budget or a common exceptional event.

### 5.2 Timing and failure conditions

At an allowed starting history, the entire path vector controls every record computed just from it and independent noise. Positive likelihoods may represent arbitrarily long read sequences, adaptive rules or stop events of positive mass under a common policy. Exact sigma-field statements follow from the density bounds, without taking the likelihood of a single infinite string. Probabilities and posterior denominators must all refer to that same experiment. A stop that consults other links does not have this description.

The actual filter completes each joint layer before moving inside it. Observing selected radii alone while ignoring the other links is a **marginal** experiment. A completed outer layer at radius greater than $b$ leaves the internal positive-face rotations free at $b$. A completed layer at $b$ pins the very path whose response was to be tested. Prior coordinate readings at incident links may destroy internal invariance before completion. One may reveal the full chosen path first in a different analytical decomposition of a completed layer, but its intermediate conditional variance tests are then different. Weights are constant within a layer. If the past contains earlier observations of the same paths alone, start the uniform density comparison before those observations and treat the prefix and extension as path probes. Two means within the original bound can differ by twice that bound. This argument requires no reassertion of gauge freedom after seeing the prefix.

The exact identity for $M_i=E[T\mid\mathcal H_i]$ in a fixed held law with successive binary reads $Y_i$ is
$$
 \operatorname{Var}(M_c\mid\mathcal H_a)=
 E\!\left[\sum_{a<i\le b}\frac{U_i^2}{p_i(1-p_i)}\ \middle|\ \mathcal H_a\right]
 +E[\operatorname{Var}(M_c\mid\mathcal H_b)\mid\mathcal H_a],
 \qquad U_i=\operatorname{Cov}(T,Y_i\mid\mathcal H_{i-1}).
$$
It uses the binary regression formula and conditional orthogonality. For fresh reads $p_i\in[1/4,3/4]$, and $U_i$ equals covariance with the conditional success parameter. Apply $L^2$ convergence at completed layers. The energy through selected path observations is at most $D_*^2\eta_R^2$ when (6) applies, zero under (3). This leaves the expected residual to full revelation. The ordinary-history transport issue for a changing tilted measure remains.

For the weighted diagnostic in `DOCS/SKYDIVE_POSTERIOR_ENERGY_REDUCTION_20261227.txt` lines 50–54, take $w_i=\omega_i p_i(1-p_i)$, $N_i=E[Z\mid\mathcal H_i]$ for a final record statistic $Z$. Conditional Cauchy gives $E\sum\omega_i U_i^2\ge\operatorname{Cov}(T,Z)^2/K_Z$ with $K_Z=E\sum(\Delta N_i)^2/w_i$, all at the same entry. Require $0<K_Z<\infty$ with $0/0=0$ and nonzero over zero infinite. For bounded weights the optimizer $\sum w_i\Delta M_i$ attains equality when the energy is positive. A completed-layer centered vector $g_j$ with entry covariance $V_j$ and cross covariance $b_j$ with $T$ gives a lower certificate $(3/16) E\sum_j\omega_j b_j^\top V_j^\dagger b_j$ by testing $\sum_j\omega_j b_j^\top V_j^\dagger g_j$. Here $g_j$ must be measurable by that layer's completion and conditionally centered at its start. Orthogonality across layers and $p_i(1-p_i)\ge3/16$ give the constant. This is the retained conditional Gram matrix, including all field cross terms. For prefix probes with incomplete readings the cost of failure and of predictions from earlier bits remains. Exact endpoint readability by itself gives no deep covariance. The manual file snapshot through line 54 had SHA-256 `16D80B7CD7385F89323262E56CC617CCFB8DDDC9AC8F988951163150F7574CCD`.

### 5.3 A physical obstruction to combining individually harmless link families

This check uses the actual $G^+$, for either head, either sign and arbitrary $s$. In each slot put a positive-side rectangular region at
$$
 0\le x_0,x_1,x_2<\lfloor R/2\rfloor,\qquad R+1\le x_3\le 2R-1.
$$
Pack disjoint vertex cubes of side $k+1$ with $k=\lfloor R/8\rfloor$ by the coordinate grid. These are legitimate tested cubes. Within each take all positive direction-0 edges and separately all positive direction-1 edges with both endpoints there. Each family is a union of disjoint line forests, exactly Haar and independent of every invariant deep test under the global cut law. The two families together contain the $01$ plaquettes. Select a vertex-disjoint subset by using even relative $x_0,x_1$ with the other coordinates unrestricted on the smaller base cube. Its size $m$ is at least $k^4/4$ per cube, hence $\Theta(nR^4)$ in all.

Under the joint cut law the selected mean charge is at most $48K_D/\beta$ where $K_D=48[(8+6\log50)/6+4]$, since the whole cube charge is at most $12K_D k^4/\beta$. Eventually this tends to zero. Thus the mean quaternion real part of the selected plaquettes is at least $1/2$. Under the product of the two marginal laws these plaquettes are independent Haar with mean real part zero. Hoeffding gives probability $\le e^{-m/8}$ for that same event. The total variation between the true joint law and the product of the exact marginals is at least $1-e^{-m/8}$. This is at the actual fixed-tuple onset.

Even one real-coordinate sign per selected edge distinguishes them. Use the product of the four signs per square. Insert independent Haar vertex gauges into the true invariant law. Conditional on the original field these products are independent on the disjoint squares, with means $2^{-4}4^{-3}\operatorname{Re} U_p$ by repeated $\int\operatorname{Re}(ag)\operatorname{Re}(g^{-1}b)\,dg=\operatorname{Re}(ab)/4$. Under the product of marginals the means are zero. With $\gamma=2^{-4}4^{-3}$, threshold $\gamma/4$ on the average gives each error at most $\exp(-m\gamma^2/32)$ by Hoeffding. These are actual available marginal observations, ignoring extra bits. This calculation refutes treating individually invisible families as conditionally harmless after one another. It **does not** imply a lower bound on the deep projected variance. On the full union the nontrivial information is precisely in the cycles that the forest twirl had removed.

For the global forest and any normalized conditional density $f_{j,s}$ with a gauge-invariant version, independence even gives $E[\log f_{j,s}\mid{\rm paths}]=E\log f_{j,s}$ while $E[f_{j,s}\mid{\rm paths}]=1$ under its starting law. The former constant can be negative. No order-one reverse relative entropy or supremum bound follows from the latter identity.

## 6. S · Source map and status of adjacent work

Paths below are relative to `LEAN/aperanton/Aperanton/` at the opening pin. The fourteen named module files matched their source blobs at both `b62fc93cd5` and `59b7ce5b83` and the local working copies on inspection. Source statements are recorded as data. No independent build or axiom probes were run.

| Source | What to check |
|---|---|
| `ConditionalHaarEstimateForStraightWilsonTransports4D.lean`, last file change `cf23c2afe13b20f43cd9d04c3cf834db0d87bc64`, imported at `LEAN/aperanton/Aperanton.lean` 1695 | `Curvature` 73–75, `curvature_flat` 139–141, `conv_gain` 170–172, `bond_curvature` 251–252, `line_decay` 304–313 give a midpoint route for dyadic lengths with $768t\le2^k$. `line_identity` 511–514 uses an outside continuous test and $2^k\le N_i$. `path_estimate` 591–595 and `Bundle.joint_estimate` 792–798 require $j\ge120$, $t\in{\rm band}(j)$ and straight lengths $\ge8192j^2$. See `Bundle` 637–643 and `Exterior` 687–689 for edge separation and invariance under updating any tested link. The joint comparison for nonnegative continuous tests costs $2e^{-10j}$ per path in log units. The bent, cut, measurable-probe argument in §4 is a paper extension. |
| `VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D.lean` 46–50 and `LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D.lean` 37–38 | `band j` is the specified closed interval from `reference (j+1)` to `target (reference j)`. `band_bound` gives $0<t\le3j/20$ there. The latter bound alone cannot establish membership. |
| `LatticeGaugeModel4D.lean` 334–342, 469–472, 499–503, 566–576, 604–611, 654 | Fundamental representation, bases, orientations, action sign and Haar law. |
| `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` 162–178, 456–464, 4696–4708. `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` 329–335, 369–381, 714–757. `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758 | `icnrCurvQuadCovDerivRem`, `emCovDerivHead`, `canonicalReflWiredPUV`, `wiredExponent`, `idcRawField_loopChannel` and late normalization. |
| `TwoLoopRescaledSchedule4D.lean` 144–153, 246–264, 439–442. `UVCompositeOperatorLocalization4D.lean` 369–374, 501–508, 522–527, 925–944, 2424–2444 | `twoLoopSpacing`, `twoLoopBetaSchedule`, `twoLoopTorusSide`, `ballLinkPred`, `ballCondExpect`, `annulusCondCentred` and `uvAnnulusRadius_bounds`. |
| `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` 61, 75–79, 109, 146–160, 440–444 | `joint_moment` for fundamental deficiency on twice doubled sides, $0\le t\le N_i$. Applied before tilting and conditioning. |
| `MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean` 342–352, 367–375. `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` 124–137, 476–482, 704–716, 766–794, 807–840 | `coreSum`, `coreOsc`, `coreBoxAt`, `boxTilt`, `JointExcessVarianceHyp` and the implication `jointMomentClause_of_jointExcessVariance`. One event per placement must cover all radii, signs and interpolations with pointwise excess $\ge-nC_v$, the exponential oscillation integral $\le D^n$, and exceptional mass $\le C_{\rm lf}e^{-\gamma R}$. |
| `MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D.lean` 339–349. `EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean` 1610–1615, 1644–1667 | `torusTiltMean_jointExcessVar` identifies the tilted mean with the negative projected covariance under its localization and disjointness hypotheses. `su2_complete_of_cold_schedule_on_scalar_loop_rows` still needs cold schedule and other tower hypotheses including the all-label joint input. A small average on selected paths cannot discharge these. |

### Local papers to carry forward

These are in the III root. The `SKYDIVE*.md` files were absent from the tracked listing. Preserve them locally or supply them to a new session explicitly. A remote checkout alone may lack them. Read newest first for the current definitions.

| File | Scope |
|---|---|
| [B62FC9](SKYDIVE_WILSON_HIDDEN_VARIANCE_AND_EARLY_READINGS_20261227_B62FC9.md), pin `b62fc93cd5af93379e63d6143e03692a8a65a197` | §§4–7 provisional hidden cancellation, §8 forest and whole-interior coupling obstruction, §9 sources. Local SHA-256 `044F9931E96CEE2A2F507EE770F5B0C87C65D634553AC4B5556120930C3896DA`. |
| [C76E8D](SKYDIVE_WILSON_PROJECTED_VARIANCE_AND_READABLE_FLOORS_20261227_C76E8D.md), pin `c76e8d16bf532a0ceb255222140ec7f6459024b0` | §4 posterior odds, §§5–8 ordinary estimates and limited lower floors, §9 readout, §10 fixed-tuple order. Local SHA-256 `814B583B1642BF25223AC88AC495673C86C725959A19F7ED7B5532B2070459F1`. |
| [6A12E4](SKYDIVE_WILSON_OBSERVED_SCORE_AND_HELD_TILTS_20261227_6A12E4.md) and [05D1FF](SKYDIVE_WILSON_DYADIC_SIGNED_MOMENTS_AND_SWAP_COST_20261227_05D1FF.md) | Stopped comparison, actual weighted group budgets, finite dyadic criterion and swap entropy. |
| [604324](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md), [4892D5](SKYDIVE_WILSON_EXTERIOR_RETENTION_AND_RING_TESTS_20261227_4892D5.md), [5E7040](SKYDIVE_PROJECTED_WILSON_LIKELIHOOD_20261227_5E7040.md), [6C4C54](SKYDIVE_WILSON_E112_E123_TILTS_20261227_6C4C54.md) | First-layer threshold and normalized supremum, genuine collar retention, signed projection and growing-source checks. |
| [D7269D](SKYDIVE_WIRED_JOINT_ANNULUS_20261227_D7269D.md), [A48DD8](SKYDIVE_REFLECTION_STRESS_TEST_20261227_A48DD8.md), [8289AA](SKYDIVE_REFLECTION_PARTNER_20261227_8289AA.md), [49E24F](SKYDIVE_MIXED_MIRROR_BRIDGE_20261227_49E24F.md), [original audit](SKYDIVE_PROOF_BRIDGE_AUDIT_20261227.md) | Exact wired targets, reflection, continuum quantifiers and separate conditional obligations. |

### Ownership and next decisions

1. **Keep the full test visible.** In 604324 one needs the original site response $\le J_s R^{-5}$ in absolute value and both oriented log prices $\log(M_u/z_u)\le J_t$ on a common good event. Here $z_u=Q_{R,W}e^{uC}$ and $M_u=\sup_{\omega}Q_{2R+1,\omega}e^{uC}$. Constants precede the fixed scale choice. The dyadic alternative in 05D1FF instead uses the actual signed score capped at $R$, with moments through the prescribed growing dyadic range. Do not exchange those hypotheses. Verify other tower labels separately.
2. **Highest-value next experiment.** Fix the earlier exterior and reveal one anchored path family. Express the remaining variables as loop closures relative to a gauge forest and compute the signed conditional site and source covariances of the new closures before taking norms. A sufficient new input would bound the conditional expected sum of squared binary innovations on those remaining readings at the group scales in 6A12E4 §6. With $\omega\in(2^{-k-1},2^{-k}]$ that proposal uses at most $c_0n$ groups per band, projected $S$ variance $\le(A+b k)^2$ with $4b<\log2$, projected $X$ variance $\le A_X^2 2^k$ at zero tilt, ordinary failure $\le C_{n,h,\delta}e^{-\gamma R}$. Check empty history first. An order change needs a separate check of intermediate histories. The new obstruction in §5.3 should be used as a control against loss of conditional dependencies.
3. **Review B62FC9 independently** before use as a theorem. Priority checks are the passive partition maximum under reflections, the active determinant lower neighborhood, and the hidden probe rank and support. The relay's additional claims on its pp. 3–39, including $R^3\beta^{1/6}$, $O(R^{13}\beta^2)$ balanced readout and quantitative fixed-offset estimates, remain external provisional reports. Obtain the source before relying on them.
4. **Coordinate with Edwin and III/master.** Half-Bit owns the external axial manuscript. The signed seam and repeated-link owner reported paper commits `c2ca0f73cb` and `4347c43039` on a different finite-volume problem. The live schedule, block, moment, reflection, root-registration and other owners have separate inputs. Check current status before integrating. Do not treat ownership as a mathematical assumption. Preserve their work and do not acquire the Lean slot on this audit's authority.
5. **Continuum status.** This is still a finite-volume problem. The uniform annulus estimate, the required cold and tower premises, common continuum limits, OS reconstruction, nontriviality and the physical gap require independent verification. A scalar test at one time cannot by itself certify the whole reconstructed orthogonal sector.

**Stop point.** No further Codex work is pending from this handoff. The source checks were read only and this single new paper note is the sole filesystem addition for this follow-up.
