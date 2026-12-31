# Free buffer and local signed evidence in the Wilson trial

27 December 2026. This continues [Forecast increments](ForecastIncrementsAndRareTrialsInTheSignedWilsonPrice4D.md) (F), [Held exterior](HeldExteriorAndTheSignedScalarOfThePinnedWilsonTrial4D.md) (H) and [Local angular loss](LocalAngularLossInTheInvariantWilsonTransfer4D.md) (A) for the two tests in CG418 (51). The first comparison below improves the price of a free buffer in log density. Its power of area still loses. The second comparison uses the specific signed insertions, keeps the conditional changes of density, and has a different cost in terms of local ordinary marginal tails. I do not have the required tail estimate.

## 1. Cut with both interiors and both exteriors present

Keep the geometry and all physical prescriptions in F §§1,5. Set $s=\lfloor3R/4\rfloor$. The minimum vertex sup distance to the placement sites is the radius. Work in the disjoint lifted boxes, with a full wall consisting of tangential links at that radius. Between the core (including its two extra steps) and $s$, and again between $s$ and the first possible exterior record link at $R$, there are free Wilson buffers. In the inner buffer use cuts from $r-1$ to $r$ with $9R/16\le r\le10R/16$. In the outer use $13R/16\le r\le14R/16$. There are at least $R/32$ choices in either interval eventually. All incident plaquettes, together with a margin $\lceil\beta\rceil+4$, lie in the corresponding free buffer. For this use $\beta=O_\delta(\log R)$ and the separation and period conditions of CG418. These conditions are important for holding a full history.

Let $Z_{ij}$ be the full partition integral with inside datum $i$ and outside datum $j$, for $i,j=0,1$. The data may specify wall values, pins, positive source factors and exterior record likelihoods, even with couplings between boxes on the same side. Require nonzero finite integrals, with each datum supported on its own side away from the free buffer. Raw conditional integrations on either side are allowed, with the corresponding probability Haar references and the same prescribed trial coordinates on that side. In comparing products, each of the two inside measures and each of the two outside measures occurs once. No distributional symmetry between the chosen data is required.

Write $D_p=2-\operatorname{Re}\operatorname{tr}U_p=|1-U_p|^2$ in unit quaternion norm. With $L=\lceil\beta^{1/3}\rceil$, $\beta\ge1$, I get
$$
 \left|\log\frac{Z_{00}Z_{11}}{Z_{10}Z_{01}}\right|
 \le B_n=nR^3\left[2^{26}(2+96L^2)+1536\beta/L+768\beta/R\right].       \tag{1}
$$
The estimate works with just one box when the swapped datum is confined to that box. Other boxes can then belong to the exterior. It is uniform in values of the data, with no random exception.

### 1.1 Energy in a free part of either copy

Take $b=\lceil\beta\rceil+1$ and any cube of $b^4$ vertices in the free buffer with its one-step margin. Hold everything except its internal links (both ends in the cube). The law on these links is the Wilson probability with density proportional to
$\exp[-\beta(E+E_\partial)]$, where $E$ sums the $D_p$ of internal squares. At most $192b^3$ other incident squares occur in $E_\partial$. Indeed each such square contains a boundary vertex, of which there are at most $8b^3$, and there are 24 squares at a vertex. Hence $0\le E_\partial\le768b^3$. For the free internal integral $Z(t)=\int e^{-t E}$, retaining both normalizations gives
$$
 E_{\rm held} e^{\beta E/2}\le e^{768\beta b^3}Z(\beta/2)/Z(\beta).
$$

For this **internal integral only**, take the tree of links of direction $\mu$ whose coordinates preceding $\mu$ are zero, using coordinates $0,\ldots,b-1$ in each axis. Removing the first nonzero coordinate one step at a time connects each vertex to the root with one parent. With tree links fixed, the vertex frame obtained by transport on this tree turns them into identities. It changes each other independent Haar coordinate by fixed left and right unit factors. There are $d=4(b-1)b^3-b^4+1$ remaining links. For each such $\mu$ link at $x$, choose the first $\nu<\mu$ with $x_\nu>0$. Use the $\nu\mu$ square at $x-e_\nu$. Both $\nu$ links are tree links and the other $\mu$ link has lower coordinate sum. These squares are distinct, and their holonomies up to orientation and conjugation give triangular Haar coordinates by integrating in decreasing coordinate sum. Dropping every other internal deficit and using $2-2\cos t\ge4t^2/\pi^2$ and polar density $(2/\pi)\sin^2t$ on $[0,\pi]$ gives $Z(\beta/2)\le(16\beta^{-3/2})^d$ by the Gaussian integral. For a lower bound require every off-tree angle to be at most $\beta^{-1/2}$. Each cap has mass at least $c\beta^{-3/2}$ with $c=8/(3\pi^3)$, and all internal deficits are then at most $16/\beta$ by the triangle inequality. Thus
$$
 Z(\beta)\ge e^{-96 b^4}(c\beta^{-3/2})^d,\qquad
 E_{\rm held} E\le 1800 b^4/\beta .
$$
For the last inequality use Jensen, $\beta\le b$, $d\le3 b^4$ and $2(768+96+3\log(16/c))<1800$. This proof does not gauge transform a held boundary condition. It works also when the interior has the signed tilt, because that factor is constant in this conditional. It gives **no** such assertion for cubes meeting the source.

Tile by disjoint vertex cubes and average over the $b^4$ translations of the grid in each lift. Keep only complete cubes in the free buffer with the margin. A specified square used at an allowed cut, either on the inner wall or crossing the cut, is internal with probability $(1-1/b)^2\ge1/4$. The number of vertices of the retained cubes is at most $n(2R+1)^4$. Summing over the distinct squares thus gives an expected deficit at most $4\cdot1800\cdot81 nR^4/\beta$ in one copy. Different cuts use disjoint sets of these squares by radial span. In the product of the two **normalized** laws $00,11$ there is a deterministic common cut where the sum of the two expected deficits over the inner wall and crossing is at most
$$
                         2^{26}nR^3/\beta .                      \tag{2}
$$
The cut may depend on the four data. No conditioning on an observed low-energy configuration has been made.

### 1.2 Change of variables and seams

Use the crossing graph counted in [Parallel chains §6](ParallelChainsAndTheRemainingWilsonLoopPrediction4D.md). Its vertices are normal links oriented outwards. Write $m=2r-1$. There are $8nm^3$ normals in eight oriented faces per box, and $24nm^3$ crossing squares. Of these $24nm^2$ join different oriented faces, by subtracting the $24nm^2(m-1)$ edges within faces. In each three-dimensional face grid break each axis into consecutive intervals of length $L$ and possibly a shorter last interval. At most $24nm^3/L$ further squares run between different tiles. Charge all these seams in full.

Choose a base vertex independently uniformly in each tile, shared by both copies. Write $t_x^a$ for the transport in the inner wall from the base to vertex $x$ in copy $a$ along the three axes in order. This frame is indexed by the **normal**, so a corner with two normals may use two frames. For a within-tile edge $x\to y=x+e_\mu$ let
$$
 U_{xy}^a=t_x^a A_{xy}^a(t_y^a)^{-1},
$$
where $A$ is the inner tangential link. For fixed wall links,
$$
 E_{\rm bases}\sum_{xy}|1-U_{xy}^a|^2
                 \le12 L^2\sum_{\text{inner wall }p}D_p^a.      \tag{3}
$$
In fact move the last $\mu$ step past the later axes of the path to $x$, one square at a time. The remaining path reduces to that to $y$ by cancellation along axis $\mu$. Each exchange changes the path product in norm by $\sqrt{D_p^a}$, also for negative traversals. There are at most $2L$ exchanges per edge. Apply Cauchy. For a fixed $\mu\nu$ square with $\mu<\nu$, an exchange past $\nu$ fixes the coordinates of $x$ before $\nu$ and the base coordinates after $\nu$. If the lengths after $\nu$ have product $p_*$, there are at most $L p_*$ possible $x$ and the latter base match has probability $1/p_*$. Each path uses this square at most once. Thus the expected multiplicity within the face is at most $L$. Each geometric square can belong to at most two oriented faces of one box, since it has two fixed coordinates. This proves (3) with slack and covers short end intervals. Using the total in (2) avoids a pointwise inference on individual square energies.

Exchange the entire inner configurations through radius $r-1$ between copies, including those tangents. Keep the exteriors. In output copy $a$ use for each normal
$$
                    g_x'=(t_x^{1-a})^{-1}t_x^a g_x^a.
$$
All factors are unit quaternions. Conditional on the two inner configurations this is product Haar preserving, and a second application after exchange inverts it. Inverse orientation of a stored link is also Haar preserving. For a within-tile square the old holonomy up to conjugation reads
$U_{xy}^a(t_y^a g_y^a)(B_{xy}^a)^{-1}(t_x^a g_x^a)^{-1}$ with outer tangent $B$. In the output only $U_{xy}^a$ in this expression changes to $U_{xy}^{1-a}$. Its new deficit is at most
$$
              2D_p^a+4(|1-U_{xy}^a|^2+|1-U_{xy}^{1-a}|^2).
$$
The remaining crossing squares cost at most four per copy. This argument uses the same Wilson coefficient in the free buffer. Neither a source with different coefficients nor held exterior likelihoods have been moved through a normal. They remain in their respective inside and outside integrations.

For fixed bases the ratio $Z_{10}Z_{01}/(Z_{00}Z_{11})$ is the expectation of $\exp(-\beta\Delta)$, where $\Delta$ is the new minus old sum of the crossing deficits in the two copies. All other factors follow their data under the exchange. Average over bases and apply Jensen, dropping the subtracted nonnegative deficits in the upper estimate on $E\Delta$. Equations (2)–(3) give a cost at most $(2+96L^2)2^{26}nR^3$ in log units, plus $8(24nm^2+24nm^3/L)\beta$ for seams. Use $m\le2R$. Repeat with input laws $10,01$ and their own choice of cut. This proves (1).

## 2. Application to changing predictive measures

Let $Y$ be the full tangents at radius $s$ and let $\nu,f_i,H_i,q_i^\sigma$ be F §6 with this new wall. For $f_i$ compare two choices of $Y$ against the two exterior data given by the current and initial prefix. The ratio $f_i(y)/f_i(y')$ is a partition cross ratio, since marginal densities have their own normalizations. Apply (1) in the outer buffer and integrate against $\nu$ to get $|\log f_i|\le B_n$. For $t_\sigma(y)=E_0[T^\sigma\mid Y=y]$ compare the tilted and ordinary interior against $y,y'$ in the inner buffer. Then $|\log(t_\sigma/E_\nu t_\sigma)|\le B_n$. Both comparisons remain valid with every later, still undisclosed variable integrated. Use regular conditional versions on compatible prefixes. A trial fixed at a particular argument can equivalently be pinned in the exterior integration.

The single ordinary wall test of F §6 now gives, off one event of mass at most $e^{-\gamma R}$ for all signs, with $\eta^\sigma=q_0^\sigma$,
$$
 \sum_{i\le k} h_i^\sigma\le
 \gamma R+\log 2+3B_n/2+
 \sum_{i\le k}
 \frac{\operatorname{Cov}_{\eta^\sigma}(H_i,f_{i-1})}
      {E_{\eta^\sigma}f_{i-1}}.                                 \tag{4}
$$
Indeed $q_{i-1}^\sigma=f_{i-1}\eta^\sigma/E_{\eta^\sigma} f_{i-1}$ and $h_i^\sigma\le E_{q_{i-1}^\sigma}H_i$. The change of measure in this last expression is exactly the displayed covariance. Alternatively the maximum-density version F (10) gives $M_*^\sigma(\gamma R+\log 2+7B_n/2-\log M_*^\sigma)$. The site prediction test is already included. Both estimates improve the buffer contribution from $O(nR^3\beta)$ to $O(nR^3\beta^{2/3})$. Even with a zero covariance in (4), multiplying its area allowance by $2(2+48\beta)^2 K_0/\tau_L$ as in F (5) and dividing by $n$ still leaves an allowance growing at least as $R^3$. This calculation cannot pay (51). It does not lower bound the response of either head.

## 3. A signed comparison without the area factor

Here one can avoid the entire log comparison and all lower bounds on core partition functions in terms of area. I give an alternative involving **two local random variables per sign in one box**, evaluated with the ordinary periodic marginal. The nonlinear loss includes simultaneous large evidence in several boxes.

Take $n>0$. Before revealing anything in this placement, let $\lambda$ be the ordinary periodic probability, $\lambda_j$ the marginal of $Y_j$ (the tangents of wall $s$ of box $j$ in this section). For sign $a=\pm1$ set
$$
 \begin{aligned}
 u_{ja}&=32Ra/c_{h_j},\qquad d_0=(\lfloor R/2\rfloor+1)^4,\\
 T_{ja}&=\exp\left(u_{ja}\sum_{x\in z_j+[0,\lfloor R/2\rfloor]^4}
                                    \psi_{h_j}(x)\right),\\
 D_{ja}(y)&=\frac{E_\lambda[T_{ja}\mid Y_j=y]}{E_\lambda T_{ja}}-1,\\
 M_{ja}(y)&=d_0 u_{ja}\left(E_\lambda[\psi_{h_j}(z_j)\mid Y_j=y]
                                    -E_\lambda\psi_{h_j}(z_j)\right),\\
 E_{ja}(y)&=M_{ja}(y)-D_{ja}(y).
 \end{aligned}                                                     \tag{5}
$$
Use the two actual transported differences $12,23$ with the electric face $01$, including the original periodic centers. The additional constants in $M$ have zero derivative. All conditional averages in (5) can be computed on a **single interior** with its full fixed tangents. The denominator in that computation integrates the ordinary Wilson weight with the same fixed tangents. This is because each face has radial span at most one, and all of the source is strictly inside the wall. The outer integrating factor cancels at that fixed wall. This does not make the $\lambda_j$ independent.

At a stopped incoming prefix let $\pi^-$ be the ordinary conditional law of $Y$. At the actual fresh link $z$ let $\pi=\pi_z$ be its ordinary child law. In particular $\pi$ is allowed to depend on the trial. Suppress the selected signs $\sigma_j$ in (5), and set
$$
    V=\prod_j(1+D_j),\quad d=\sum_j D_j,\quad m=\sum_j M_j,\quad
    e=m-d,\qquad N^-=E_{\pi^-}V,\qquad N=E_\pi V .
$$
In the notation of F §1 the true denominators are
$$
 N^-=\frac{B_0}{A_0\prod_j E_\lambda T_j},\qquad
 N=\frac{b}{a\prod_j E_\lambda T_j},\qquad
 \frac{Q(z)}{P(z)}=\frac{N}{N^-}.
$$
Indeed given the tangents the interiors are independent, and independent of all disclosures, by separation of the conditional Wilson density. This applies also on every compatible prefix with an incomplete record, before any conditioning on later success. The sign-specific tilt weights the incoming wall by $V/N^-$ and the child wall by $V/N$. In particular the single-box normalizations in (5) have **not** replaced the actual multi-box normalizers.

Use $f_z=E_{w/a}[F\mid Y]$ at this fixed prefix and trial, with $F=\nabla_z\log w$ in the common invariant frame. The exterior conditional given $Y$ is shared by $w/a$ and $we^{S_0}/b$, so $\|f_z\|\le12\beta$ and the same function occurs in all three covariances. With $V=1+d+v$ put
$$
  J=\frac{v-(N-1)d}{N}.
$$
Then exactly
$$
 L=\operatorname{Cov}_\pi(f_z,d+J),\quad
 G=\operatorname{Cov}_\pi(f_z,m),\quad
 C=\operatorname{Cov}_\pi(f_z,e-J).                              \tag{6}
$$
This follows by writing $(V-1)/N=d+J$. The formula uses the *difference* of the two ordinary site means $x/a-X_0/A_0$ and subtracts $\log(N/N^-)$ before differentiation. The constants from the parent cancel in the angular derivatives. Even if every local variable is centered under $\lambda_j$, $E_\pi d$ can be nonzero.

For clarity, if $\pi$ is obtained from an earlier ordinary wall law $\pi_0$ by a density proportional to $r$, each scalar or vector mean in (6) is
$$
 E_\pi A=E_{\pi_0}A+\Delta A,\quad
 \Delta A=\operatorname{Cov}_{\pi_0}(A,r)/E_{\pi_0}r.
$$
Thus each covariance of $f_z,B$ uses the original covariance plus
$\Delta(f_z B)-(E_{\pi_0}f_z)\Delta B-(E_{\pi_0}B)\Delta f_z-\Delta f_z\,\Delta B$.
For the tilted step use its own posterior, as in (4), or the exact $V/N$ representation above. No changing-wall covariance has been discarded. Below we bound (6) at the changed law itself.

### 3.1 A single ordinary test for the signed excesses

Fix thresholds $\alpha_j,\xi_j\ge0$ independent of the signs. Use
$$
 \begin{aligned}
 a_j(y)&=\max_{a=\pm1}(|D_{ja}(y)|-\alpha_j)_+,\quad
 c_j(y)=\max_{a=\pm1}(|E_{ja}(y)|-\xi_j)_+,\\
 A&=\sum_j\alpha_j,\qquad I=\sum_j\xi_j,\qquad
 U=\sum_j(a_j+c_j),\\
 W&=\prod_j(1+\alpha_j+a_j)-\prod_j(1+\alpha_j),\qquad
 Z=U+W.
 \end{aligned}
$$
These functions require the actual two evidence integrals per head in (5). In particular $E_{ja}$ uses the **same sign** as $D_{ja}$. For $a_j^*=\|a_j\|_{L^n(\lambda_j)}$ one has
$$
 E_\lambda Z\le
 \sum_j\left(\|a_j\|_1+\|c_j\|_1\right)
 +\prod_j(1+\alpha_j+a_j^*)-\prod_j(1+\alpha_j)=:\mathfrak z.   \tag{7}
$$
To check this expand $W$ by its nonempty subsets. Hölder under the actual joint ordinary law bounds each product of $k$ excesses by its $k$ marginal norms of order $n$, using the remaining exponent on the constant one. The estimate requires no conditional independence between walls. The exact $E_\lambda Z$ can always be used. There is no tail moment of order $n$ on the site error. For example if $a_j^*\le t$ and $\|c_j\|_1\le t$ then $\mathfrak z\le nt(2+\exp(A+nt))$ by telescoping the products.

Include the preliminary disclosures from the beginning, including all auxiliary randomness as disclosed. Use one nonnegative ordinary martingale $E_\lambda[Z\mid\mathcal H_i]$ of this **fixed** terminal observable in the filtration of F §5. If $E_\lambda Z>0$, its first crossing of $e^{\gamma R} E_\lambda Z$ has ordinary probability at most $e^{-\gamma R}$ by optional stopping. For zero expectation the forecasts vanish almost surely. On the complementary event at every incoming prefix and **every** trial,
$$
        E_{\pi^-}Z\le e^{\gamma R}\mathfrak z,\qquad
        E_{\pi}Z\le c^{-1}(24\beta)^3 e^{1+24\beta+\gamma R}\mathfrak z=:\zeta .     \tag{8}
$$
For the second bound fix the underlying unrevealed coordinates. Replacing one fresh link by any other value changes the six-face log weight by at most $24\beta$. At fixed $z$ its ratio to its own Haar integral therefore lies in $[e^{-24\beta},e^{24\beta}]$. The weight of these unrevealed coordinates in the child relative to that in the parent also divides by the trial density $P(z)$. A direct numerator comparison alone would give $e^{48\beta}$. For the sharper exponential in (8), $P(z)\ge e^{-24\beta}$ and on the cap of radius $(24\beta)^{-1}$ about $z$, the log weight is within $1/2$ of its value at $z$ by the force bound. The cap has probability at least $c/(24\beta)^3$ with $c$ as in §1.1. Integrate the positive numerator with $Z$ inserted over that cap in the parent, using that $Z$ reads no trial link. This gives $E_{\pi^-}Z\ge c(24\beta)^{-3}e^{-1/2} P(z) E_\pi Z$, proving (8) with slack. It covers trials of small ordinary density and costs no probability under a new law. The resulting event covers the whole sign family, with no $n\log2$ term. It is an alternative to the event for (4).

### 3.2 Nonlinear and mixed costs

Put $D_*=A+\zeta$, $V_*=\exp A-1-A+\zeta$ and $b_*=D_*+V_*$. The product expansion gives
$$
 E_\pi|d|\le D_*,\qquad E_\pi|e|\le I+\zeta,\qquad
 E_\pi|v|\le V_*,\qquad |N-1|\le b_* .
$$
Indeed terms of degree at least two in $|D_j|$ are bounded by the corresponding terms with $\alpha_j+a_j$. Those containing no excess have total at most $e^A-1-A$, and all others are dominated by $W$. This counts high simultaneous supports even when their coefficients are perfectly correlated. The same estimates hold at the parent. For $b_*<1$ define
$$
 J_*=\frac{V_*+b_*D_*}{1-b_*},\quad
 l_*=24\beta(D_*+J_*),\qquad c_*=24\beta(I+\zeta+J_*).          \tag{9}
$$
Then $E_\pi|J|\le J_*$ and $|L|\le l_*, |C|\le c_*$ by (6), since $|f_z-E_\pi f_z|\le24\beta$. For $b_*\ge1$ take the always valid $l_*=24\beta$, $c_*=12\beta(2+M/\sqrt2)$ of H (6), with $M=A_X\epsilon_\beta$. This large-error case gives no smallness.

The current price can also be read as an estimate with explicit corrections. Write $D_f(B)=\operatorname{Cov}_\pi(f_z,B)$. For $L$ the exact square before Taylor replacement is
$|D_f(d)|^2+2D_f(d)\cdot D_f(J)+|D_f(J)|^2$.
For $C$ it is
$$
 |G|^2+|D_f(d)|^2-2G\cdot D_f(d)
    -2G\cdot D_f(J)+2D_f(d)\cdot D_f(J)+|D_f(J)|^2 .
$$
In the second square the linear combination preceding the correction is $D_f(e)$. Thus (9) charges at most $2(24\beta)^2(I+\zeta)J_*+(24\beta J_*)^2$ for restoring the correction there, and the same expression with $I+\zeta$ replaced by $D_*$ in the first. This is the same-argument mixed term of CG418 (11), including at $r_i\ge6R/5$. The result bounds every scalar contribution together in the original covariance. It makes no assertion of orthogonality of individual conditional modes. Neither a cutoff in angular support nor a Haar projection has been used.

### 3.3 A numerical sufficient scale

Use the signed Taylor numerators and $\widetilde H_i=\tilde a_i^2\tilde b_i$ at exactly the degree and tolerance of H §5. For each nonnull original test use
$$
 Z_{i,\phi}=\int\phi^2\widetilde H_i^2\,dz,\qquad
 \rho_{i,\phi}=\phi^2\widetilde H_i^2\,dz/Z_{i,\phi}.
$$
With $U_D=\widetilde J_D/\widetilde H_i-D$, $U_C=U_G-U_L$, add $2L\cdot U_L+|U_L|^2$ to the first square and
$$
 2G\cdot U_G-2G\cdot U_L-2L\cdot U_G+2L\cdot U_L+
 |U_G|^2+|U_L|^2-2U_G\cdot U_L
$$
to the second. Integrate with the same $\rho_{i,\phi}$ throughout. By CG418 (13), $|U_L|,|U_C|\le R^{-16}$. Thus the two Gram numerators are at most $(l_*+R^{-16})^2 Z_{i,\phi}$ and $(c_*+R^{-16})^2 Z_{i,\phi}$ respectively. For null squares both quadratic forms vanish. Sum over the actual residual list with $\omega_i=(r_i-R)/R=(R+1-j(i))/R$ and $\omega_i^2$ respectively. With $\mathcal T$ the optimal joint Gram norm and $\mathcal P$ exactly as in A (24), $N_p\le2304nR^4$ gives
$$
 \begin{aligned}
 \mathcal T/\sqrt n&\le48R^2\sqrt{l_*^2+c_*^2}+48\sqrt2 R^{-14},\\
 \mathcal P/\sqrt n&\le48R^2\sqrt{l_*^2+c_*^2}
 +576\beta R^2\sqrt{4+(2+A_X/\sqrt2)^2}\,b_{\rm err}.
 \end{aligned}                                                    \tag{10}
$$
The second line uses A (20) with all its shell, angular and correction errors on the whole signed sum. It does not claim a bound on an independently unsigned expansion. The triangle inequalities are first per trial test and then over pivots, with no common optimizing test or history imposed. The empty list costs zero.

For a target $C_*>0$ and $\gamma>0$ fixed before the list, set
$$
       t=\frac{\min(1,\sqrt{C_*})}{2^{16}\beta R^2},
       \qquad \alpha_j=\xi_j=t/n .
$$
The following **one-box tail estimates** suffice for (51), eventually for each ordered list.
$$
 \boxed{\quad
 \max_{j\le n}\left\{\|a_j\|_{L^n(\lambda_j)},\,
                         \|c_j\|_{L^1(\lambda_j)}\right\}
                  \le e^{-2\gamma R}. \quad}                     \tag{11}
$$
In fact (7)–(8) give $\zeta\le t^2$ eventually, since $\beta=O_\delta(\log R)$ and the list is fixed. Then $D_*\le2t$, $V_*\le2t^2$, $b_*\le3t$ and $J_*\le16t^2$. Hence $l_*,c_*\le72\beta t$ and $48R^2\sqrt{l_*^2+c_*^2}\le\sqrt{C_*}/8$. The second term in the second line of (10) is at most $R^{-14}$ eventually by A (24). This would pay $\mathcal P/\sqrt n\le\sqrt{C_*}-(48\sqrt2+1)R^{-14}$. The leading constants and event exponent do not depend on the length, repetitions, two chosen heads or separation. The required onset may depend on them. The factor $1/n$ in the thresholds is a sufficient condition for the estimate by absolute summation.

At the moving cut use the exact likelihood correction $\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$ of CG418 (43)–(45). Use $(x-d_x)/(aR_0(h,z))-(X_0-d_{X_0})/(A_0R_0(h))$ for the ordinary site increment and subtract the corrected likelihood. With $M_c\le n(4R+1)^4$ and $v_c=6\lfloor R/8\rfloor^4$ add the one ordinary lower failure $M_c e^{-4v_c}$ and retain the square-root motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$ as in H. No tilted history probability replaces the ordinary one. This calculation uses endpoint trials only.

**Status.** Equation (11) here is unproved. It asks about integrated tails above a polynomial threshold on *one ordinary periodic wall*, without arbitrary positive core tests, held outer pins, diagonal predictions or supremum over the trial argument. It still detects coherent scalar modes. For instance $E_\lambda D_{ja}=0$ and $E_\lambda |D_{ja}|\le2$ by normalization, whereas (11) needs most of that variation to be absent. The log comparison (1) gives only $|D_{ja}|\le e^{B_1}-1$. H controls the site part of (5) at scale $32 d_0 |u_{ja}|\epsilon_\beta$, far above $t/n$. No estimate on the mixed tail follows from changing sign alone. This is a finite-volume comparison and a separate sufficient condition. It proves neither the leading price, its failure, nor a continuum or mass-gap statement.
