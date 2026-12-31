# Two scales in the low spectrum of the signed Wilson block

27 December 2026. I quantify the inverse loss in [Thick annulus](RetainedWilsonEvidenceAcrossAThickAnnulus4D.md) (T), replace the small end of that interval by a stronger finite estimate, and give a separate weighted bound using the actual signed projections. There remains an interval of positive energies on which the numerical estimate is insufficient.

## 1. Exponents and the original budget

Keep T §§1–2 for CG418 and RC327 at each LF274 pivot, and [Ordinary stopping](OrdinaryStoppingAndSaturationOfTheSignedWilsonCore4D.md) (S) for the two signs of each transported head. Take $n>0$ and
$$
 k=\lceil90\log_2 R\rceil,\qquad m=\lfloor R/(16k)\rfloor,\qquad
 M_0=640nR^3 .
$$
In T (8), writing $\lambda_0$ for the stated lower endpoint and $\lambda_1$ for the upper,
$$
 \lambda_0^{-1}=mM_0\exp(92160 n\beta R^3+72\beta),\qquad
 \lambda_1=288\beta/m^2.
$$
On the specific two-loop specialization of [Signed shell loss §5](SignedShellLossAndCollectiveWilsonScalars4D.md), $\beta=11\log R/(6\pi^2)+O_\delta(1+\log\log R)$. The log of the inverse has leading coefficient $168960/\pi^2$ on $nR^3\log R$ for a fixed list. In particular applying the inverse to the smoothed energy in T (5) would expose a factor as large as
$$
 \lambda_1/\lambda_0
     =(288\beta M_0/m)\exp(92160 n\beta R^3+72\beta).
$$
For example using no low subspace at all and just the lower endpoint gives an exit inequality with factor $1-(1+\lambda_1/\lambda_0)^{-1}$ by weighted Cauchy in T (5). The $k$th power tends to one. The number of blocks available does not pay that factor.

By contrast fix $C_*>0$ and $\gamma>0$ before the ordered tuple with repetitions, and put
$$
 b_R=\frac{\sqrt{C_*}-(48\sqrt2+3)R^{-14}}{48\sqrt2 R^2}.
$$
A sufficient uniform bound is $p_{L,i},p_{C,i}\le b_R$ for the prices of T §5, eventually. This follows from $N_p\le2304nR^4$ and the two deterministic weights bounded by one. It is stronger than the weighted requirement. If estimating the low projections by fractions $H(A)\le \theta_A B_A^2$, this uniform route needs
$$
 \sqrt{\theta_F\theta_D}\le b_R/(12\beta B_D),\qquad D=L,C.
$$
Here $B_L=2$, $B_C=2+A_X/\sqrt2$ and $A_X=32(\lfloor R/2\rfloor+1)^4\sum_j|32R/c_{h_j}|$. Thus the right sides are of orders $1/(\beta R^2)$ and $1/(\beta R^7)$ for fixed nonempty data. Truncating a large upper bound at the trivial norm still allows fractions of order one. This is an audit of a sufficient bound only.

## 2. Whose loss is being spent

At one history $h$ and one trial $z$ use $p=w/a$ and $q=wT^b/b^b$ with the retained evidence $T^b$, and $\mu=(p+q)dU/2$. The original tilted child is $wT^\sigma/b$ and the parent denominators are $A_0,B_0^b,B_0$, as in T (1). Fix **one** law among $p\,dU,q\,dU,\mu$ or the original tilted child and fix a square-integrable terminal input on one side of the free region. All these measures have the same conditional kernel on the central wall given the other links there. Indeed every non-Wilson factor is interior and constant on that fiber for the given complement, almost surely in the specified measure. The three-wall and block marginals are smooth and positive, also for the retained child by S (4). The law used for all other averages is the chosen law. For the two signed currents choose $\mu$ throughout, since
$$
 \operatorname{Var}_\mu h=
 (\operatorname{Var}_p h+\operatorname{Var}_q h)/2+
                      (E_p h-E_q h)^2/4 .
$$
In particular proving only the first two variance bounds would omit a required term.

Use the conditional projections $x,y_j,y_m$ and central resolvents $u_j$ under this one law as in T §3. The entry forecast $x$ can be tested against $u_j-y_j$ exactly because it is measurable off that center and conditional mass is preserved. Put $a_j=\|x\|^2-\|y_j\|^2$. Then $\|x-u_j\|^2\le a_j$ and $\mathcal E(u_j)/(72\beta)\le a_{j+1}-a_j$. In the distance bound the $i$th increment $a_{i+1}-a_i$ is used with weight $\sum_{j>i}w_j=1-W_{i+1}$, since $a_j=a_0+\sum_{i<j}(a_{i+1}-a_i)$. In the energy bound it is used with weight $m^2 w_i^2/4\le W_{i+1}$, with $W_j=(j/m)^2$, $w_j=W_{j+1}-W_j$. The initial loss $a_0$ occurs once, only in the distance. Thus the weights on every increment add to at most one. This coefficient check uses the disjoint gradient supports of the smoothed collars, including both normals per collar and no shared tangent level. It precedes multiplication by any trial test weight. Integrating the inequality at the same $z$ against any of the original nonnegative $\rho_{i,\phi}$ preserves it. No integration over arguments from a different law and no identification of different pivots is required.

## 3. A smaller inverse bound by widening both edges

Locate the two groups of $k$ blocks **inside** $[17R/32,31R/32]$ with all levels integer. This is possible for large $R$ since $6mk\le3R/8$. Predict inward from the original exterior input and outward from the original interior input. The initial unused walls can only decrease the entry norms and the two final walls still separate the inputs. The change from T §5 leaves its proof and budgets unchanged with these block positions.

For a block with $3m$ consecutive radii, enlarge it by $m$ radii at each end. Take the Wilson probability with free boundary on the enlarged induced graph for each box separately, retaining all internal plaquettes and all links with both endpoints in that graph. Denote the product of their block marginals by $\nu^\circ=\otimes_j\nu_j^\circ$. All edges of the enlarged annuli lie strictly in the free buffer eventually. For $\nu$ the true block law from §2, write $J=d\nu/d\nu^\circ$.

Let $B_n$ be the right side of [Free buffer](FreeBufferAndLocalSignedEvidenceInTheWilsonTrial4D.md) (B) equation (1), with $L=\lceil\beta^{1/3}\rceil$. Then
$$
                  \operatorname{osc}\log J\le2 B_n.                \tag{1}
$$
To verify this, at fixed displayed block links the remaining integral divides into an interior and an exterior integration, up to common factors depending only on the block. The ordinary, tilted or normalized mixture multiplier lives on the inner side and may couple boxes there. Exterior evidence may couple boxes on the other side. In the free comparison each integration instead ends at the corresponding free boundary of the enlarged annuli. For the ratio of the inside integrals at two block configurations use the two possible inner data (actual or free) and these two displayed configurations as outer data. For the outside integrals interchange the roles. These are the partition cross ratios of B §1. For a free end simply omit the plaquettes leading out of the enlarged graph and integrate any unused variables with probability Haar. The common part contains the buffer used for the exchange. No omitted interaction meets the selected cut or the energy cubes.

Here is the check on the changed width. Choose cuts in the middle half of each margin, at least $m/4$ integer choices eventually, since $m/\beta\to\infty$. The translated cubes of side $\lceil\beta\rceil+1$ in B §1.1 needed for those cuts, with one extra step of clearance, can all stay inside the margin. There are at most $160 n R^3m$ vertices available using the surface count of T §4. The energy sum for the two copies averaged over cuts is at most $2\cdot4\cdot1800\cdot160\cdot4\,nR^3/\beta<2^{26}nR^3/\beta$. The face grids, corner count and seam comparisons of B §1.2 thus give $B_n$ per margin with the same constants. This proves (1). It compares densities of marginals on the **same** block coordinates, including both normalizers. It gives neither independence under $\nu$ nor a right to change the endpoints of a current.

For the reference box there is a Poincaré bound
$$
 \operatorname{Var}_{\nu_j^\circ} h\le C_{\rm a}
                    \int|\nabla h|^2 d\nu_j^\circ,\qquad
 C_{\rm a}=3200mR^3\exp(2^{23}\beta mR^2+72\beta).                \tag{2}
$$
Lift $h$ to the enlarged free graph and use the single-link exchange proof of T §4 there. It has at most $5m\cdot640R^3$ links and no integrated boundary factors. Order positive links by the signed axis attaining the largest absolute coordinate of the base in the lift, breaking ties by axis index. Within each of the eight classes order by one fixed coordinate other than the chosen axis, then arbitrarily. At any initial segment of this order the number of split plaquettes is at most $2^{20}mR^2$, as follows.

* A square with two classes among its positive bases has a base where the magnitudes of two coordinates differ by at most two, one of them maximal. Indeed the bases differ by at most one in sup norm, and the same dominant axis cannot switch sign at these radii. There are at most $4\cdot3\cdot 2\cdot 5m\cdot10\cdot(3R)^2$ possible vertices of this kind. Choose the ordered pair, sign and level of the maximal coordinate, the other nearly maximal coordinate and the last two coordinates. Each vertex contributes at most four links and six incident squares per link.
* A split square entirely in a single class must be at the active ordering coordinate or cross to it. One of its bases has that coordinate fixed, since the bases span at most one in that coordinate. For this active class there are at most $5m(3R)^2$ such vertices. Use the same incidence bound.

The sum is less than the stated bound. In the two-copy product each split plaquette costs at most $8\beta$ in log ratio. Conditional coordinate and marginal density conversions against Haar cost at most $72\beta$ as in T (7), with Haar variance constant $1/3$. This proves (2), since the lifted function has zero derivatives on the other coordinates. The argument deliberately orders all links of the enlarged graph **before** marginalization.

Tensorizing (2) and comparing by (1) proves
$$
           \operatorname{Var}_\nu h
           \le C_{\rm a} e^{2B_n}\mathcal E_\nu(h).              \tag{3}
$$
Indeed use the reference mean as a candidate center in $\nu$, then the upper density to bound variance and the reciprocal lower density to return the energy. Tensorization follows by the orthogonal subset decomposition below. Thus the new lower endpoint is at least $e^{-2B_n}/C_{\rm a}$. Its inverse has log $O_\delta(nR^3\beta^{2/3}+R^3)$ since $m=O(R/\log R)$. This is asymptotically smaller than the first log in §1. Its product with $\lambda_1$ still diverges rapidly.

## 4. Signed estimates inside the remaining interval

The following refinement depends on the actual two predictions, their normalizers, and the support of their difference. It works at any $0<\lambda\le\lambda_1$ and only involves integrals of block densities and predictions against the reference. At the fixed child let $J_0,J_1$ be the densities of the ordinary and retained block probabilities against $\nu^\circ$. Thus $J=(J_0+J_1)/2$. Write $m_{\rm in}$ for the ordinary conditional expectation of $X$ at the inner boundary of the block, and $f_{\rm out}$ for the common conditional exterior prediction of the **uncentered** force at its outer boundary. With $F_0$ centered as in T §2 form
$$
 \begin{aligned}
 g_F&=J(f_{\rm out}-E_\mu F),\\
 g_L&=J_1-J_0,\qquad g_G=J_0(m_{\rm in}-x/a),\\
 g_C&=J_0(m_{\rm in}-x/a)+J_0-J_1 .
 \end{aligned}                                                     \tag{4}
$$
For example $J_1/J_0=t^b/N_z^b$ at the inner wall, with $N_z^b=b^b/a$ from T (1). In general $J_0$ is not a product. The retained change of the exterior prediction is already present in $J_1$ and does not cancel on integrating $f_{\rm out}$. Each $g_A$ has zero reference mean and is exactly $J E_\mu[A\mid\text{block}]$ for $A=F_0,b_L,b_G,b_C$. This follows by separation, including for the mixture. The conditional force is common to the two children given the block even though its unconditional means can differ. For the incoming version use $X_0/A_0$ and $B_0^b/A_0$ instead, with its own block densities.

On the product reference let $E_i$ integrate box $i$ alone, holding **all** other coordinates. For each subset $S$ of the $n$ boxes write
$$
             h_S=\prod_{i\in S}(1-E_i)\prod_{i\notin S}E_i h.
$$
These are orthogonal in the reference because the coordinate projections commute. For block functions of finite energy,
$$
 \sum_{S\ne\varnothing}|S|\|h_S\|_\circ^2
   =\sum_i\|(1-E_i)h\|_\circ^2
   \le C_{\rm a}\mathcal E_\circ(h).                              \tag{5}
$$
Use (2) on each fiber. This includes all multiple-box interactions, even if their coefficients depend on every link. For a source $A$ set
$$
 K_A=\frac{C_{\rm a}}{\inf J}
                 \sum_{S\ne\varnothing}\frac{\|(g_A)_S\|_\circ^2}{|S|}.
$$
The numerator for the signed channel includes, on each subset, the term $-2\langle(g_G)_S,(g_L)_S\rangle_\circ$. Let $P_{\le\lambda}$ project onto the positive spectral interval up to $\lambda$ **in the actual block marginal $\nu$**. Then
$$
              \|P_{\le\lambda} A\|_\mu^2\le
              \min\{B_A^2,\lambda K_A\}.                          \tag{6}
$$
To prove this set $h=P_{\le\lambda}A$. Its squared norm is $\int h\cdot g_A\,d\nu^\circ$. Apply subset Cauchy with (5), then $\mathcal E_\circ(h)\le\mathcal E_\nu(h)/\inf J$ and $\mathcal E_\nu(h)\le\lambda\|h\|_\nu^2$. Divide only when the norm is positive. This proves (6) for the **whole** interval at once, with no factor counting eigenfunctions. No reference basis has been asserted orthogonal for the physical inner product. The only price of using (5) is the exact change in (4) and the inverse minimum displayed in $K_A$.

For $A=b_L$ the sum of subset squares before weighting is exactly $\int(J_1-J_0)^2 d\nu^\circ$, and its integrand is $J_0^2(t^b/N_z^b-1)^2$. For $A=b_C$ it is the square of the last signed combination in (4). They may be substantially smaller than the generic bound. The unconditional estimate obtained here for either and for the force is
$$
 K_A\le C_{\rm a}\frac{\sup J}{\inf J}
          \|E_\mu[A\mid\text{block}]\|_\mu^2
           \le C_{\rm a} e^{2B_n} B_A^2 .
$$
The last allowance does not pay the thresholds in §1. Thus (6) is a source-specific estimate with a numerical limitation. This computation does not bound the actual signed subset integrals by their needed small scale.

## 5. Applying the estimates

In T (9) one may bound $H(A)$ by
$$
            H^*(A)=\sum_{j<k}2^{-(k-j)}
                  \min\{B_A^2,\lambda_1 K_{A,j}\}
$$
for the successive blocks in the appropriate direction, using (6). At each $z$ use the product $H^*(F_0)H^*(b_D)$ in T (10) and then the original $\rho_{i,\phi}=\phi^2\widetilde H_i^2 dz/\int\phi^2\widetilde H_i^2 dz$, $\widetilde H_i=\tilde a_i^2\tilde b_i$. Write $p^*_{D,i}$ for the square root of the supremum of these integrals. The retained vector $C^b=G-L^b$ is priced **before** taking a supremum, including for the outer shells. With $\Delta=L-L^b$, $|\Delta|\le24\beta ne^{-d}$ by T (2), and $U_C=U_G-U_L$ the unrestricted Taylor errors, the two integrands are
$$
 \begin{aligned}
 &|L^b|^2+2L^b\cdot(\Delta+U_L)+|\Delta+U_L|^2,\\
 &|G|^2+|L^b|^2-2G\cdot L^b+
            2(G-L^b)\cdot(U_G-U_L-\Delta)+|U_G-U_L-\Delta|^2.
 \end{aligned}
$$
These retain all quadratic terms at the same argument and with both original child normalizers restored. Thus by CG418 (13), at the prescribed degree and tolerance the two Gram bounds hold with square-root prices $p^*_{D,i}+\sqrt3 R^{-45} B_F B_D+24\beta ne^{-d}+R^{-16}$, including the automatic null forms. Here $d=(\lfloor R/2\rfloor+1)^4$. With $J_*^2=\sum_i(\omega_i(p^*_{L,i})^2+\omega_i^2(p^*_{C,i})^2)$, $\omega_i=(r_i-R)/R=(R+1-j(i))/R$, T (11) gives eventually
$$
 \mathcal P/\sqrt n\le J_*/\sqrt n+R^{-16}+R^{-14},\qquad
 \mathcal T/\sqrt n\le J_*/\sqrt n+R^{-16}+48\sqrt2 R^{-14}.
$$
The first comparison includes the full signed angular corrections of A (20),(24) as in T. No price is summed over unobserved continuations of the same record. All calculations are at stopped prefixes, without a future survival tilt. Restore the moving cuts as in T §5 with the four retention logs, the two separately corrected site means and likelihood subtraction, the single lower failure $M_c e^{-4v_c}$ and the square-root motion term $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$.

The estimates above hold deterministically for the whole sign family at the indicated pins. They do not provide $J_*/\sqrt n\le\sqrt{C_*}-(48\sqrt2+3)R^{-14}$ off a single ordinary event of probability $\le C_{n,h,\delta}e^{-\gamma R}$ per placement. One obstruction to this derivation is the size of the inverse in (6) compared with the signed integrals in (4). No physical obstruction to (51) is proved. Neither the fixed positive gap in (3) nor (6) is a continuum conclusion.
