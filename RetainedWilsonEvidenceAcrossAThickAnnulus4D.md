# Retained Wilson evidence across a thick annulus

27 December 2026. At a **single stopped trial** take several nonoverlapping three-wall collars. A quadratic sequence of cumulative weights pays for both the changes of the forecasts and the energy of their average. This restricts the outstanding spectral estimate to a positive interval with upper endpoint $O(\beta(\log R)^2/R^2)$ on larger regions. The interval belongs to the **actual marginal on the larger region**. It is not an estimate of the same eigenvalues on a thin collar. No count or lower bound on those eigenvalues is used.

## 1. Wall normalization audit

Use [Ordinary stopping](OrdinaryStoppingAndSaturationOfTheSignedWilsonCore4D.md) (S), [Free buffer](FreeBufferAndLocalSignedEvidenceInTheWilsonTrial4D.md) (B), [Three walls](LowEnergyOnThreeWallsOfASignedWilsonTrial4D.md) (T), [Held exterior](HeldExteriorAndTheSignedScalarOfThePinnedWilsonTrial4D.md) (H) and [Local angular loss](LocalAngularLossInTheInvariantWilsonTransfer4D.md) (A). For CG418 and RC327 use the actual LF274 residual order. Fix a placement, the full incoming history $h$ and one value $z$ of the fresh link in its prescribed invariant frame. Include all earlier evidence, paths, ancillary disclosures and all fixed plaquettes. Integrate what is missing, also in incomplete records. No conditioning on later acceptance is used. At the two transported heads $01$ against the transported differences of $12$ or $23$, use $H_0=\lfloor R/2\rfloor$, $d=(H_0+1)^4$, $u_j=\sigma_j32R/c_{h_j}$ and the ordinary periodic centers in $\psi$. The two observables are
$$
 X=d\sum_j u_j\psi_{h_j}(z_j),\qquad
 T^\sigma=\prod_j T_j,\quad T_j=\exp\left(u_j
              \sum_{x\in z_j+[0,H_0]^4}\psi_{h_j}(x)\right).
$$
Here $T^\sigma$ denotes the source and T the reference paper. Write $\mathcal B=\cap_j B_j$ for the sectors in S (4) and $T^b=T^\sigma 1_{\mathcal B}$. The indicator depends only on the cores. Use any one full tangential wall $Y$ at radius $s\in[H_0+3,R-2]$ around the sites, or the simultaneous collection for all boxes. For the formulas with all boxes take the latter. Define the two wall functions
$$
 t(y)=E_0[T^\sigma\mid Y=y]=\prod_j t_j(y_j),\qquad
 t^b(y)=E_0[T^b\mid Y=y]=\prod_j t_j^b(y_j).
$$
Here $t_j,t_j^b$ use $T_j,T_j1_{B_j}$ respectively in the same normalized single interior. Conditional on $Y$, the product Wilson integral on the interiors splits and the exterior integral cancels. This follows by radial span one and separation, since no pins or revealed data enter the interiors. It remains true at the actual pin. Write $m(y)=E_0[X\mid Y=y]$ for the ordinary site sum prediction.

Use $\ell=-,z$ to index the incoming and child integrations. Let $\pi_\ell$ be the corresponding **ordinary** wall probabilities. For the ordinary pinned weight $w$ put $(a,b,b^b,x)=\int w(1,T^\sigma,T^b,X)dU$, and denote their four integrals in $z$ by $(A_0,B_0,B_0^b,X_0)$. All Haar measures are probabilities. The exact wall normalizers are
$$
 \begin{array}{c|cc|c}
   &N_\ell=E_{\pi_\ell}t & N_\ell^b=E_{\pi_\ell}t^b&E_{\pi_\ell}m\\ \hline
   -& B_0/A_0&B_0^b/A_0&X_0/A_0\\
   z& b/a & b^b/a & x/a .
 \end{array}                                                       \tag{1}
$$
At $\ell=z$ the three children have densities $w/a,wT^\sigma/b,wT^b/b^b$. At $\ell=-$ use the three incoming denominators of (1). In particular if $r_\ell(y)=t(y)/N_\ell$, $r_\ell^b(y)=t^b(y)/N_\ell^b$, the original and retained relative predictions are $r_\ell-1$ and $r_\ell^b-1$. The two tilted wall measures are $r_\ell\pi_\ell,r_\ell^b\pi_\ell$. For a bounded exterior observation with conditional prediction $g_\ell(y)$ given that wall, its two forecasts are precisely
$$
            \int g_\ell r_\ell\,d\pi_\ell,\qquad
            \int g_\ell r_\ell^b\,d\pi_\ell .
$$
The ordinary conditional exterior prediction is common by separation. If the observed function also reads a core, its numerator must instead use the conditional integral with the indicated source inserted.

For example if $p_y(z)$ is the ordinary predictive trial density given $h,Y=y$, then $P(z)=a/A_0=\int p_y(z)d\pi_-$ and $\pi_z=p_y(z)\pi_-/P(z)$. The tilted trial densities are $Q=b/B_0$ and $Q^b=b^b/B_0^b$. Thus for $v=t,t^b$,
$$
 E_{\pi_z}v=E_{\pi_-}v+\operatorname{Cov}_{\pi_-}(v,p_y(z))/P(z).
$$
The ratios $Q/P=N_z/N_-$ and $Q^b/P=N_z^b/N_-^b$ retain these covariances. The same formula with $m$ gives the ordinary increment $x/a-X_0/A_0$. No boxwise factorization after averaging has been used.

The **pointwise** sector comparison at a fixed wall uses the full conditional kernel. For each $j$ first hold everything outside the internal links of the small lifted cube of S §2, including $Y$ and the trial. On that fiber there are $m_j\le64d$ links, the Wilson log oscillation is at most $24\beta m_j$, and the source after factoring its constant is $e^{-a_j K_j}$ for $a_j=|u_j|$. The cap of radius $a_j^{-1/2}$ in each link about the simultaneous maximizer costs at most $m_j(\log(1/c)+(3/2)\log a_j)$ in log mass and at most $1024d$ in source loss, $c=8/(3\pi^3)$. Consequently the integral with $1_{B_j^c}$ is at most $e^{-d}$ times the full integral there, by the threshold in S (4). Multiply by the positive weight of the other variables and integrate **both** sides. There is no replacement of a conditional normalizer by an unconditional one. Taking the union inside that integral gives, for $\eta=ne^{-d}<1$,
$$
 k(y)=t^b(y)/t(y)\in[1-\eta,1],\qquad
 k_\ell=N_\ell^b/N_\ell=\int k r_\ell\,d\pi_\ell\in[1-\eta,1],\qquad
 r_\ell^b=r_\ell k/k_\ell .                                    \tag{2}
$$
The proof is uniform in the prescribed wall value. It also proves the inequalities with arbitrary coarser exterior evidence, at each of the two normalizers. In particular $k_z-k_-=\operatorname{Cov}_{r_-\pi_-}(k,p_y(z))/Q(z)$. For any bounded exterior observation the retained minus original prediction equals $\operatorname{Cov}_{r_\ell\pi_\ell}(g_\ell,k)/k_\ell$. Moreover
$$
 \int|r_\ell^b-r_\ell|\,d\pi_\ell\le2(1-k_\ell)\le2\eta .
$$
Indeed the original tilted probability is the mixture with mass $k_\ell$ on the retained sector and complementary mass on its complement. This is a deterministic estimate for all histories in scope and all signs. The $P_0$ maximum in S (1) is needed only if testing a **different**, ordinary terminal excess. It never applies to a normalized tilted forecast.

## 2. Hilbert space at one trial

Use $p=w/a$, $q=wT^b/b^b$, $\mu=(p+q)dU/2$. Only for this comparison $q$ is the **retained** normalized child. Since $p$ is positive, $\mu$ has full support even though $q$ vanishes off its sector. Define
$$
 F=\nabla_z\log w,\quad F_0=F-E_\mu F,\qquad
 b_G=\frac{2p(X-x/a)}{p+q},\quad b_L=\frac{2(q-p)}{p+q},
 \quad b_C=b_G-b_L.
$$
At a wall $s$, $E_\mu[b_L\mid Y_s]=2(r_z^b-1)/(1+r_z^b)$ and $E_\mu[b_G\mid Y_s]=2(m-x/a)/(1+r_z^b)$, using that wall's version of (1). In particular the squared norm of the first prediction is
$$
             2\int (r_z^b-1)^2/(1+r_z^b)\,d\pi_z .                \tag{3}
$$
This is a control of the relative prediction in a norm adapted to the two child probabilities. It does not bound an unweighted high moment of $r_z^b$. The angular responses are $G=E_\mu[F_0 b_G]$, $L^b=E_\mu[F_0 b_L]$, $C^b=G-L^b=E_\mu[F_0 b_C]$. All inputs are centered and have norms at most
$$
    B_F=12\beta,\qquad B_G=A_X/\sqrt2,\quad B_L=2,\quad B_C=B_G+2,
    \qquad A_X=32d\sum_j|u_j| .
$$
These follow by conditional variance of $X$ with range at most $A_X$ in $p$, the two-density formulas and the six incident traces. Use $L^2(\mu)$, with three Euclidean components for the force. The law depends on $h,z$ and the signs. Projections on a smaller collection of coordinates use its exact marginal from $\mu$ and lift isometrically into this Hilbert space. In particular orthogonality is tested in that marginal at that very trial.

For either input $A=F_0$ or $A=b_D$, $D=L,C$, travel from the side of $A$ toward the middle of the buffer. Write $f_s=E_\mu[A\mid Y_s]$ in travel order. The exterior trial and its incident links are beyond the outermost wall, and both source inputs are on the inner side. As in T §1 take walls from $H_0+3$ to $R-2$. Conditional separation holds for the new $\mu$ because its extra multiplier $(1/a+T^b/b^b)/2$ lies entirely on the inner side. For $s$ preceding $r$ in travel order,
$$
 E_\mu[f_s\mid Y_r]=f_r,\qquad \|f_s-f_r\|^2=\|f_s\|^2-\|f_r\|^2.
$$
This is by conditional independence, without treating nonnested wall fields as a filtration.

## 3. The average and the loss it spends

Take a block of $3m$ successive walls with $m\ge1$. Use an entry at offset zero, an exit at offset $3m-1$, and centers at offsets $3j+1$ for $0\le j<m$. In this section $m$ counts collars, distinct from the site prediction in (1). At center $j$ take the three-wall collar $\mathcal C_j$ of links with both endpoints among those three radii, including their two sets of normals. The coordinate sets of the collars are disjoint. Crossing links between adjacent triples are in the full block but in neither collar. Take $\nu$ to be the marginal of $\mu$ on all links with both endpoints in the block. It integrates every unspecified variable, with no product assumption. Its density is smooth and positive, since the cut depends solely on integrated interior links and the ordinary summand is positive.

Write $x=f_{\rm entry}$, $y_j=f_{\rm center\ j}$, $y_m=f_{\rm exit}$. For each $j<m$ let $Y$ denote the central wall, $c$ the other collar variables, and $W$ the Wilson log weight of all faces meeting $Y$. Given all other variables the probability on $Y$ is $e^{W(Y,c)}dY/\int e^{W(\cdot,c)}dY=:k_c(dY)$, also its law given $c$. Every incident face lies in that collar. Use the positive operator $K_c=-\Delta_Y-\nabla_Y W\cdot\nabla_Y$ on the product of round three-spheres in $L^2(k_c)$ and
$$
 u_j=(I+(36\beta)^{-1}K_c)^{-1}y_j,\qquad
 d_j=E_\mu\operatorname{Var}_{k_c}y_j .
$$
The energy $\mathcal E$ is the squared full product gradient integrated in $\nu$. T §2 applies unchanged here. In detail the spectral multipliers give
$\|y_j-u_j\|^2+(36\beta)^{-1}\|\nabla_Yu_j\|^2\le d_j$. Differentiating the resolvent equation in $c$ gives the inverse applied to $(36\beta)^{-1}(\nabla_c\nabla_Y W)\nabla_Y u_j$. The mixed Hessian has operator norm at most $36\beta$ by at most six faces, three other links and trace bound two in each row and column. Thus $\|\nabla_c u_j\|\le\|\nabla_Yu_j\|$. No derivative of a redrawn observable has been commuted with conditional expectation. In particular
$$
 \mathcal E(u_j)\le72\beta d_j,\qquad
 d_j\le\|y_j\|^2-\|y_{j+1}\|^2,\qquad
              \|x-u_j\|^2\le\|x\|^2-\|y_j\|^2 .                 \tag{4}
$$
For the second inequality predict from all variables outside $Y$, which include the next designated wall even for the last center. For the last inequality the resolvent fixes constants and preserves conditional mean at fixed $c$. Hence $E_\mu[u_j-y_j\mid\text{all links off }Y]=0$, and $x$ reads only links off $Y$. Consequently $\langle x,u_j\rangle=\langle x,y_j\rangle=\|y_j\|^2$, while $\|u_j\|\le\|y_j\|$. This proves the smoothing estimate using the actual joint law. It also gives $E_\mu[u_j\mid Y_{\rm exit}]=y_m$.

Set $W_j=(j/m)^2$, $w_j=W_{j+1}-W_j=(2j+1)/m^2$, $u=\sum_{j<m}w_j u_j$. These weights sum to one. Put $a_j=\|x\|^2-\|y_j\|^2$. Convexity of the squared norm bounds $\|x-u\|^2$ by $\sum_{j<m}w_j a_j$. The disjoint coordinates give the exact identity $\mathcal E(u)=\sum_{j<m}w_j^2\mathcal E(u_j)$, since in each derivative coordinate at most one summand is active. Even if different collars are correlated in $\nu$, there is no cross term in this *gradient* sum. With $m^2w_j^2/4\le W_{j+1}$, (4) yields
$$
 \begin{aligned}
 \|x-u\|^2+\frac{m^2}{288\beta}\mathcal E(u)
 &\le\sum_{j<m}\big[w_j a_j+W_{j+1}(a_{j+1}-a_j)\big]\\
 &=\sum_{j<m}(W_{j+1}a_{j+1}-W_j a_j)=a_m .                    \tag{5}
 \end{aligned}
$$
This pays the change of the averaged vector by the loss of **this block**. It does not deduce a sum of squared predictions from the norm of their mean. Indeed if the mean cancels, (5) charges the resulting distance to the entry. There is no loss sum across different trials.

Let $P$ be the spectral projection of the positive weighted Laplacian for $\nu$ on $(0,\lambda]$, with
$$
                          \lambda=288\beta/m^2 .
$$
The null space consists of constants by positivity of the density and connectedness. The mean of $u$ is zero, so $\|(1-P)u\|^2\le\mathcal E(u)/\lambda$. Hence $\|(1-P)x\|^2\le2\|x-u\|^2+2\|(1-P)u\|^2\le2a_m$. The prediction of $A$ on the **whole block** equals $x$ by separation at its entry. In particular the exact coefficient vector of $x$ against this orthonormal family is that of $A$. It follows that
$$
       \boxed{\quad\|y_m\|^2\le\tfrac12\|x\|^2+
                      \tfrac12\|P A\|^2.\quad}                  \tag{6}
$$
This estimate is on the original exit and original low projection. The larger block, with all its normals and all boxes, is essential for the meaning of $P$. No global spectral gap is inferred from (5).

## 4. A lower endpoint for the remaining interval

Here is one unconditional check on the smallest modes, albeit at an exponentially small scale. It uses the actual block marginal. Let $M_0=640nR^3$ and $D$ the number of link coordinates in the block. For $n>0$,
$$
 \operatorname{Var}_\nu h\le
        \frac{D}{3}\exp(144\beta M_0+72\beta)\mathcal E(h).
                                                                    \tag{7}
$$
Order the links by the smaller radius of their two endpoints. At most $M_0$ links have a given smaller radius, since $(2r+1)^4-(2r-1)^4\le80R^3$ at the radii used, and each vertex has eight incidences. In particular $D\le3m M_0$. Write the density as a product of internal factors involving block links only and the remaining integral over omitted links. Dependence of this last integral on block coordinates occurs only through faces meeting both a block and an omitted link. They have a block link at the first or last level, since a square has radial span at most one. There are at most $12 M_0$ such faces. All other evidence, including the positive ordinary summand and the retained tilted summand with their own constants, is independent of the displayed coordinates in this integration. Thus the log oscillation of that last factor is at most $4\beta\cdot12M_0$. The log oscillation of the whole density when only one coordinate changes is at most $24\beta$ by its six faces, also after integrating. Both upper and lower bounds here use positive integration.

For two independent copies with law $\nu$ exchange any initial segment of coordinates. Every internal face split by this cut has a link at the level of the first unswapped coordinate, since the levels in a face differ by at most one. At most $6M_0$ internal faces split. Unsplit internal factors cancel in the ratio of the two product densities. Including both remaining integrals, the exchange changes the density by at most a factor $\exp(2\cdot4\beta(6M_0+12M_0))$. This also holds for an empty or full exchange.

Write the difference between $h$ on two samples as the sum of $D$ one-link changes along this exchange. By Cauchy its square is at most $D$ times the sum of their squares. Before the $i$th change exchange the preceding coordinates in the integral. By the ratio just proved, the resulting integral is bounded by that factor times the expectation for two independent samples where only coordinate $i$ of the first is replaced by coordinate $i$ of the second. At fixed other coordinates of the first, the conditional density of the first value and the marginal of the second are each at most $e^{24\beta}$ relative to Haar, by the single-coordinate bound and normalization. The conditional density of the first is also at least $e^{-24\beta}$. Half the two-Haar squared difference integrates to Haar variance, at most $1/3$ times the Haar energy on the unit three-sphere. Converting that energy back to the first conditional law costs at most $e^{24\beta}$. Summing, with the factor $1/2$ of the two-copy variance formula, proves (7). This calculation makes no independence assertion about a pair of coordinates of one sample.

Consequently $P$ may use the closed interval
$$
 \left[\frac{3e^{-144\beta M_0-72\beta}}{3mM_0},\,
                              \frac{288\beta}{m^2}\right]           \tag{8}
$$
with no omitted positive mode below it. The lower endpoint is far too small to remove the interval.

## 5. Original list and both squares

Use $k=\lceil 90\log_2 R\rceil$, $m=\lfloor R/(16k)\rfloor$ eventually positive. From each end use $k$ blocks of $3m$ walls. They fit since $6mk\le3R/8$ and the available length is at least $R/2-4$. Successive blocks in one direction have adjacent exit and entry walls, and the next entry norm is at most the preceding exit norm by separation. The two directions occupy disjoint blocks. The upper endpoint in (8) is at most $288\cdot32^2 \beta k^2/R^2$ eventually. For each input in its own direction let
$$
 H(A)=\sum_{j=0}^{k-1}2^{-(k-j)}\|P_j A\|^2
$$
with the projections lifted from the respective full block marginals, and $A_{\rm last}$ its last exit prediction. By induction in (6),
$$
       \|A_{\rm last}\|^2\le R^{-90} B_A^2+H(A),\qquad
       H(A)\le(1-2^{-k})B_A^2 .                                  \tag{9}
$$
Each projection uses orthogonality **within** that block. There is no Bessel sum across blocks. At each trial the finite rank projection onto (8) can be taken by spectral calculus, with no measurable choice of basis required. As in T, mapping each marginal to Haar $L^2$ by the square root density gives continuous resolvents locally in $z$ by the common elliptic form domain and smooth positive coefficients. Approximate the interval indicator pointwise by bounded continuous functions of the resolvent to see measurability. One may use the actual Borel endpoint conventions in (8), even at crossings.

By separation at the two final walls the original retained response is the pairing of the two exit predictions under their joint law. Thus for $D=L,C$,
$$
 |D^b|^2\le H(F_0) H(b_D)+3R^{-90} B_F^2 B_D^2 .                   \tag{10}
$$
For $A=b_L$ equation (9) bounds precisely (3) at its final wall. At that wall it also bounds the $L^1(\pi_z)$ difference from one after taking a square root by Cauchy with $E_{\pi_z}(1+r_z^b)=2$. Equation (10) retains every residual support without an angular or Haar correction. The contribution from $H(b_C)$ includes
$\|P_j b_G\|^2+\|P_j b_L\|^2-2\langle P_j b_G,P_j b_L\rangle$ at each block. The bound still uses Cauchy between the two ends.

Now take the **unrestricted** CG418 polynomials, same tolerance and degree as in H §5, $\widetilde H_i=\tilde a_i^2\tilde b_i$, $Z_{i,\phi}=\int\phi^2\widetilde H_i^2 dz$ and $\rho_{i,\phi}=\phi^2\widetilde H_i^2 dz/Z_{i,\phi}$ on nonnull tests. Put $\Delta=L-L^b$, so $C=C^b-\Delta$ and $|\Delta|\le24\beta\eta$ by (2). With $U_D=\widetilde J_D/\widetilde H_i-D$, $U_C=U_G-U_L$, the actual two integrands against this **same** test probability are
$$
 \begin{aligned}
 &|L^b|^2+2L^b\cdot(\Delta+U_L)+|\Delta|^2+2\Delta\cdot U_L+|U_L|^2,\\
 &|G|^2+|L^b|^2-2G\cdot L^b+2(G-L^b)\cdot(U_G-U_L-\Delta)\\
 &\qquad+|U_G|^2+|U_L|^2-2U_G\cdot U_L-2(U_G-U_L)\cdot\Delta+|\Delta|^2 .
 \end{aligned}
$$
This includes CG418 (11) in the outer shells. The middle term in the second expression is priced with the norm of the signed vector $G-L^b$ from (10). Use CG418 (13) on $U_L,U_C$. Hence with
$$
 p_{D,i}^2=\sup_\phi\int H(F_0)H(b_D)\,d\rho_{i,\phi},\qquad
 e_D=\sqrt3 R^{-45} B_F B_D+24\beta\eta ,
$$
the two original Gram numerators are at most $(p_{D,i}+e_D+R^{-16})^2 Z_{i,\phi}$, also for null squares. Take the respective suprema **after** (10), at each pivot, with no relation required between optimizing squares. With $\omega_i=(r_i-R)/R=(R+1-j(i))/R$, put
$$
       J^2=\sum_i(\omega_i p_{L,i}^2+\omega_i^2 p_{C,i}^2).
$$
For $n>0$, by $N_p\le2304nR^4$, $\omega_i\in[0,1]$ and A (20),(24),
$$
 \begin{aligned}
 \mathcal T/\sqrt n &\le J/\sqrt n+48R^2\sqrt{e_L^2+e_C^2}+48\sqrt2R^{-14},\\
 \mathcal P/\sqrt n &\le J/\sqrt n+48R^2\sqrt{e_L^2+e_C^2}
                  +576\beta R^2\sqrt{B_L^2+B_C^2}\, b_{\rm err}.   \tag{11}
 \end{aligned}
$$
The empty list has zero cost. This sums upper bounds of squared norms with deterministic weights, by Minkowski. For the second line compare the uncut angular currents directly to A's full signed remainder, retaining the errors for angular degrees, correction and shell selection. Restoring an error $e$ against a price $a$ in square-root units costs at most $2ae+e^2$ in square units. As $\beta=O_\delta(\log R)$, $A_X=O_{n,h}(R^5)$, the term with $e_D$ is at most $R^{-16}$ eventually and the term with $b_{\rm err}$ at most $R^{-14}$.

The actual unresolved sufficient estimate here is
$$
              J/\sqrt n\le \sqrt{C_*}-(48\sqrt2+3)R^{-14}.        \tag{12}
$$
This would imply the sufficient $\mathcal P$ price in A and both CG418 (51). All of (1)–(11) is deterministic at the indicated histories for every sign. Fix $C_*,\gamma$ and the two head constants before choosing the ordered repeated tuple, with onset allowed to depend on the tuple and separation. Estimate (12) is needed off one ordinary event per placement of mass at most $C_{n,h,\delta} e^{-\gamma R}$ common to all signs. Neither (7) nor the weights of (9) make the low projection small enough. Using just $H(A)\le B_A^2$ still permits $J/\sqrt n$ of order $\beta R^2(1+A_X)$. There is no claim of decay or that failure of (12) would disprove (51).

Retain S §3.1 for CG418 (43)–(45) after restoring the two original children. In particular the likelihood adds $\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$ and the ordinary site increment uses $(x-d_x)/(aR_0(h,z))-(X_0-d_{X_0})/(A_0R_0(h))$ before subtracting the corrected likelihood. Keep the single lower failure $M_c e^{-4v_c}$ and square-root motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$ with $M_c\le n(4R+1)^4$ and $v_c=6\lfloor R/8\rfloor^4$. This is a finite endpoint estimate. No continuum or mass-gap result is inferred.
