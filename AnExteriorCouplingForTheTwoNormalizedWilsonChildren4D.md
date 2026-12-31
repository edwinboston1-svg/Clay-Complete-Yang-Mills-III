# An exterior coupling for the two normalized Wilson children

27 December 2026. Here is a direct coupling for the between-child term at one physical endpoint. It uses neither an inverse gap nor a comparison of child variances. After conditioning on unordered wall pairs the conditional disagreement probability can be computed explicitly, with sign cancellation between boxes. I obtain a quantitative bound on the contribution of paths with enough local overlap. A complementary path expectation remains.

## 1. Ordinary pairs and the two normalizations

Use [Thick annulus §§1–2](RetainedWilsonEvidenceAcrossAThickAnnulus4D.md) for the full setup of CG418, RC327 and the LF274 residual order. Take the whole actual prefix, including earlier auxiliary disclosures and pins. Integrate everything missing in an incomplete record. Do not condition the current step on future success. Fix one fresh-link trial $z$ in the prescribed frame. The ordinary and tilted children are
$$
        p=w/a,\quad q=wT/b,\qquad (a,b,x)=\int w(1,T,X)dU.
$$
Use full unrestricted $T=\prod_j T_j$ directly. At the two heads use $01$ and the transported difference of $12$ or $23$, ordinary periodic centers in $\psi$, $H=\lfloor R/2\rfloor$, $u_j=32R\sigma_j/c_{h_j}$,
$$
 M_j=(H+1)^4 u_j\psi_{h_j}(z_j),\quad X=\sum_j M_j,\quad
 T_j=\exp\left(u_j\sum_{x\in z_j+[0,H]^4}\psi_{h_j}(x)\right).
$$
Write $(A_0,B_0,X_0)=\int(a,b,x)dz$. Incoming normalized kernels use $w/A_0,wT/B_0$. With $F=\nabla_z\log w$ including all six faces at the same argument, the derivatives of the likelihood increment $\log(b/a)-\log(B_0/A_0)$ and site increment $x/a-X_0/A_0$ are
$$
 L=E_qF-E_pF,\qquad G=\operatorname{Cov}_p(F,X),\qquad C=G-L .
$$
Let $U^0,U^1$ initially be independent ordinary children. Set $N=b/a$, $\Delta F=F^0-F^1$. The starting identities under $p\otimes p$ are
$$
 L=E\left[\Delta F\,\frac{T^0-T^1}{2N}\right],\qquad
 G=E\left[\Delta F\,\frac{X^0-X^1}{2}\right].                       \tag{1}
$$
They follow by expansion. All subsequent predictions keep these endpoints. For the analogous incoming comparison use the incoming pair, integrating the fresh variable independently in each copy and using $N^-=B_0/A_0$. There is no pairing of the two currents at different trials in (1).

The same construction applies verbatim with $T_j1_{B_j}$ and $b^b/a$ in [Ordinary stopping](OrdinaryStoppingAndSaturationOfTheSignedWilsonCore4D.md) (S). After integrating the interiors the two versions have positive evidence at every wall by S (4). For the retained version restore the original terms as in S (7)–(10). Below we work directly with (1), so no sector error is needed.

## 2. Conditional binary path law

Inside each disjoint lifted box $j$ select increasing full tangential walls at radii $H+3\le s_0<\cdots<s_m\le R-2$. Given all of the last walls, the joint exterior, including $F$, is conditionally independent of the interiors. First retain the two **ordered** exterior configurations up to and including those last walls, keeping all exterior evidence in both. The exterior joint law within either copy need not split across boxes. Condition also on the **unordered** pairs of tangential configurations at each earlier selected wall, separately per box. Denote all this information by $\mathcal D$.

Here are explicit kernels for the conditioning. In the region between consecutive walls integrate all normals and all unselected intermediate tangents with product probability Haar. Use the Wilson weights of the plaquettes belonging to this region, assigning a factor depending on just one selected wall only once. Denote the positive kernel by $K_{jr}(y,y')$ for passage from level $r$ to $r+1$. The weight nearer to the source gives an inner partition $A_j(y)$ at level zero. A plaquette has radial span at most one, so the ordinary conditional density in the selected walls given the last one is proportional to $A_j(y_0)\prod_{r<m} K_{jr}(y_r,y_{r+1})$ against product Haar. The conditional normalizer is its integral with **that last wall held**. The two such normalizers and inner factor products are unchanged by permuting earlier wall pairs. This calculation uses only free links on the chosen band and does not prescribe conditions on undisclosed exterior links.

Order each earlier pair by any fixed Borel order and denote the entries by $a_r,b_r$, suppressing $j$ here. At the last wall order them by actual copy, $a_m$ from copy zero. Ties have probability zero by the continuous densities, or one may randomize tied labels. Let $S_r=1$ if $a_r$ belongs to copy zero and $-1$ otherwise, so $S_m=1$. At a fixed $\mathcal D$ put
$$
 A_r=K_{jr}(a_r,a_{r+1})K_{jr}(b_r,b_{r+1}),\quad
 B_r=K_{jr}(a_r,b_{r+1})K_{jr}(b_r,a_{r+1}),\quad
 \tau_{jr}=(A_r-B_r)/(A_r+B_r).
$$
Conditional on $\mathcal D$ the bond variables $S_r S_{r+1}$ are independent with probabilities $A_r/(A_r+B_r),B_r/(A_r+B_r)$ of the two values. Indeed product Haar is invariant under the exchanges. In the conditional discrete density the only varying factors are exactly $A_r$ or $B_r$ according to these bonds. The map from earlier labels to bonds is bijective since $S_m=1$. Boxwise conditional factorization also holds here by the fixed ordered exterior. Consequently
$$
             h_j=E[S_0\mid\mathcal D]=\prod_{r<m}\tau_{jr}.       \tag{2}
$$
Changing the arbitrary order of an intermediate pair flips two adjacent signs. At the first pair it flips the sign of the difference it will multiply. The formulas below are independent of all ordering conventions.

## 3. The actual coupling, without an overlap divisor

At the first selected wall of box $j$ define $t_j(y)=E_p[T_j\mid Y_{j,0}=y]$, $m_j(y)=E_p[M_j\mid Y_{j,0}=y]$ by integrating the corresponding ordinary interior with that wall fixed. These predictions are unchanged if further exterior information, including the trial, is held. Write $t_j^\pm$ for the two entries at $a_0,b_0$ respectively, and analogously for $m_j^\pm$. Here the superscripts index pair entries, **not** the source signs. Put
$$
 c_j=\frac{t_j^++t_j^-}{2},\quad
 d_j=\frac{t_j^+-t_j^-}{t_j^++t_j^-},\quad
 v_j=\frac{m_j^+-m_j^-}{2},\quad
 \delta_j=d_j h_j,\qquad S=\sum_j v_j h_j .
$$
With $D_\pm=\prod_j(1\pm\delta_j)$, set
$$
  W=\frac{\prod_j c_j}{N}\frac{D_++D_-}{2},\qquad
  \chi=\frac{D_+-D_-}{D_++D_-}
       =\tanh\!\left(\sum_j\operatorname{artanh}(\delta_j)\right).
                                                                    \tag{3}
$$
All $c_j$ are positive, $|\delta_j|<1$ and $|\chi|\le1$. Conditional on $\mathcal D$ the two expectations of $T^0,T^1$ are $\prod_j c_j$ times $D_+,D_-$ respectively by (2) and conditional independence. Similarly $E[(X^0-X^1)/2\mid\mathcal D]=S$. Thus $E W=1$, and (1) gives
$$
     L=E[\Delta F\, W\chi],\qquad
     G=E[\Delta F\, S],\qquad C=E[\Delta F\,(S-W\chi)].          \tag{4}
$$
The product terms of every order are still present. In particular $\prod_j E_p T_j$ has not replaced $N$. The conditional label bias $\chi$ can vanish by signed cancellation with nonzero biases in each box. No estimate below assumes that it does.

Let $\Pi$ be the law of $\mathcal D$ under $p\otimes p$. The density $W$ on $\Pi$ is the actual pushforward of $(q\otimes p+p\otimes q)/2$ relative to $\Pi$. This follows by conditional expectation of $(T^0+T^1)/(2N)$. Given $\mathcal D$ under $W\Pi$, the conditional probability that copy zero was the tilted one in this random ordering is $(1+\chi)/2$, by the two conditional expectations just computed.

To couple the actual exteriors draw $\mathcal D$ under $W\Pi$ and one independent uniform random variable $U$ on $[0,1]$. For the tilted sample take exterior zero when $U\le(1+\chi)/2$ and exterior one otherwise. For the ordinary sample take exterior zero when $U\le(1-\chi)/2$ and exterior one otherwise. The resulting tilted marginal is the tilted exterior law, because the probabilities agree with those of the label in the random ordering, and likewise the ordinary marginal is the ordinary exterior law. Complete each selected exterior by its actual conditional interior law. This produces a coupling of the two original normalized children. The two chosen exterior indices differ with conditional probability $|\chi|$. Equality of indices makes the two exterior observations, including $F$, identical. Thus the coupling prices the difference of means directly:
$$
 |L|\le E_{W\Pi}[|\Delta F|\,|\chi|]\le24\beta E_{W\Pi}|\chi|.    \tag{5}
$$
This argument does not replace the integrated between-child term by the variances within children. For any bounded exterior test $g$ its two forecasts are
$$
 E_{W\Pi}\!\left[\tfrac{1+\chi}2 g^0+\tfrac{1-\chi}2 g^1\right],
 \quad E_{W\Pi}\!\left[\tfrac{1-\chi}2 g^0+\tfrac{1+\chi}2 g^1\right].
$$
The corresponding incoming comparison has $W^-$ using $N^-$ and the incoming ordered pair law. Updating the ordinary pair from the incoming law at the same trial in each copy changes the exterior weights. In single-wall notation the exact update of an ordinary wall mean of $v$ is $\operatorname{Cov}_{\pi_-}(v,p_y(z))/P(z)$, with $p_y(z)$ the wall-conditioned trial density, $P=a/A_0$, as in Thick annulus (1). In particular apply it to $v=\prod_j t_j$ to recover $N$ from $N^-$. This covariance is inside (3) through the actual updated normalizer. The construction is made anew at the child, without reusing the incoming pair distribution.

## 4. What the path overlap pays

Define
$$
 u_{jr}=1-|\tau_{jr}|=\frac{2\min(A_r,B_r)}{A_r+B_r},\qquad
 D_j=\sum_{r<m}u_{jr}.
$$
Then $|h_j|\le e^{-D_j}$. The addition formula for $\tanh$ and the triangle inequality on its arguments give $|\chi|\le\min(1,\sum_j |d_j|e^{-D_j})$. Thus (5) is valid with that upper bound under the actual normalized mixed pair law. For consecutive radii $s-1,s$ in one box the number of crossing faces is $J_s=24(2s-1)^3$ including the corners. Each integrated normal kernel ranges between $e^{-2\beta J_s}$ and $e^{2\beta J_s}$ up to one-wall factors which cancel in $A_r/B_r$. Hence
$$
                 u_{jr}\ge\frac{2}{1+\exp(8\beta J_s)}.
$$
For separated selected walls at distance at least $16(\lceil\beta\rceil+4)$ one can do better by the free-buffer exchange. In that case $|\log(A_r/B_r)|\le B_1$ with $B_1$ from [Free buffer §1](FreeBufferAndLocalSignedEvidenceInTheWilsonTrial4D.md) for **one** box. Indeed take the two inside and two outside tangents fixed and use the middle half of that interval, with the translated energy cubes and the $160 R^3$ times width vertex bound of [Two scales §3](TwoScalesInTheLowSpectrumOfTheSignedWilsonBlock4D.md). The data now have no other-box terms inside the comparison. Consequently $D_j\ge 2m/(1+e^{B_1})$ for such a partition. Both deterministic allowances fail to give the required logarithmic growth. In particular even the latter lower bound tends to zero on the two-loop schedule. This is a statement about the bound, not a lower bound on the probability of any poorly coupled paths.

To see the remaining terms under a common test, at each fixed trial use the **one** probability
$$
 \Xi=\tfrac12(1+W)\Pi,\qquad
 a_L=\frac{2W\chi}{1+W},\quad a_G=\frac{2 S}{1+W},\quad a_C=a_G-a_L .
$$
This gives $D=E_\Xi[\Delta F a_D]$ by (4), and
$$
 \begin{aligned}
 E_\Xi a_C^2
  &=2E_\Pi[(S^2+W^2\chi^2-2SW\chi)/(1+W)],\\
 E_\Xi a_L^2&=2E_\Pi[W^2\chi^2/(1+W)] .
 \end{aligned}                                                    \tag{6}
$$
In particular the quadratic test in the pair variables has a genuine mixed term. The actual current square still uses the square **after** conditional expectation.

Let $\mathcal G$ be the set of pair paths where $D_j\ge40\log R$ for all $j$. Use $A_X=32(H+1)^4\sum_j|u_j|$. Then $|S|\le A_X R^{-40}/2$, $|\chi|\le n R^{-40}$ on this set, so
$$
 |D-D'|\le e_D,\quad D'=E_\Xi[1_{\mathcal G^c}\Delta F a_D],
 \quad e_L=48\beta n R^{-40},\quad e_C=24\beta(A_X+2n)R^{-40}.   \tag{7}
$$
These bounds are deterministic on integrating the pair kernels at the actual trial. The full signed contribution from the remaining paths satisfies
$$
 |D'|^2\le (24\beta)^2 E_\Xi[1_{\mathcal G^c} a_D^2]
       \le(24\beta)^2 B_D^2 \Xi(\mathcal G^c),
 \quad B_L=2,\quad B_C=A_X+2 .                                    \tag{8}
$$
In (6) one can insert the same indicator for the first bound in (8). This keeps cancellation of the two signs of the same test, including high simultaneous supports in (3). It does not bound a small conditional probability by a statement about the frequency of histories.

## 5. Two original matrix tests

Use exactly the CG418 Taylor weights $\widetilde H_i=\tilde a_i^2\tilde b_i$ with degree and tolerance as in H §5 of [Held exterior](HeldExteriorAndTheSignedScalarOfThePinnedWilsonTrial4D.md). With $Z_{i,\phi}=\int\phi^2\widetilde H_i^2\,dz$, $\rho_{i,\phi}=\phi^2\widetilde H_i^2 dz/Z_{i,\phi}$ and $U_D=\widetilde J_D/\widetilde H_i-D$, put $v_D=D-D'+U_D$. Then $C'=G'-L'$ and $v_C=v_G-v_L$. The two Gram ratios integrate
$$
 \begin{aligned}
 &|L'|^2+2 L'\cdot v_L+|v_L|^2,\\
 &|G'|^2+|L'|^2-2G'\cdot L'
 +2G'\cdot v_G-2G'\cdot v_L-2L'\cdot v_G+2L'\cdot v_L\\
 &\quad+|v_G|^2+|v_L|^2-2v_G\cdot v_L
 \end{aligned}
$$
at the **same** $\rho_{i,\phi}$, including $r_i\ge6R/5$. The quadratic errors include both the path and Taylor restorations and their cross products. For $D=L,C$ let
$$
 p_{D,i}^2=(24\beta)^2\sup_\phi
     \int E_{\Xi_{i,z}}[1_{\mathcal G^c}a_D^2]\,d\rho_{i,\phi}(z).
$$
By (7)–(8) and CG418 (13) the Gram numerators are at most $(p_{D,i}+e_D+R^{-16})^2 Z_{i,\phi}$, trivially for zero squares as well. There is no summation of forecast losses across unrelated conditional laws. Take
$$
 P_*^2=\sum_i[\omega_i p_{L,i}^2+\omega_i^2 p_{C,i}^2],\qquad
 \omega_i=(r_i-R)/R=(R+1-j(i))/R.
$$
Use the actual residual count $N_p\le2304nR^4$ and [Local angular loss](LocalAngularLossInTheInvariantWilsonTransfer4D.md) (20),(24). With $B_*=\sqrt{4+(2+A_X/\sqrt2)^2}$ we obtain for $n>0$
$$
 \begin{aligned}
 \mathcal T/\sqrt n&\le P_*/\sqrt n+48R^2\sqrt{e_L^2+e_C^2}+48\sqrt2 R^{-14},\\
 \mathcal P/\sqrt n&\le P_*/\sqrt n+48R^2\sqrt{e_L^2+e_C^2}
                                 +576\beta R^2 B_* b_{\rm err}.
 \end{aligned}
$$
The path error is at most $R^{-16}$ eventually and the last term of the second line at most $R^{-14}$. The empty list costs zero. The suprema can differ and the sum uses each physical pivot once with the two displayed weights. The coupling uses no spectral comparison and no exception. Fix $C_*,\gamma>0$ and head constants before the ordered repeated list, allowing onset to depend on the list and separation. It remains to prove
$$
 \frac{(24\beta)^2}{n}
 \sum_{i,D}\omega_{D,i}\sup_\phi
    \int E_{\Xi_{i,z}}[1_{\mathcal G^c}a_D^2]\,d\rho_{i,\phi}(z)
 \le\left(\sqrt{C_*}-(48\sqrt2+3)R^{-14}\right)^2                 \tag{9}
$$
for this sufficient route, with $\omega_{L,i}=\omega_i$, $\omega_{C,i}=\omega_i^2$, on one ordinary event of success for all signs per placement, failure at most $C_{n,h,\delta}e^{-\gamma R}$. A stronger pointwise condition would be
$$
 \Xi_{i,z}(\mathcal G^c)\le
 \frac{(\sqrt{C_*}-(48\sqrt2+3)R^{-14})^2}
      {(1152\beta R^2)^2\,[4+(A_X+2)^2]} .
$$
The deterministic overlaps above do not establish it. The signs and all their posterior weights have been kept in (9), but cancellations after integrating the vector in (7) can still be lost by (8).

At the moving cuts keep S §3.1, in particular the four original likelihood retention logs, the two ordinary means with their separate deleted numerators and retained denominators, and the subtraction of the corrected likelihood. Retain the one lower failure $M_c e^{-4v_c}$ and the motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$ with $M_c\le n(4R+1)^4$, $v_c=6\lfloor R/8\rfloor^4$. No unproved pair-path probability is charged to that failure. This gives a finite coupling and an unpaid path estimate, with no conclusion on persistence, the continuum limit or a mass gap.
