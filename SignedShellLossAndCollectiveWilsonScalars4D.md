# Conditional variance loss and collective scalars at one Wilson trial

27 December 2026. Finite-volume paper proof continuing [Local angular loss](LocalAngularLossInTheInvariantWilsonTransfer4D.md) (A) and [Slow angular modes](SimultaneousLayerFluctuationsInThePinnedWilsonReturns4D.md) (S). The calculation uses the two endpoint kernels of [CG418](https://chatgpt.com/library/file/libfile_fde3_f-5814aea28ffc8191bf55796f76e9a944_78ed59bab5b08191b94c49438ccfef53), with [RC327](https://chatgpt.com/library/file/libfile_fde3_f-652a7704e3ac819193e03b90bfff8c17_78ed59bab5b08191b94c49438ccfef53) and [LF274](https://chatgpt.com/library/file/libfile_fde3_f-ceeb4fe57d308191a926bce2f5e440e4_78ed59bab5b08191b94c49438ccfef53).

The one-link estimate below has no angular degree restriction. Its constant depends on **one crossing face**. The other five incident faces stay in the law. The calculation also bounds every direction of the simultaneous change of density, including correlated directions. The resulting control on collective transmission is incomplete. The single-wall scalar left at (23) below is one precise place the rate is lost.

## 1. Conditioning and orientation

Use the schedule, separation, ordered tuple with repetitions, ordinary periodic centers, two stencils and sign conventions of A §1 and S §1. Write $X$ for the site with coefficient $(\lfloor R/2\rfloor+1)^4 u_j$ and $S_0$ for the simultaneous core sum with coefficient $u_j=32R\epsilon_j/c_{h_j}$, for both F112 and F123. Fix all data preceding the current step in the prescribed residual order. This includes earlier boxes, paths, tethers, ancillary gauges and solved edges where available. At a stop use just the actual prefix. At an incomplete first record integrate the undisclosed variables. In particular none of the conditioning sigma fields below include acceptance of future cuts.

Fix one sign vector, prefix $h$, pivot $e$ and trial $z$. Write $w=w_h(z,U)$ for the full pinned ordinary weight, including all held factors. Use reference probability Haar $dz\,dU$. As usual
$$
 (a,b,x)=\int w(1,e^{S_0},X)\,dU,\qquad
 (A_0,B_0,X_0)=\int(a,b,x)\,dz .
$$
The two incoming densities are $w/A_0,we^{S_0}/B_0$. The predictive densities are $a/A_0,b/B_0$. Set $p=w/a$, $q=we^{S_0}/b$ and $\mu=(p+q)dU/2$ in the child. There is no differentiation of an unnormalized mixture. In the common invariant frame put
$$
 F=\nabla_z\log w,\quad F_0=F-E_\mu F,\quad
 b_L=2\frac{q-p}{p+q},\quad b_G=\frac{2p}{p+q}(X-x/a),\quad b_C=b_G-b_L.
$$
The identities of [the first note](WilsonCurrentsThroughOneJointSeparatingLayer4D.md) and S (1)–(2) give
$$
 \begin{aligned}
 L&=\nabla_z\log[(b/a)/(B_0/A_0)]=E_\mu[F_0 b_L],\\
 C&=\nabla_z(x/a-X_0/A_0)-L=E_\mu[F_0 b_C],\\
 \|F_0\|_2&\le12\beta,\quad \|b_D\|_2\le B_D,\quad
 B_L=2,\quad B_C=2+A_X/\sqrt2 .
 \end{aligned}                                                   \tag{1}
$$
Here $D=L,C$ and $A_X=32(\lfloor R/2\rfloor+1)^4\sum_j|u_j|$. The tilt and site miss the pivot. Unless a trial integral is explicitly displayed, expectations and norms below are **at this one child**. The estimates also hold on ordinary or tilted child kernels separately when used with their own centered variables.

Let $d(v)$ be minimum torus sup distance of a vertex to any center. Put $a_0=\lfloor R/2\rfloor+3$, $b_0=R-2$. For $a_0\le s\le b_0$ let $Y_s$ consist of all tangents with both ends at $s$ and $\mathcal Y_s=\sigma(Y_s)$. The links between $s-1$ and $s$ are normals. Define $\mathcal I_s$ to be the sigma field of the raw free links with at least one endpoint at distance $<s$, and $\mathcal O_s$ similarly with $>s$. These two sets of coordinates are disjoint. Given $\mathcal Y_s$ the two fields are independent. A face has radial span at most one. The mixture only adds the factor $(1/a+e^{S_0}/b)/2$ in the core and the trial is outside. All fields refer to the original link variables with the pins overwritten.

The boxes and their one-step collars are separate eventually by $a_m d_\infty(z_i,z_j)\ge\delta/3$ and the specified $R$. All intermediate tangents are unpinned since disclosed bases have radius at least $R+1$. Inside each box we may lift to ordinary cube coordinates. A tangent edge at $s$ has at most **one** incident face meeting $d<s$. In fact an edge along direction $i$ on this surface has a nonempty set of shared extreme coordinates among directions other than $i$. A perpendicular step reaching the interior from either end must remove every one of these extremes, so there must be exactly one and the step is prescribed. If one endpoint has an additional extreme in direction $i$, the other can still step in. This argument includes faces with just one inner vertex. Every such crossing face can contain two tangents at $s$ at a corner. We count it only once when changing one edge. We will not assume that the different changes are independent.

All tangents with **no** inward face can be dropped together from the conditioning of the inner field, since the whole inner weight misses them. If $P$ conditions on the remaining tangents, $T_s=T_s P$, and the nonzero input singular vectors of the single step are $P$-measurable. As a finite geometry check, enumeration of positive edges on a single lifted shell at radii $2,3,4,5,8$ gave respectively $1568,5232,12352,24080,98432$ tangents. Of those $704,1632,2944,4640,12032$ had no inward face, and every other tangent had one. This check counted both perpendicular signs in each of the other three directions. The shared-extreme argument above supplies the general proof.

Let $T_s f=E_\mu[f(Y_s)\mid\mathcal Y_{s-1}]$, with the output understood in the marginal norm at $s-1$. Use $a_0<s\le b_0$. Thus $T_s$ transfers **from the force towards the site**. The adjoint is the opposite prediction. In particular with $f_s=E_\mu[F_0\mid\mathcal Y_s]$ and $v_s=E_\mu[b_D\mid\mathcal Y_s]$,
$$
 f_{s-1}=T_s f_s,\quad v_s=T_s^*v_{s-1},\quad
 D=E_\mu[f_s v_s]=E_\mu[f_{s-1}v_{s-1}].                       \tag{2}
$$
For example the joint marginal of two tangents has density $(a_{s,s-1}/a+b_{s,s-1}/b)/2$ where the numerators are the two remaining integrals at fixed tangents. Divide by the appropriate output marginal in the conditional expectation. The adjoint follows by Fubini with that denominator canceled in its own output inner product. This is the fiber metric of A at lines 270–307. A more distant inner prediction is a further contraction by the same screening.

## 2. A centered change of density and the full covariance matrix

Fix $s$ and write $Y=Y_s$. Write $I$ for the coordinates in $\mathcal I_s$. For each tangent $j$ let $V_j$ consist of the other tangents in $Y$. The density of $I$ given $Y=y$ is
$$
       K_y(dI)=\frac{k_j(y,I)}{Z_j(y)}\nu_{j,V_j}(dI),\quad
 k_j=e^{\beta\operatorname{Re}\operatorname{tr} U_{\partial p_j}},
 \qquad Z_j(y)=\int k_j(y,I)\,d\nu_{j,V_j}.                   \tag{3}
$$
Here $p_j$ is the unique inward face just identified. Use $k_j=1$ when it is absent. To form $\nu_{j,V_j}$ keep **every** inner factor other than this face, including the core factor of the actual pinned child, and divide by its integral over $I$. All exterior and pure-tangent factors cancel between numerator and denominator of the conditional kernel. This checks why $\nu_{j,V_j}$ does not read $y_j$. It generally depends on all the other tangents and on $h,z,\epsilon$. In particular deleting this face is not an operation on the incoming kernel.

Set $W_j=Z_j/k_j$, $H_j=W_j-1$. Then
$$
 E[H_j\mid Y]=0,\qquad
 E[W_j u(I)\mid Y]=\int u(I)\,d\nu_{j,V_j}.                   \tag{4}
$$
The second identity is the cancellation used below. The first alone would not imply it. Let $a_j(Y)$ be any square-integrable coefficient with $E[a_j\mid V_j]=0$ in the **true marginal of $Y$**. For every $u\in L^2(\mathcal I_s)$,
$$
 E[a_j W_j u]=E\left[E[a_j\mid V_j]\int u\,d\nu_{j,V_j}\right]=0 .
                                                                    \tag{5}
$$
The bounded ratios at fixed volume justify these operations. In particular $u$ may be a function at a farther inner shell, the inner prediction of a signed scalar, or the measured input at $s-1$.

Let $\Sigma(y)_{ij}=E[H_iH_j\mid Y=y]$. The off-diagonal entries are $Z_i Z_j E[1/(k_i k_j)\mid Y=y]-1$. For $k$ in $[m,M]=[e^{-2\beta},e^{2\beta}]$, the inequality $k+mM/k\le m+M$ gives
$$
 E_\nu k\, E_\nu(1/k)\le(m+M)^2/(4mM).
$$
Using (3) in $E[W_j^2\mid Y]$ therefore yields, with $c_\beta=\cosh^2(2\beta)$,
$$
 0\preceq\Sigma(y),\qquad
 \Sigma_{jj}(y)\le c_\beta-1,\qquad
 u^\top\Sigma(y)u\le(c_\beta-1)\left(\sum_j|u_j|\right)^2 .     \tag{6}
$$
This last estimate is by conditional Cauchy. It covers the largest eigenvalue, including perfect positive correlation, at cost at most $k(c_\beta-1)$ on any $k$ coordinates. Directions with eigenvalue at least $t>0$ have dimension at most $k(c_\beta-1)/t$ on that compression. No exceptional direction is discarded.

For a scalar $f\in L^2(\mathcal Y_s)$ write
$$
 \mathscr D_s(f)=\|f-T_s f\|^2=\|f\|^2-\|T_s f\|^2 .
$$
Take $u=T_s f$ in (5) and sum. Expanding the **one** combined square by (4) proves
$$
 \left|E\left[f\sum_j a_j\right]\right|^2
 \le\mathscr D_s(f)\ E\left[\left(\sum_j a_j\right)^2+
                                  a^\top\Sigma(Y)a\right].       \tag{7}
$$
In detail $E[(f-u)\sum a_j W_j]=E[f\sum a_j]$, and conditionally on $Y$ the second moment of the multiplier is the displayed bracket. This is one simultaneous inequality even when many coordinates read the same neighboring fields. Replacing the bracket by its diagonal part has no justification here.

With $Q_j f=f-E[f\mid V_j]$, choose just $a_j=Q_j f$. The left side is $\|Q_j f\|^4$. This proves for **every angular degree**, with no Haar centering,
$$
          \max_j\|Q_j f\|^2\le c_\beta\,\mathscr D_s(f).        \tag{8}
$$
It also holds for each coefficient support in (7) of size one chosen separately at a given trial. For any fixed set of $k$ links, choosing all $a_j=Q_j f$ there gives $\sum_j\|Q_j f\|^2\le k c_\beta\mathscr D_s(f)$, with (7) available when the actual covariance is cheaper. These bounds apply componentwise to $F_0$ with the trace norm.


## 3. Accounting across shells and a scalar at a retained set

For a single signed channel at a single trial put $T=T_s$, $f=f_s$, $v=v_{s-1}$. The following two telescopes go in opposite directions,
$$
 \sum_{s=a_0+1}^{b_0}\mathscr D_s(f_s)
 =\|f_{b_0}\|^2-\|f_{a_0}\|^2\le (12\beta)^2,\quad
 \sum_{s=a_0+1}^{b_0}(\|v_{s-1}\|^2-\|v_s\|^2)
 =\|v_{a_0}\|^2-\|v_{b_0}\|^2\le B_D^2.                       \tag{9}
$$
In the joint two-shell space the cross identity is
$$
 E[(f-Tf)(v-T^*v)]=E[(Tf)(T^*v)]-D .                         \tag{10}
$$
Indeed $E[fv]=E[f(T^*v)]=E[(Tf)v]=D$ by (2). The sum of the lengths of the right sides of (10) is bounded by $12\beta B_D$ by Cauchy in (9). It does not follow that the sum of $|D|$ over shells has this bound.

There is a more direct deletion at any flat-face tangent $j$ meeting exactly one inward and one outward face. With $V=V_j$ and $P$ conditional expectation on $V$, the actual scalar and force satisfy
$$
 D=E[(P f_s)(P v_s)]+E[(Q_j f_s)(Q_j v_s)] .
$$
The proof of (8) with orientation reversed holds here because of the one **outward** face. Use it on $v_s$ with the next outer prediction $v_{s+1}$. Taking one such link $j(s)$ per shell, on a list of $L$ consecutive interior shells strictly between the two endpoints, gives
$$
 \left|D-\frac1L\sum_s E[(P_{V_{j(s)}} f_s)(P_{V_{j(s)}} v_s)]\right|
    \le 12\beta B_D\,c_\beta/L .                              \tag{11}
$$
The first loss at $s$ uses $f_s\to f_{s-1}$, the second uses $v_s\to v_{s+1}$. Each list is a sublist of (9) with no repetitions. The chosen flat tangent may depend on the trial. At corners the outward count need not be one, so (11) is only stated for the indicated flat-face choices. This is an alternative estimate. We do not add (11) to the losses in (10) or use either as a bound for the retained term.

For any subset $V$ of tangents let $p_V,q_V$ be the normalized marginal densities at this child. Write $m_V=E_p[X\mid V]-x/a$. The retained scalar is exactly
$$
 E[b_C\mid V]=2\frac{p_Vm_V+p_V-q_V}{p_V+q_V},\qquad
 E[b_L\mid V]=2\frac{q_V-p_V}{p_V+q_V}.                        \tag{12}
$$
This follows by integrating the signed densities in (1), including the denominator of the conditional expectation. For $C$ its squared norm is $2\int(p_Vm_V+p_V-q_V)^2/(p_V+q_V)$ against Haar on $V$. This contains the cross term $4\int p_Vm_V(p_V-q_V)/(p_V+q_V)$. In particular the factor $c_\beta/L$ in (11) multiplies **only** the error. Even though $c_\beta/L$ vanishes on the two-loop schedule for $L$ proportional to $R$, the factor $B_C$ and subsequent pivot sum prevent this error alone from meeting the target.

## 4. Collective linear correlations at all degrees

Choose any $M\ge1$ tangents $U_i$ on flat faces with no shared plaquette, for example the direction-0 central links of the stars of A §5. Their incident faces have four tangential and two normal staples. Write $V$ for **all** other tangents at $s$, $Z$ for all free links outside $Y_s$. Fix $V=v$ temporarily. Conditional on $Z,v$ the $U_i$ have a product of normalized densities
$$
 k_{i,Z}(u)=e^{2\beta A_{i,Z}\cdot u}/Z(A_{i,Z}),\quad
 Z(A)=\int e^{2\beta A\cdot u}\,du,\quad |A_{i,Z}|\le6 .
$$
The four tangential staples are fixed. Thus $|A_{i,Z}-A_{i,Z'}|\le4$. The law $\pi_v$ of $Z$ here is the actual conditional marginal. It includes the product of the $Z(A_{i,Z})$ from integration of the selected links. In particular the following averages use a single common $Z$ in their linear correlations.

For any $A,B$ of norm at most six at distance at most four there is a unit $u_*$ with $|A|-A\cdot u_*\le2$ and $|B|-B\cdot u_*\le2$. Indeed the minimum over the closed unit ball of the maximum of these two affine deficits equals
$$
 \max_{0\le t\le1}\{(1-t)|A|+t|B|-|(1-t)A+tB|\}
 \le \max_t\sqrt{t(1-t)}\,|A-B|\le2 .
$$
Use affine minimax on compact convex sets for the equality and the weighted quadratic-mean inequality for the bound. A component perpendicular to both vectors can bring a minimizer to unit length. The spherical ball of radius $r=1/(12\beta)$ at $u_*$ has Haar mass at least $8r^3/(3\pi^3)$, by the polar density. On it each normalized density is at least $e^{-4\beta-1}$. Consequently
$$
 \int\min(k_{i,Z},k_{i,Z'})\ge
 \kappa=\frac{e^{-4\beta-1}}{648\pi^3\beta^3}.                 \tag{13}
$$
This estimate uses the conditional variations of the **two** normal staples, not an exponent asserted for a different observation order.

Write $m_i=\int k_{i,Z}\,d\pi_v(Z)$. Let $u_i$ now denote a centered function in $L^2(m_i)$ in this section only. The coefficients may depend on $v$, with arbitrary angular degrees. Put $c_i(Z)=\int u_i k_{i,Z}$ and $d_i=E_{\pi_v}\mathrm{Var}_{k_{i,Z}}u_i$. Integrating the inequality
$\kappa |c_i(Z)-c_i(Z')|^2\le 2(\mathrm{Var}_{k_{i,Z}}u_i+\mathrm{Var}_{k_{i,Z'}}u_i)$
against independent draws of $Z,Z'$ gives
$$
 d_i\ge\eta\|u_i\|^2,\qquad \eta=\kappa/(\kappa+2).
$$
For $u=\sum_i u_i(U_i)$ the exact conditional quadratic form is
$$
 E[|u|^2\mid v]=\sum_i d_i+
        \sum_{i,j}\int\overline{c_i(Z)}c_j(Z)\,d\pi_v(Z).
                                                               \tag{14}
$$
The second term is positive as a **whole**. Individual off-diagonal entries may have either sign. Since $T_s u$ is measurable in $Z$, the conditional squared error of predicting $u$ by $T_s u$ is at least $\sum_i d_i$. This lower bound applies also if a scalar depending on $V$ is added, though then the right side of (14) must include the scalar square.

For a direction-independent estimate let $K_v$ map the orthogonal direct sum of the single-link spaces into $L^2(\pi_v)$ by the sum of $c_i$. Put $\Gamma_v=K_v^*K_v$. Jensen and Cauchy give $0\le\Gamma_v\le M I$. More precisely
$$
 \operatorname{tr}\Gamma_v
 \le\sum_i\iint \frac{k_{i,Z}(u)^2}{m_i(u)}\,du\,d\pi_v(Z)
 \le32 M(1+12\beta)^{3/2}.                                   \tag{15}
$$
Use the Hilbert-Schmidt kernel $k_{i,Z}/m_i$ with reference $m_i\,du$. For the last inequality the polar cap of radius $(1+t)^{-1/2}$ gives $Z(A)\ge e^t/[32(1+t)^{3/2}]$, $t=2\beta |A|$. Thus one factor of $k$ is bounded and the other averages to $m_i$. Restricting to centered spaces can only reduce the trace.

The subspace of $\Gamma_v$ above $H>0$ has dimension at most $32 M(1+12\beta)^{3/2}/H$ **at each $v$**. Its directions have the following worst-case loss, as do all combinations in the full space. On the lower spectral subspace replace $M$ in the denominator by $H$,
$$
  \mathscr D_s(u)\ge\frac{\eta}{\eta+M}\|u\|^2,
   \qquad
  \mathscr D_s(u_{\le H})\ge\frac{\eta}{\eta+H}\|u_{\le H}\|^2 .
                                                               \tag{16}
$$
Indeed (14) costs at most $\sum_i d_i+M\sum_i\|u_i\|^2$, or the corresponding expression with $H$, and one integrates in $v$. These inequalities concern the indicated pure subspaces. They cannot be added for an arbitrary mixture of the subspaces in the wall norm. The conditional direct sum is the coefficient metric, and (14) supplies the actual wall metric. In particular a rank bound in the coefficient metric is not a bound on the amount of signed current in those directions. The subspaces can be taken measurably using multiplication by $\sqrt{m_i}$ to identify the fibers with fixed Haar spaces, orthogonal centering, then the spectral projection of the measurable compact positive operator. One may intersect with invariants or close the resulting spaces in the physical norm.

There is also a simple estimate on a full wall of linear plaquette readings which avoids the overlap penalty. Take $M$ disjoint tangent squares with one private link each and no shared face between the private links. For centered half traces $l_i$ and deterministic coefficients $d$, use the true covariance matrix $\mathcal C$ of the $l_i$. Then
$$
 \mathscr D_s\!\left(\sum_i d_i l_i\right)
   \ge\frac{|d|^2}{2(1+12\beta)^2},\qquad
 0\preceq\mathcal C\preceq M I,\qquad \operatorname{tr}\mathcal C\le M .
                                                               \tag{17}
$$
For the variance claim, at fixed exterior of the private links each reading is a unit linear functional of a quaternion with density proportional to $e^{t x_1}$ in some rotated frame. A direct uniform variance bound is given below. Conditional independence then proves (17). In particular the relative loss on eigenvalues at most $H$ is at least $1/[2H(1+12\beta)^2]$ and on **every** direction it is at least $1/[2M(1+12\beta)^2]$. At most $M/H$ eigenvalues exceed $H$. Correlation of widely separated readings was not set to zero.


To prove the row bound in (17) write $x$ for the axial quaternion coordinate under $e^{t x}$ against Haar. The moment $u=E x^2$ is at least $1/4$, since on folding to $|x|$ the likelihood $\cosh(t|x|)$ is increasing. Integration of the derivatives of $x(1-x^2)^{3/2}e^{t x}$ and $(1-x^2)^{5/2}e^{t x}$ on $[-1,1]$ gives
$t E[x(1-x^2)]=4u-1$ and $t E[(1-x^2)^2]=5 E[x(1-x^2)]$. Thus for the normalized row density $p_t$,
$$
 E[(-\Delta p_t/p_t)^2]=E[(3tx-t^2(1-x^2))^2]=t^2(5u+1).
$$
Integration by parts on the round sphere as in A (1) gives
$\mathrm{Var}(x)\ge 9u/[9+t^2(5u+1)]\ge1/(4+t^2)$.
Each transverse variance is $(1-u)/3\ge1/(4+t)$ by the first identity and $x\le1$. The covariance is diagonal in this frame. Since $0\le t\le12\beta$ and $\beta\ge1$, both bounds imply (17).

## 5. Simultaneous support with retained-link-dependent coefficients

Here is a stronger estimate on a favorable part of the actual tangent wall. Work with private links as in §4. Let $D_i$ be the sum of their four **tangential** unit staples in quaternion dot-product coordinates. These and the decision whether $|D_i|\ge39/10$ are measurable in the other tangents $V$. For a favorable link set $n_i=D_i/|D_i|$. When $A=D_i+r$ with $|r|\le2$,
$$
 |A|-n_i\cdot A
   =\frac{|r|^2-(|A|-|D_i|)^2}{2|D_i|}
   \le\frac{2}{|D_i|}\le\frac{20}{39}.
$$
Hence for every outside $Z$, on the spherical cap of radius $1/(12\beta)$ about $n_i$ the normalized density is at least $e^{-(40/39)\beta-1}$. Writing $\rho_i$ for normalized Haar on this cap,
$$
                k_{i,Z}\,du\ \ge\ \kappa_*\,d\rho_i,\qquad
 \kappa_*=\frac{e^{-(40/39)\beta-1}}{648\pi^3\beta^3}.          \tag{18}
$$
Unlike a pair-specific overlap the measure on the right is independent of $Z$. The four retained tangential staples are essential to this particular exponent.

Given the retained tangents choose $M$ favorable private links by a measurable rule reading none of their values. For example first exclude all candidate centers from the retained list, compute all four-staple tests from their detours, then take the first $M$ successes and retain the unchosen centers too. Condition on the choice and the resulting retained data $V$. On each branch the choice event is constant in all selected links, so the conditional law in §4 and every normalizer used there remain valid. If there are too few successes mark the wall bad and retain everything. This convention is an internal disintegration, not an alteration of the residual order.

On a successful branch let $u(V,U)$ be a sum of functions each reading at most $k$ of the $M$ selected links, with arbitrary dependence on all the retained tangents. No factorization within one term or bound on angular degree is required. Put
$$
        B_k=\sum_{j=0}^{\min(k,M)}
                {M\choose j}(\kappa_*^{-1}-1)^j .
$$
Then
$$
         \mathrm{Var}(u\mid V)
        \le B_k\, E[\mathrm{Var}(u\mid V,Z)\mid V].             \tag{19}
$$
For the proof let $\rho=\bigotimes_i\rho_i$ and $P_Z=\bigotimes_i k_{i,Z}du_i$ at this $V$. In $L^2(P_Z)$ write the likelihood $d\rho/dP_Z$ as $\prod_i(1+h_i)$, with $h_i=d\rho_i/(k_{i,Z}du_i)-1$. The $h_i$ are independent, mean zero, with second moments at most $\kappa_*^{-1}-1$. The nonempty product terms are orthogonal. Terms with more than $k$ factors have zero pairing with $u$ by integrating a coordinate missing from each summand. Therefore
$$
 |E_{P_Z}u-E_\rho u|^2\le(B_k-1)\mathrm{Var}_{P_Z}(u).
$$
Add the conditional variance, average over the true $\pi_v$ and minimize over a scalar at fixed $V$. This proves (19), including all correlations between the retained-dependent coefficients. It extends by closure. Only the product **given $V,Z$** was used for the orthogonality. A product of marginal single-link laws after mixing over $Z$ would change the assertion.

For unrestricted simultaneous support $B_M=\kappa_*^{-M}$. This bound applies to every function on the selected coordinates, including nonlinear and collective ones. It is correspondingly weak. For a general test $f$ let $P_s^{\rm loc}$ be orthogonal projection in the physical $Y_s$ marginal onto functions supported on successful branches, of simultaneous support at most $k$ in the sum sense above, with zero conditional mean given $V$. The scalar $E[f\mid V]$ is **not** included. Write $Q_s^{\rm ext}$ for the orthogonal remainder of $1_{\rm good}f$ after this local projection, as an operator on $f$. It includes that scalar on good branches. Since $T_s f$ is $Z$-measurable, the triangle inequality after subtracting the conditional expectation on $(V,Z)$ gives
$$
 B_k^{-1/2}\|P_s^{\rm loc}f\|
   \le \sqrt{\mathscr D_s(f)}+\|Q_s^{\rm ext}f\|.              \tag{20}
$$
Indeed the good event is determined by $V$ so the conditional variance on good branches is at most the total conditional variance. This step explicitly allows cancellation by the residual part. The same statement works for the lower coefficient spectral space of (16) on good branches with $\kappa_*$ in place of $\kappa$ and $B_k^{-1}$ replaced by $\eta_*/(\eta_*+H)$, $\eta_*=\kappa_*/(2+\kappa_*)$. Use its **wall** orthogonal projection. One must leave the exceptional coefficient directions in the remainder there. Equation (16) with $M$ bounds them as well.

### Numerical range

The finite estimates above do not use a logarithmic slope. For the following power comparisons use the physical two-loop specialization $\beta=(11/(6\pi^2))\log R+O_\delta(1+\log\log R)$, as stated for the simultaneous Wilson schedule in [Information across Gaussian sections §1](InformationAcrossGaussianSectionsOfTheWilsonContactRing4D.md) and [Five interior layers](FiveInteriorLayersAndTheCappedWilsonPrediction4D.md#L226). The SU(2) coefficient is evaluated in [the target file](Aperanton/ClayCompleteJaffeWittenTarget4D.lean#L876). The comparison follows by $\log(1/a_m)=\log R+O_\delta(1)$ on this schedule. The mere assertion $\beta=\Theta_\delta(\log R)$ without the coefficient would not justify the following exponents. For another schedule keep the exact $B_k$.

Put $g=R^{-31/32}$. Each row below guarantees $B_k^{-1}\ge g$ eventually with a numerical leading one.

| Maximum simultaneous support $k$ | Allowed number $M$ of selected links |
|---|---|
| 1 | $\lfloor R^{3/4}\rfloor$ |
| 2 | $\lfloor R^{1/4}\rfloor$ |
| 3 | $\lfloor R^{1/8}\rfloor$ |
| 4 | $\lfloor R^{1/24}\rfloor$ |
| 5 | $\lfloor R^{1/512}\rfloor$ |

Indeed if $M\le R^a$, the exponent is at most $k(a+(40/39)11/(6\pi^2))+o(1)$. The last row has exponent less than $0.963$ before the $o(1)$ term, and all rows are strictly below $31/32$. In particular this includes **all** angular degrees on five simultaneous links, regardless of how large the degree in A's correction was. It does not include every function of six or more selected links. The same allocation $g$ works for the low coefficient space in (16) with $H=R^{3/4}$ on good branches, with no bound on $M$ beyond the available candidates. Its high coefficient space has the trace bound (15) divided by $R^{3/4}$ and the full loss in (16). At the full wall size the latter loss does not reach $g$.


## 6. Availability on bands with the endpoints fixed

Here is a uniform conditional estimate for the good events. At every shell take the stars in A on the negative 1-face in **all** boxes, using direction 0 and offsets $\pm2,\pm3$. At level $s$ there are $N_s=n(2\lfloor s/8\rfloor+1)^3\ge nR^3/4096$ candidates, with disjoint star links, and no plaquette meets two centers. Use the test that at least half the candidates satisfy $|D_i|\ge39/10$. This supplies every row of the table eventually. Failure of the test is called bad. For a failing star the sum of the four charges $2-\operatorname{Re}\operatorname{tr}(U_p)$ is at least $8-2|D_i|\ge1/5$, independently of the central link. Hence at a bad shell the tangent charge is at least $N_s/10$. These charges involve disjoint plaquettes at different $s$.

Take an interval from $u$ to $v$ in $[a_0,b_0]$ of length $b=v-u\ge b_{\min}=2^{34}$. This deliberately large absolute constant is to absorb arbitrary boundary weights. Fix the two endpoint tangents and **all coordinates outside** the internal tangents and the normals of these $b$ steps. The free weight is the Wilson exponential on touching faces. Charges on wholly fixed faces cancel. The core and trial factors are constant in this comparison. If at least $b/4$ internal shells are bad, the charge on the touching faces is at least $bnR^3/163840$.

For clarity, faces crossing one step have at most $2592 n R^3$ possibilities by $6n[(2R+1)^4-(2R-3)^4]$ and the mean-value bound. Tangent faces at one level obey the same bound. Only the two end crossings can touch both fixed and free links. Thus there are at most $5184 b nR^3$ touching faces, of which at most $5184 nR^3$ need the arbitrary charge bound four. The number of free links is at most $3456 b nR^3$ by the same two-level count with four directions and splitting into tangents and normals. On the product of caps of radius $\beta^{-1/2}$ at identity for those free links, every remaining face has charge at most $16/\beta$ by telescoping the four unit factors. The cap mass per link is at least $8/(3\pi^3\beta^{3/2})$. In the convention with exponent minus $\beta$ times charge, the log of the conditional denominator is therefore at least
$$
 -20736\beta nR^3-82944 b nR^3
 -3456 b nR^3\log(3\pi^3\beta^{3/2}/8).
$$
Since $20736/b_{\min}<1/(4\cdot163840)$, the numerator comparison proves eventually
$$
 \Pr_\mu\{\#\text{bad internal shells}\ge b/4\mid\text{fixed data}\}
            \le e^{-\beta b nR^3/327680}.                    \tag{21}
$$
This is a statement on the actual uncut density even conditional on both band ends. Uniformity in the imposed fields is essential. A marginal probability without conditioning would not control the same event times the square of a normalized mode. No sign union, pivot count or thinning hypothesis was used in (21).

For a unit input $f$ on $Y_v$ write $f_s=E[f\mid Y_s]$, $s\le v$. Then
$$
 \sum_{u<s<v}\|1_{{\rm bad},s} f_s\|^2
  \le E[|f|^2\#\text{bad internal shells}]\le b/3              \tag{22}
$$
eventually, by Jensen, (21) and conditioning on $Y_v$. This counts the total bad support for a unit input, not the union of individual bad shells. In particular the bound applies to arbitrary linear combinations in a singular subspace.

## 7. What survives without any polynomial truncation

Partition the steps from $b_0$ inward to $a_0$ into $q=\lfloor(b_0-a_0)/b_{\min}\rfloor$ bands of lengths between $b_{\min}$ and $2b_{\min}$, distributing the remainder, eventually $q\ge1$. On each band $I$ let $T_I$ be the actual composition of the inward $T_s$. Set $\lambda=R^{-63/64}$ and let $P_I$ be the input spectral projection of $T_I^*T_I$ on $(1-\lambda,1]$ in the centered physical marginal. These operators use all angular degrees. No correction is required here. Compactness follows from the bounded joint density ratio relative to the product marginals on the fixed compact space at each volume. The projections are measurable in the trial by the conditional kernel construction of A and spectral approximation. Everything can be restricted to gauge-invariant observables since the independent vertex gauges at the intermediate walls fix all pins and both trial endpoints.

Consider a unit $f=P_I f$ at the outer end $v$. Then $\|f_s\|^2\ge1-\lambda$ throughout the band. By (9) within this band, the sum of $\mathscr D_s(f_s)$ is at most $\lambda$. In particular (7) holds for the full simultaneous density change with that total budget and (8) gives at every step
$$
 \max_j\|Q_j f_s\|\le \sqrt{\lambda}\cosh(2\beta).
$$
This goes to zero on the stated schedule. But every one of these necessary conditions allows a coherent scalar that is individually predictable after any one omission.

There is a quantitative second condition. At the internal shells choose any row of §5 and use $P_s^{\rm loc},Q_s^{\rm ext}$ there. For $h_s=1_{{\rm good},s} f_s$ one has
$$
 \sqrt g\,\|h_s\|
 \le \sqrt{\mathscr D_s(f_s)}+(1+\sqrt g)\|Q_s^{\rm ext}f_s\|
$$
by (20). By (22), $\sum\|h_s\|^2\ge(b-1)(1-\lambda)-b/3\ge b/2$ eventually. Minkowski over these internal shells now gives
$$
 \boxed{\quad
 \left(\sum_{u<s<v}\|Q_s^{\rm ext} f_s\|^2\right)^{1/2}
 \ \ge\ \frac{\sqrt{gb/2}-\sqrt{\lambda}}{1+\sqrt g}.
 \quad}                                                       \tag{23}
$$
This holds for every unit vector in the retained singular space. It tests the scalar left on $V$ and the contributions beyond the specified support together, with the actual metric. In particular no mode living entirely in the tested local spaces on the good branches can be a retained vector. For the alternative coefficient split of (16) use its low spectral space on all available good private centers, with the exceptional coefficient space charged to the remainder. The lower bound of (23) tends to zero as a fraction of $\sqrt b$. It is not a lower bound of order one on a fraction of the current.

For the actual signed contraction put $Q_I=1-P_I$. In order from outside to inside replace each $T_I$ by $T_I(P_I+\zeta Q_I)$, starting at $E[F_0\mid Y_{b_0}]$ and finally pairing with $E[b_D\mid Y_{a_0}]$. Write the vector polynomial as $\sum_k d_{D,k}\zeta^k$. Its value at one is exactly (1). The images of the two spectral pieces are orthogonal in the true output norm. For $|\zeta|\le e^{\lambda/2}$ the operator norm is at most one since $e^\lambda(1-\lambda)\le1$. Thus for
$$
 k_0=\lceil 80(\log R)/\lambda\rceil,\qquad
 D_{\rm rem}=\sum_{k< k_0}d_{D,k},\qquad
 b_{\rm fast}=\frac{R^{-40}}{1-e^{-\lambda/2}},
$$
Cauchy's coefficient bound gives
$$
 |D-D_{\rm rem}|\le12\beta B_D b_{\rm fast}.                   \tag{24}
$$
Here $k_0/q\to0$. The estimate pays for the sum of all terms with at least $k_0$ visits to the other singular subspaces. No binomial factor is charged. Even the slower part is restricted by (23) in all but a vanishing fraction of its bands. The estimates (7), (9), (19) and (23) diagnose those subspaces and are **not** additional errors booked against (24). The telescope for a unit mode in (23) is solely a property of that mode, with its own normalized band endpoints.

For completeness the following bound includes every direction of the remaining sum without any assumption on its rank. Use (4)–(5) of A at the individual steps. The crossing kernel is between $e^{-2\beta M_\partial}$ and $e^{2\beta M_\partial}$, $M_\partial=6n[(2R+1)^4-(2R-3)^4]$. Its normalization gives a common output law of mass at least $\alpha=e^{-4\beta M_\partial}$. Subtract that product component from the joint pairing with a centered input. Cauchy gives norm at most $\sqrt{1-\alpha}$ per step, also for the adjoint. Consequently
$$
       |D_{\rm rem}|\le12\beta B_D
           \left[(1-\alpha)^{(b_0-a_0)/2}+b_{\rm fast}\right]. \tag{25}
$$
This includes the scalar in (12) and every exceptional covariance direction from (6), (15) and (17). Its exponent is insufficient. The one-face bound (8) applies to individual omitted coordinates, not to the transfer of an entire wall with $M_\partial$ crossing factors.


## 8. A direct test of the scalar against the Haar correction

The scalar that depends only on retained tangents is outside the mean-zero subspace of (19). Here is a check under the actual child marginal, including arbitrary square-integrable linear combinations. Use the designated $\lceil\log R\rceil$ disjoint four-square stars and the full selected set $\Lambda$ of their $13\lceil\log R\rceil$ links in A (13)–(14), without selecting on the values. In this check $V$ is the complement of that whole set in the tangents. A conclusion about this $V$ does not require it to coincide with a successful-branch $V$ in §5.

Write $B$ for the product of the normalized star polynomials of A, to avoid confusing it with either current. Its selected-link Haar integral is one. Each star uses the product of the four powers of $(1-\operatorname{Re}\operatorname{tr}(U_p)/2)/2$ with exponent $\lceil8\beta\rceil$. Conditional on the other raw links, all four half traces at most $-3/4$ force the central-link six-face sum of full traces to be at most $-2$. Its normalized conditional probability is at most $e^{-2\beta}$ since the six-face Haar denominator is at least one. Else the squared product is at most $(7/8)^{2\lceil8\beta\rceil}$. The star Haar normalization costs at most $[(\pi^3/2)(1+\lceil8\beta\rceil)^{3/2}]^4$ before squaring, by the four private-link caps in A. Successive conditioning gives
$$
 E[B^2\mid V]\le e^{-\beta\lceil\log R\rceil}=\varepsilon_B^2 .
$$
For **any** centered scalar $u(V)$ define $\mathcal J u=\mathsf{cen}_\mu[(1-B)u]$. The selected Haar average is constant, and
$$
       \|(\mathcal J-1)u\|_2\le\varepsilon_B\|u\|_2,\qquad
       (1-\varepsilon_B)\|u\|\le\|\mathcal J u\|\le(1+\varepsilon_B)\|u\| .
                                                               \tag{26}
$$
Use the conditional bound before multiplying by $|u|^2$, then contract centering. This is an operator estimate on the entire retained-data subspace, uniform over its unit sphere. The degree cost on the selected set is at most $16\lceil8\beta\rceil\lceil\log R\rceil$. For invariant $u$ the projection in A (16) approximates $u$ at least as well. It follows in particular that $\|\Pi_s u\|\ge\sqrt{1-\varepsilon_B^2}\|u\|$. Thus this correction can preserve an arbitrarily distributed scalar on the wall. No estimate that it must be small is obtained by enforcing the average condition.

For the scalar pairing $D_V=E[g\,a_D]$, take $g=E[F_0\mid V]$, $a_D=E[b_D\mid V]$ in (12). Put $\Delta=\mathcal J-1$. Changing both sides adds exactly
$$
 E[(\Delta g)a_D]+E[g(\Delta a_D)]+E[(\Delta g)(\Delta a_D)] .
$$
The vector length of this change is at most $12\beta B_D(2\varepsilon_B+\varepsilon_B^2)$. The same argument works for applying the true orthogonal projection to both instead. For $a_C$ both terms of its signed difference are changed by the same linear operator. The estimate compares the original retained scalar pairing to the corrected retained scalar pairing. It does not identify either of them with $D$. Their difference from the full current also contains the conditional covariance in the omitted coordinates. For a single flat link this distinction is exactly the decomposition in (11).

## 9. Localized square and residual list

Restore the subscripts of the record, placement, sign and trial. Within each pivot use the polynomial features of CG418 (12)–(14), with the original trial degree $l$, cavity tolerance $R^{-16}/[10^6(1+\beta)(1+A_X)]$ and cutoff $\lceil48e\beta+\log_2(4/\varepsilon)+2\rceil$ with $\varepsilon$ that tolerance. The common held factor is in the predictive normalizers of §1. It cancels consistently from the exact current ratios. For each square put
$$
 Z_{i,\phi}=\int\phi(z)^2\widetilde H_i(z)^2\,dz,\qquad
 \rho_{i,\phi}(dz)=\phi(z)^2\widetilde H_i(z)^2\,dz/Z_{i,\phi},
 \qquad \widetilde H_i=\tilde a_i^2\tilde b_i .
$$
Here the tildes are the original cavity polynomials. The reference is probability Haar. A null square is automatic. This is exactly where the test weight enters. Equivalently a calculation for a single square has joint probability $\rho_{i,\phi}(dz)\mu_{h,z}(dU)$, with $\mu_{h,z}$ unchanged after fixing $z$. In particular (4)–(8), (14), (19) and (21) apply at every trial. Their normalizers are not extra multipliers of $\rho_{i,\phi}$. One can integrate (9) in this joint probability at the same pivot. There is **no** telescope in (9) over pivots.

Use $G=\mathrm{Cov}_p(F,X)$ and denote the retained vectors of (24) by $D'=D_{\rm rem}$. They are linear in the source at this fixed law, so $C'=G'-L'$. Let $u_D=\widetilde J_D/\widetilde H-D'$. The input from CG418 (13) and the complete coefficient estimate (24) give
$$
  \|u_D\|_{\rho_{i,\phi}}\le E_D=12\beta B_D b_{\rm fast}+R^{-16}.
$$
At this same argument $u_C=u_G-u_L$. For the signed numerator divided by $Z_{i,\phi}$ the exact expression is
$$
 \begin{aligned}
 &\|G'\|^2+\|L'\|^2-2\langle G',L'\rangle\\
 &\quad+2\langle G',u_G\rangle+2\langle L',u_L\rangle
    -2\langle G',u_L\rangle-2\langle L',u_G\rangle\\
 &\quad+\|u_G\|^2+\|u_L\|^2-2\langle u_G,u_L\rangle
 \ \le\ (\|C'\|+E_C)^2 .                                      \tag{27}
 \end{aligned}
$$
All norms and inner products in (27) are in this one $\rho_{i,\phi}$ with all three Pauli components. This retains the mixed term of CG418 (11) also for $r_i\ge6R/5$. The same expansion applies to the check in §8 with $D_V$ and its correction, and error $12\beta B_D(2\varepsilon_B+\varepsilon_B^2)$. The check in §8 is not used as an additional step in (24). For the likelihood use $\|L'\|^2+2\langle L',u_L\rangle+\|u_L\|^2$.

Define $p_{D,i}=\sup_\phi\|D'_i\|_{\rho_{i,\phi}}$ in its own pivot fiber. Prices $p_{L,i}+E_L,p_{C,i}+E_C$ prove the two matrix inequalities with those prices at the given history. Write $\mathcal T$ for the optimal weighted Gram norm, and use the actual residual list with
$$
 \omega_i=(r_i-R)/R=(R+1-j(i))/R,\qquad
 \mathcal R^2=\sum_i[\omega_i p_{L,i}^2+\omega_i^2 p_{C,i}^2],
 \qquad B_*=\sqrt{4+(2+A_X/\sqrt2)^2}.
$$
The triangle inequality in both directions in each square and then the supremum in that fiber bound the absolute price difference by $E_D$. Only then apply the weights and the deterministic list length $N_p\le2304nR^4$. This proves
$$
 \begin{aligned}
 |\mathcal T-\mathcal R|&\le
  E_*:=576\sqrt n\,\beta R^2 B_* b_{\rm fast}
                 +48\sqrt{2n}\,R^{-14},\\
 \mathcal R&\le576\sqrt n\,\beta R^2 B_*
                  \left[(1-\alpha)^{(b_0-a_0)/2}+b_{\rm fast}\right],\\
 |\mathcal T^2-\mathcal R^2|&\le2\mathcal R E_*+E_*^2 .         \tag{28}
 \end{aligned}
$$
The histories, stopping times, covariance matrices, trial measures and maximizing polynomials can all differ between the summands. The bound uses no mutual orthogonality between them. The separate Haar correction check at one retained wall per pivot costs at most $576\sqrt n\,\beta R^2 B_*(2\varepsilon_B+\varepsilon_B^2)$ at the square-root level, with the same two-term quadratic error rule. An average of such checks with nonnegative weights summing to one obeys the same price.

Fix the head constants, separation range, desired leading price $C$ and exponential rate $\gamma$ before taking $n$, the ordered repeated head tuple and $\delta$. All estimates are uniform over placements, signs and actual prefixes. Since $B_*=O_{n,h}(R^5)$, $b_{\rm fast}\le4R^{-40+63/64}$ and $\beta=O_\delta(\log R)$ eventually, the first error in (28) is at most $(48\sqrt2+1)\sqrt n\,R^{-14}$ and the last line at most $nR^{-6}$ eventually. These constants are numerical with tuple-dependent onset. Neither error, nor (21), costs any ordinary exceptional probability.

**Open point.** The second line of (28) still allows a factor of order $\beta R^2 B_*$. Indeed $(b_0-a_0)\alpha\to0$. To infer the requested budget it would suffice that $\mathcal R/\sqrt n\le\sqrt C-(48\sqrt2+1)R^{-14}$ outside one ordinary event per placement for the entire sign family, of mass at most $C_{n,h,\delta}e^{-\gamma R}$. A union of separate sign estimates would multiply their prefactor by $2^n$. The physical bound on the nearly transmitted scalars in (23) and their pairing with the force remains missing. In particular the rank estimate for linear combinations has not supplied that bound.

Use the upper cut only at the endpoints, as in S §9. The likelihood changes by $\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$. The ordinary child and incoming site means become $(x-d_x)/(aR_0(h,z))$ and $(X_0-d_{X_0})/(A_0R_0(h))$. Retain their signed difference and the fixed periodic centers. With $k_c=\lfloor R/8\rfloor$, $v_c=6k_c^4$, $M_c\le n(4R+1)^4$, use the source retention and band bounds of CG418 (43)–(45). Add $M_c e^{-4v_c}$ once for the lower event and $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48) M_c e^{-3v_c}$ at the square-root compensator level. Inserting a moving-cut indicator in (3) or (13) instead could change their conditional normalizers.

This is a paper calculation. No new Lean root, uniform physical rate, persistence obstruction, continuum limit or mass gap follows.
