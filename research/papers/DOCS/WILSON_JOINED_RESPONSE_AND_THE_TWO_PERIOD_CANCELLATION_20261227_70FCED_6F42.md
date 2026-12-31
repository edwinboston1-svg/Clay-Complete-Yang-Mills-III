# The joined Wilson response and a cancellation between two time periods

**27 December 2026 · 6F42 · finite-volume proof and audit**

This continues [(22) of the spherical derivative paper](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md#L369), denoted by S. I use [the signed rank paper](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md) (K) and [the vacuum paper](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md) (V).

**The requested two upper bounds remain open.** The results here are a same-normalizer spacetime cancellation, an absolute estimate on the common bad event for the **joined** formula, and a quantitative obstruction involving only finite Wilson averages. No clustering or physical gap enters.

For time size $n$, $h=n/2$, let $C_H(j),C_F(j)$ be the connected correlations of the spatially summed central action in §3 at separation $j$, in the short and full laws at the same coupling. One measured quantity is
$$
 \boxed{Q_n=n^2\left[C_H(h)-2\,\frac{\sqrt F}{H}
            \big(C_F(h)-C_F(n)\big)\right]\ \ge0.}             \tag{1}
$$
The subtracted term is nonnegative. It vanishes on every scalar spectral diagonal and subtracts a definite part of the other matrix elements. This is an identity of the actual three spacetime correlations, including their means and the factor $\sqrt F/H$.

An iterated version in §4 gives a nonnegative number $W_n$ with $W_n^2\le Q_n$. It is computable from the same two periodic laws and normalized conditional bridges. At $k=\lceil12\log n\rceil$ it reduces all pairs separated by at least $1/4$ in the specified transfer coordinate to less than $5\cdot10^{-11}$ in norm, including every vacuum-to-excited pair when $A(t,n)\le.28$. All signed diagonal responses are unchanged. It leaves the other pairs as a measurable obstruction.

For $s=N/2$, a path starting at $A(t_{i-1},s)<.10$ and reaching $.28$ requires $\int W_s\,dt>.29427$ up to first arrival. On a large strip where the smaller bound holds throughout, a rank mean above $.4$ requires a mean $W_N>.671$. A complete large crossing requires $\int W_N\,dt>.18116$ even without the smaller hypothesis. There is a sharper **signed** estimate in §5 which integrates the part of the rank charge parallel to a calibrated physical defect, with residual coefficient $.236$. The factors of $n$ are included in $W_n$ and $Q_n$.

## 1. Schedule, laws, charge and independent sign check

Use probability Haar, $\chi=2\operatorname{Re}$, one Wilson weight $e^{t\chi}$ per unoriented face. Take every dyadic $M\ge2^{22}$, every $i\ge0$, $N=2^i M$, $s=N/2$, and
$$
 c=11/(6\pi^2),\quad p=51/121,\quad
 t_{-1}=.32957,\qquad t_i=c(2+i\log2+p\log(2+i\log2)).
$$
This is [#492:604–620](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604) for the defining carrier with intercept $2c$ and correction zero. Take $I=[l,u]\subseteq[t_{i-1},t_i]$ of positive width $w<.153$. Use $n=N$ or $s$, $v=(2n)^3$, $m=3v$, spatial side $2n$. All formulas compare the same $t$ until integration.

Write $S_{\rm sp}$ for the spatial action sum, $W=e^{tS_{\rm sp}/2}$, $K=Wk_tW$ with the intervening time links integrated, $T=K/\lambda_0$ and $\pi=\Omega^2 dx$ for its simple positive top and Haar-unit vacuum. Use
$$
 L=K^h,\quad H=\operatorname{Tr}K^n,\quad F=\operatorname{Tr}K^{2n},
 \quad A=\log(H^2/F),\quad \sigma=\sqrt{e^{A/2}-1}.
$$
The common slab has conditional density divided by $L(x,y)$ on the cuts. Its two endpoint laws, their starts and redraws are
$$
 \begin{array}{lll}
 p_H=L(x,y)^2/H,& \mu=K^n(x,x)/H,& P=L(x,y)^2/K^n(x,x),\\
 p_F=L(x,y)K^{3h}(x,y)/F,& \nu=K^{2n}(x,x)/F,&
 Q=L(x,y)K^{3h}(x,y)/K^{2n}(x,x).
 \end{array}                                                 \tag{2}
$$
The products in the densities are pointwise. The likelihood $D=p_F/p_H$ applies on the common record. For a smaller record one must average it conditionally. The raw signed balance at [#1501:44–68](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44) is $e^{-bt}(46F-45H^2)$ with a real tilt $b$. There is no such tilt in $A'$.

Write $\psi_j=\Omega\varphi_j$, $\rho_j=\lambda_j/\lambda_0$, $z_j=\rho_j^n$, with $j=0$ the vacuum and $j\ge1$ the ordered positive excited eigenvalues, repeated with multiplicity. Put
$$
 r=16384,\quad R=\sum_{1\le j\le r}z_j,\quad
 X=\sum_{j\ge1}z_j,\quad U=X-R,\quad Y_2=\sum_{j\ge1}z_j^2,\quad
 \alpha_r=(r/R)^{1/n},\quad \Delta_r=R(\alpha_r-1).
$$
The strip premise is $.035\le A(t,N)\le .10$ throughout $I$. No smaller-box premise is imposed until explicitly used.

### 1.1 Recomputing the centered-current identity

On the open vacuum segment integrate in a common temporal frame with
$k^\circ(x,y)=\prod_e e^{2t x_e\cdot y_e}$,
$g=W\Omega$, $h_0=\Omega/W$. The open transition is $k^\circ(x,y)g(y)\,dy/(\lambda_0 h_0(x))$. The change of gauge at the far slice agrees with the time-link average on invariant functions, which include the positive modes. Keep the projected $K$ on periodic traces. Given the middle $x\sim\pi$, the two neighbors $z,y$ are independent draws of this open transition. This is the precise law used for the audit of S (22).

On a link sphere let $\mathscr D=t^{-1}\partial_{\rm out}\mathcal U-\mu_1(t)I$, where $\mathcal U$ extends Dirichlet data by $(\Delta_{\mathbb R^4}-4t^2)\mathcal U=0$ in the ball and $\mu_1=\partial_t\log\int e^{t\chi}$. The normal is outward. The exponential kernel itself solves the equation, so
$\mathscr D_e k^\circ=(2x_e\cdot y_e-\mu_1)k^\circ$. Green's identity gives symmetry, and at a boundary zero of nonnegative data its value is nonpositive by the maximum principle. Denote the sum of link operators by $\mathscr D_\Sigma$ and set
$$
 A_g=\mathscr D_\Sigma g/g,\quad A_h=\mathscr D_\Sigma h_0/h_0,\quad
 V=S_{\rm sp}+(A_g+A_h)/2,\quad
 B=\sum_e\left[\frac{\mathscr D_e g_z}{g_z}-
                  (2x_e\cdot y_e-\mu_1)\right],
 \qquad g_z(x)=e^{tS_{\rm sp}(x)}k^\circ(x,z).
$$
Each summand of $B$ is centered over its own middle link given $z,y$ and all the other middle links, since that density is proportional to $g_z k^\circ(\cdot,y)$. Let $T_y=\sum_e(2x_e\cdot y_e-\mu_1)$. Given $x,y$ the conditional mean of $B$ is $A_g-T_y$, and given $x$ it is $A_g-A_h$. These facts keep the one-link normalizer and the change of the one-slice law.

Here is a check by cancellation before using positivity. For $\varphi=\varphi_j,\rho=\rho_j$, write $\delta_j=\varphi(y)-\rho\varphi(x)$. Conditional centering kills $B\varphi(y)^2$. Expand the remaining two terms. The sum of the two contributions in S (22) for this mode, before thermal weighting, is
$$
 \begin{aligned}
 &\mathbb E[(\varphi(x)^2-1)(V(x)-\pi V)]
       +\frac1{2\rho^2}\mathbb E[B\delta_j^2]\\
 &=\mathbb E[(\varphi(x)^2-1)(S_{\rm sp}(x)+T_y)]
      -\rho^{-1}\mathbb E[B\varphi(x)\delta_j]\\
 &=\mathbb E[(\varphi(x)^2-1)S_{\rm sp}(x)]
      +\mathbb E[(\rho^{-1}\varphi(x)\varphi(y)-1)T_y]
 =\partial_t\log\rho_j=:D_j .                               \tag{3}
 \end{aligned}
$$
Indeed $\mathbb E[B\mid x]=A_g-A_h$ accounts for the half difference between $V$ and $S_{\rm sp}+A_h$. The part $A_g$ in the mixed term drops since $\mathbb E[\delta_j\mid x]=0$. The last equality follows by differentiating both half actions and the time faces in the eigenvalue equation, subtracting the vacuum derivative. No derivative of a chosen eigenvector enters. At a tie the ordered right and left slopes are those of the compression in opposite orders, so the compression is scalar at simultaneous differentiability points. Use one common full-measure set over the countably many modes and sizes.

Independently, $-\tfrac12\int g\sum_e\mathscr D_{e,x'}[h_0(x')(\varphi(x')-\varphi(x))^2]_{x'=x}\,dx$ is nonnegative by the boundary sign. Expanding the square and moving $\mathscr D$ on its first term gives $\int g\varphi\mathscr D_\Sigma(h_0\varphi)-\tfrac12\pi[\varphi^2(A_g+A_h)]$, which equals $\mathbb E[B\delta_j^2]/(2\rho^2)$ by (3) and the link derivative identity. The sign and factor two in S (11) are correct **on the full law**. They are not asserted separately after imposing an event.

Thus the joined response is
$$
 \mathcal C_r
 =\frac{\pi_r V-\pi V}{\alpha_r-1}
    +\frac{\sum_{1\le j\le r}\rho_j^{n-2}\mathbb E[B\delta_j^2]}{2\Delta_r}
 =\frac{\sum_{1\le j\le r}z_jD_j}{\Delta_r},
 \qquad d\pi_r=\sum_{1\le j\le r}\frac{z_j}{R}\varphi_j^2\,d\pi . \tag{4}
$$
Its signed integral equals $[-\log(1-(R/r)^{1/n})]_l^u$ since $R'=n\Delta_r\mathcal C_r$.

## 2. Paying the whole common bad event

Use precisely the event from [S §3.3](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md#L188). Denote
$$
 R_t=84 e^{16t},\quad L_*=44\log n,\quad
 A_*=6(\sqrt{96n^3 R_t L_*}+2R_tL_*/3),\qquad
 \mathcal G=\{|B|\le3A_*\}.
$$
Define $\mathcal C_r^{\mathcal G}$ by inserting $1_{\mathcal G}$ on **both** terms of the first line of (3) and taking the weighted sum divided by $\Delta_r$. The centering, thermal weights and laws are unchanged. In particular there is no division by the mass of the event.

For $R\le1/4$ the following bound is uniform, including at the smaller size,
$$
 \boxed{|\mathcal C_r-\mathcal C_r^{\mathcal G}|<10^{-42}.}  \tag{5}
$$
Here is the estimate. In S (12) each link current belongs to $[-R_t,12]$. The four spatial staples have sum of length at most four. Dividing out the unit past exponential in the ball leaves drift $4tz_e\cdot\nabla$ and boundary factor of oscillation ratio at most $e^{16t}$. The cap barrier in S §3.2 uses $288/e>96$, giving the stated lower side, while comparison with the unit exponential in the outward normal direction gives the upper side. Hence $|B|\le mR_t$, $|A_h|\le4m$ and $|A_g|\le m(R_t+4)$. Since $|S_{\rm sp}|\le2m$, $|V|\le mR_t$.

Each of six classes of spatial links by direction and base parity has $4n^3$ conditionally independent entries given the other classes and $z,y$. The conditional variance of a centered entry is at most $12R_t$. Bernstein's inequality with $L_*$ and the union bound cost at most $12n^{-44}\le n^{-40}$ for $|B|>A_*$ given $z,y$. For the larger threshold $3A_*$, the same bad event $\mathcal E=\mathcal G^c$ gives
$$
 \mathbb E[1_\mathcal E\varphi(y)^2]\le n^{-40},\quad
 \rho^2\mathbb E[1_\mathcal E\varphi(x)^2]\le3n^{-20},\quad
 \mathbb E[1_\mathcal E\delta_j^2]\le8n^{-20}.
$$
For the middle inequality draw two fresh neighbors $z',y'$ independently given the same $x$ and use
$B(z,x,y)=B(z,x,y')+B(z',x,y)-B(z',x,y')$.
Replace $\rho^2\varphi(x)^2$ inside the expectation by $\varphi(z')\varphi(y')$ before taking absolute values. On each of the three resulting bad events use Cauchy–Schwarz with the fresh neighbor belonging to that event. This is a uniform conditional bound with no sum of modewise exceptional probabilities.

The discarded first line of (3) costs at most $12mR_t n^{-20}/\rho^2$ for this mode. Thus after summing the loss is bounded by
$$
 12mR_t n^{-20}\frac{\sum_{j=1}^r \rho_j^{n-2}}{\Delta_r}
 \le12mR_t n^{-20}
 \left(\alpha_r+1+\frac1{\alpha_r-1}\right).
$$
This uses concavity. On the real schedule $t\le .2\log n$, by $n\ge2^{21+i}$ and $\log y\le .1y+1.31$ for $y=2+i\log2$. Therefore $R_t\le84n^4$ and $1+t\le n^{1/6}$. Also $\log(r/R)\ge\log65536>11$. The independent local plaquette activation estimate in [K (16)](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L369) gives $\rho_1\ge10^{-22}(1+t)^{-12}$, so $\alpha_r\le 2\cdot10^{22}n^2$. For this use of K, its lower constant is valid since $20\cdot288^4\cdot180000^2<10^{22}$. Finally $24192\cdot3\cdot10^{22} n^{-11}<10^{-42}$ at $n\ge2^{21}$. This proves (5). The same error applies to the mean even on arbitrarily short intervals contained in $R\le1/4$.

## 3. A same-normalizer spacetime cancellation

### 3.1 Marked slabs

Use the time-symmetric one-step action $a_j$ consisting of the temporal faces from $j$ to $j+1$ and half the spatial faces at either end. Put
$$
 O_j=(a_{j-1}+a_j)/2,\qquad
 C_H(d)=\operatorname{Cov}_H(O_0,O_d),\quad
 C_F(d)=\operatorname{Cov}_F(O_0,O_d).
$$
All spatial sums are complete. These marks are invariant under time reflection about their centers. Let $b(x,y)$ now denote the common length-$h$ bridge mean of the central $O$ and take $f=n(b-\mathbb E_H O)$. Endpoints are spatial link slices at distance $h/2$ on either side. The conditional measure includes both half actions. On the short circle two interiors are independent given the cuts. Thus $\|f\|_{L^2(p_H)}^2=n^2 C_H(h)$. Also $\|f\|\le96n^4$ since $|O|\le12v$.

Use the isometry
$$
 \mathcal I f=\widehat L(x,y)f(x,y),\qquad
 \widehat L=L/\sqrt H,\qquad \kappa=F/H^2=e^{-A}.
$$
This maps endpoint $L^2(p_H)$ onto Hilbert–Schmidt kernels. The square in the norm is pointwise. With $p_j=z_j/(1+X)$ including $j=0$, $\widehat L$ has eigenvalues $\sqrt{p_j}$ and $\operatorname{Tr}\widehat L^4=\kappa$. Use $\mathsf A=\mathcal I f$.

The operator insertion for $O$ is $(K'K+KK')/2$ on the two central steps. Complete the length-$h$ kernel by $K^{h/2-1}$ on both sides. Within a positive eigenspace this has diagonal $\lambda_j^{h-1}\lambda_j'$. It follows that
$$
 \mathsf A_{jj}=n\sqrt{p_j}\,(D_j-\bar D_p),
 \qquad \bar D_p=\sum_j p_jD_j,\quad D_0=0 .                 \tag{6}
$$
The spatial and temporal action terms are signed exactly as in (3). For the original central angular mark, take the time reflection average of the four positive star deficits and multiply by $-v$. Each spatial face has four incidences, the temporal faces on the two steps have one and three before reflection. The conditional density of the marked link divides by $\int e^{tr_e\chi}$ in its endpoint frame. Integrating each separately gives the central spatial sum and half the two temporal sums, up to a common scalar. On a positive diagonal this gives the same (6), since a spatial multiplication insertion can be placed at any of the interior time positions there. The off-diagonal entries can differ. We use the specific $O$ above for (1). No identification of the full angular kernel with the full action kernel is required.

There is also a size control for this choice. In each $(i,j)$ entry the two middle placements of $K'$ average the central two of the $h$ quantities $\lambda_i^a\lambda_j^{h-1-a}$, $0\le a<h$. That average is bounded by the full average by pairing reflected positions and using the monotonicity of $\cosh$ on nonnegative arguments. Zero eigenvalues follow by continuity. Centering changes only diagonal entries, where the averages coincide. Thus
$$
 n^2 C_H(h)\le 4\|\partial_t\widehat L\|_{\rm HS}^2
 \le (\log H)''=:I_n,\qquad \int_I I_n(t)\,dt\le96 n^4 .    \tag{7}
$$
The second inequality uses the conditional mean of the total action given the two cuts, $2L'/L$. The last uses the monotonicity of the mean action from zero and its upper bound $12nv$. This requires no uniform correlation decay.

### 3.2 Two steps of a common conditional experiment

In the full law retain four successive cuts $x_0,x_1,x_2,x_3$ separated by $h$. Their density is $\prod_{j\bmod4}L(x_j,x_{j+1})/F$. The adjacent pair has density $p_F$ of (2). The opposite pair has density $p_{\rm opp}(x,z)=K^n(x,z)^2/F$. Define on endpoint functions
$$
 (\mathscr R f)(x,z)=
 \int\frac{L(x,y)L(y,z)}{K^n(x,z)}
        [f(x,y)-f(y,z)]\,dy .                               \tag{8}
$$
This is a normalized bridge difference. The adjoint is taken from $L^2(p_{\rm opp})$ back to $L^2(p_H)$. In particular, writing $d=p_F/p_H$,
$$
 \mathscr R^*u(x,y)=d(x,y)\left[
 \int\frac{L(y,z)K^n(z,x)}{K^{3h}(y,x)}u(x,z)\,dz
 -
 \int\frac{K^n(y,z)L(z,x)}{K^{3h}(y,x)}u(z,y)\,dz\right].
$$
Both densities integrate to one. This follows by disintegrating the two adjacent pairs in the full four-cut law. There is one $d$ in this adjoint, with no squaring and no substitution of the starting law $\mu$ for $\nu$.

Under the opposite-pair isometry of multiplication by $K^n(x,z)/\sqrt F$, (8) corresponds to
$$
 \kappa^{-1/2}\big[(\mathcal I f)\widehat L-\widehat L(\mathcal I f)\big].
$$
Consequently the self-adjoint operator on short endpoints
$$
 \mathscr T=I-\sqrt\kappa\,\mathscr R^*\mathscr R
$$
has matrix multipliers
$$
 \tau_{ij}=1-\frac{(\sqrt{p_i}-\sqrt{p_j})^2}{\sqrt\kappa}
           =1-(\eta_i-\eta_j)^2,\qquad
 \eta_i=\frac{\rho_i^{n/2}}{(1+Y_2)^{1/4}} .                 \tag{9}
$$
Extend by zero for null eigenvalues in $\eta$. Since $0\le\eta_i\le1$, $0\le\mathscr T\le I$. All diagonal and equal-eigenvalue matrix elements are fixed. These are Hilbert space statements. No positivity-preserving Markov kernel is claimed for $\mathscr T$.

For our symmetric central mark the other length-$n$ path between the opposite cuts is independent given them and has the same conditional law in reverse. Hence
$$
 \|\mathscr R f\|^2_{p_{\rm opp}}
 =\mathbb E_F[(f_{01}-f_{12})(f_{30}-f_{23})]
 =2n^2(C_F(h)-C_F(n)).
$$
For the last identity expand the four terms. On different slabs each conditional mean can be replaced by its local mark by conditional independence. Adjacent terms give separation $h$, opposite terms $n$, and constants drop even though $\mathbb E_F O$ differs from $\mathbb E_H O$. This proves (1) with $Q_n=\langle f,\mathscr T f\rangle_{p_H}$. In particular
$$
 \boxed{n^2\operatorname{Var}_p D_j
 \le Q_n\le n^2 C_H(h)\le I_n.}                              \tag{10}
$$
This cancellation is pointwise in $t$. Moreover the subtracted term is **strictly positive almost everywhere** on each positive step at fixed size. The normalized positive top vector is real analytic locally by the resolvent projection around its simple eigenvalue, with the positive sign agreeing on overlaps. At zero coupling $K$ projects onto constants, and $K'(0)$ has kernel $(S_{\rm sp}(x)+S_{\rm sp}(y))/2$ since the temporal characters have vanishing Haar means. Thus $\Omega'(0)=S_{\rm sp}/2\ne0$ by Haar centering and the value at the identity. The scalar analytic function $\langle S_{\rm sp},\Omega'(t)\rangle$ has only isolated zeros. At positive $t$ the transfer is injective on invariant slice functions, since the link convolution has strictly positive coefficients in every spin and the spatial multipliers are invertible on that sector. Hence if $\Omega'\ne0$ it has a component in some positive excited eigenspace. Differentiating the top equation gives $(K')_{j0}=(\lambda_0-\lambda_j)\langle\psi_j,\Omega'\rangle\ne0$ for some $j$. The central placement multiplies this off-diagonal by a strictly positive factor. Equation (9) then gives strict decrease. This proves a genuine subtraction on the actual law, without a uniform lower bound for its fraction of the initial variance.

## 4. Logarithmic removal of separated pairs

This construction uses the same $p_H,p_F,p_{\rm opp}$ every time. No new temporal period enters. With $k=\lceil12\log n\rceil$ define
$$
 P_k(x)=\frac{\operatorname{Cheb}_k(32x/15-1)}
                    {\operatorname{Cheb}_k(17/15)},\qquad
 f_k=P_k(\mathscr T)f.
$$
Here $\operatorname{Cheb}_k(\cos\theta)=\cos(k\theta)$. This choice uses the same numerical logarithmic horizon as the earlier continuation when $n=N$, but it is a different polynomial on a different operator. It involves at most $k$ applications of $\mathscr R^*\mathscr R$. For all $k\ge1$, $P_k(1)=1$ and $|P_k|\le1$ on $[0,1]$. Define
$$
 W_n:=\|\mathscr T^{1/2} f_k\|_{p_H}
      =\sqrt{\|f_k\|_{p_H}^2-\sqrt\kappa\,\|\mathscr R f_k\|_{p_{\rm opp}}^2}.
                                                               \tag{11}
$$
The last expression only requires one final quadratic measurement. In what follows $W_n$ always includes this last measurement. We have
$$
 n^2\operatorname{Var}_p D_j\le W_n^2\le Q_n
$$
because the diagonal entries are unchanged, and the multiplier in the squared norm is $\tau_{ij}P_k(\tau_{ij})^2\le\tau_{ij}$.

On $|\eta_i-\eta_j|\ge1/4$ one has $\tau_{ij}\le15/16$ and
$$
 |P_k(\tau_{ij})|\le 2e^{-k\log(5/3)}\le 2n^{-6}.
$$
Indeed $\cosh(\log(5/3))=17/15$ and $\log(5/3)>1/2$. All these pairs together cost at most $192/n^2<5\cdot10^{-11}$ in norm, by the bound in §3. If $A(t,n)\le .28$ then $X\le\chi_*(.28)<.167$, where
$$
 z(a)=e^{a/2}-1,\qquad
 z(A)\le X\le\chi_*(A)=\frac{e^A-1}{1+\sqrt{1-(e^A-1)^2}}
 \quad(0\le A<\log2).
$$
These estimates follow from $A=2\log(1+X)-\log(1+Y_2)$ and $Y_2\le X,X^2$. The vacuum separation is at least $(1-\sqrt{.167})/(1+.167^2)^{1/4}>1/4$. Thus all vacuum-to-excited matrix elements are paid at the stated precision. The vacuum **diagonal** is retained. This procedure makes no claim of suppressing within-block terms or arbitrarily near-degenerate pairs. For the exact signed diagonals it incurs zero error.

The construction has a useful check. On a fixed finite lattice $\mathscr T^j$ converges strongly to the equal-eigenvalue block projection by dominated convergence on Hilbert–Schmidt entries. On the central derivative each positive block is scalar almost everywhere, and the central powers of $K$ kill its zero block. The limiting squared norm is therefore exactly $n^2\operatorname{Var}_pD_j$. No rate for approaching this limit on all excited pairs has been assumed.

## 5. A signed calibration at the physical scale

### 5.1 Keeping the common normalizer

Use the probability $p_j=z_j/(1+X)$ and $q_j=z_j^2/(1+Y_2)$ of the two periods. Introduce the centered vectors in $\ell^2(p)$
$$
 \xi_j=1-q_j/p_j=1-d z_j,\quad d=(1+X)/(1+Y_2),\qquad
 e_{r,j}=\frac{1_{\{1\le j\le r\}}}{p_R}-\frac{1_{\{j=0\}}}{p_0},
 \quad p_R=\frac{R}{1+X},\qquad
 b_r=\frac{e_r}{n(\alpha_r-1)} .
$$
Let $Y_j^*=n(D_j-\bar D_p)$. These are thermal coordinates. The star variable is defined on configurations. One obtains
$$
 \boxed{
 \mathcal C_r=\langle b_r,Y^*\rangle_p,\qquad
 A'/2=\langle\xi,Y^*\rangle_p,\qquad
 \|Y^*\|_p\le W_n .
 }                                                            \tag{12}
$$
The entries in (12) can be paired with $f$, $f_k$ or $\mathscr T^{1/2}f_k$ under (2) by inserting the diagonal kernels with entries $\sqrt{p_j}\,b_{r,j}$ or $\sqrt{p_j}\,\xi_j$. In particular the second kernel pulls back to $1-D$ under $\mathcal I$. No separate norm of an excited bulk energy or a vacuum bulk energy appears.

For $G(a)=4\arctan\sqrt{z(a)}$ we have $G'=1/\sqrt{z(a)}$ as a function of $a$. Also
$$
 \|\xi\|_p^2=\frac{(1+X)(1+\sum_{j\ge1} z_j^3)}
                         {(1+Y_2)^2}-1\le \sigma^2.
$$
Thus
$$
 \frac12\left|\partial_t G(A)\right|\le W_n .               \tag{13}
$$
This estimate needs no strip. Strict positivity at finite positive coupling follows from the presence of at least one positive excited eigenvalue.

### 5.2 The residual after a signed comparison

Now $n=N$, $.035\le A(t,N)\le.10$ and $A(t,s)\le.28$ at the point being tested. By [K §3](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L153), the three spatial doublings at time $s$ give successive defect bounds $.61362,1.6717,4.965$. They use $A_{\rm next}=-\log\sum p_j^4-2B_{\rm transverse}$ with $B_{\rm transverse}\ge0$ on the old geometry. For $D_{1/2}=\sum_{j\ge1}\rho_j^{n/2}$ on spatial side $2n$ this gives $1+D_{1/2}\le e^{4.965/2}\sqrt{1+X}$. The decreasing-list estimate $U\le D_{1/2}^2/(4r)$ follows by taking $a=\rho_{r+1}^{n/2}$ and bounding $U$ by $a(D_{1/2}-ra)$. In particular
$$
 X<.052732,\quad z(A)>.01765,\quad U<.001943,\quad R>.015707 .
$$
As a first consequence,
$$
 \|b_r\|_p=\frac{\sqrt{(1+X)(1+1/R)}}{n(\alpha_r-1)}
 \le\frac{\sqrt{1.052732(1+1/R)}}{\log(r/R)}<.596.           \tag{14}
$$
The last function decreases here, since $\log(r/R)>2(1+R)$.

There is also substantial alignment of the **signed** vectors. Put $\bar z_R=\sum_{1\le j\le r}z_j^2/R$. Then $\langle \xi,e_r\rangle_p=d(1-\bar z_R)>0$. The squared projection of $z_j$ on the centered rank direction is
$R(1-\bar z_R)^2/((1+X)(1+R))$.
For the residual variance split into variation within the rank, within the tail and between the tail and the union of rank and vacuum. The first two together are at most $X(.052732)^2/(4(1+X))$ by the range variance bound. The last is at most $U/(1+X)$ by the range $[0,1]$. The same ratio applies to $\xi$. Hence
$$
 \frac{\|\xi-\operatorname{proj}_{e_r}\xi\|_p^2}
      {\|\operatorname{proj}_{e_r}\xi\|_p^2}
 \le \frac{(1+.052732)\,[u_*+(1+u_*)\,.052732^2/4]}
          {(1-.052732)^2}<.1461,\qquad
 u_*=\frac{.001943}{.015707}.                                \tag{15}
$$
The cosine is above $.934$. With the exact coefficient $c_r(t)=\langle b_r,\xi\rangle_p/\|\xi\|_p^2$ this gives
$$
 |\mathcal C_r-c_r A'/2|
 \le .213\sqrt{W_n^2-\frac{(A'/2)^2}{\|\xi\|_p^2}}.           \tag{16}
$$
The coefficient stays inside the integral, including on reversed portions of the step. It contains the required varying $1/(\alpha_r-1)$. This comparison keeps the measured direction and length in (13).

There is a second calibration with a primitive depending **only on the measured defect**. Write
$$
 x=z(A),\quad \alpha_x=(r/x)^{1/n},\quad
 B_n(x)=-\log(1-(x/r)^{1/n}),\quad
 \lambda_x=\frac{1+x}{nx(\alpha_x-1)} .
$$
Then $\partial_t B_n(x)=\lambda_x A'/2$. The projection of $\lambda_x\xi$ onto $b_r$ is $k_x b_r$ with
$$
 k_x=\frac{R(\alpha_r-1)}{x(\alpha_x-1)}
 \frac{1+x}{1+R}\frac{1-\bar z_R}{1+Y_2}.
$$
On the displayed range $.83<k_x<1.032$. Indeed $1-.001943/.01765\le R/x\le1.029$ by the increasing ratio $\chi_*(A)/z(A)$ at $.10$. The first fraction in $k_x$ lies between one and $R/x$ in either order because $u((r/u)^{1/n}-1)$ is increasing here and its ratio to $u$ decreases. For the second fraction use $x-R\le U$ and $R-x\le X-x=(1+X)(1-1/\sqrt{1+Y_2})\le(1+X)Y_2/2$. In particular $(1+x)/(1+R)\ge(1+x)/(1+X)=1/\sqrt{1+Y_2}$. The last factor lies between $(1-.052732)/(1+.052732^2)$ and one. These comparisons verify both endpoints of the claimed bracket.

By (14)–(15), the squared norm of $b_r-\lambda_x\xi$ is at most $.596^2[(1-k_x)^2+.1461k_x^2]<.236^2$, using convexity in $k_x$. For a path on which the stated bounds hold throughout, the exact signed part in (4) has therefore been integrated even if $A$ reverses direction, giving
$$
 \boxed{\left|\int_l^u\mathcal C_r^{\mathcal G}\,dt
             -[B_n(z(A))]_l^u\right|
       \le .236\int_l^u W_n\,dt+10^{-42}w .}                 \tag{17}
$$
The same bound for $\mathcal C_r$ omits the last term. No division by a frozen value of the rank weight was used. The difference of the two primitives can also be measured exactly from the rank endpoints if available. The gain here is a signed estimate in terms of a spacetime test requiring no rank data to evaluate.

## 6. Uniform alternatives on the actual step

Let $a=t_{i-1}$ and suppose $A(a,s)<.10$. Stop at the first hit of $.28$ by $A(t,s)$, if there is one before $t_i$. If either that smaller ceiling or the rank mean test fails, at least one of the following events must occur.

* At a smaller hit $b$,
$$
 \int_a^b W_s(t)\,dt\ \ge\
 \tfrac12[G(.28)-G(.10)]>.29427 .                            \tag{18}
$$
* If no earlier hit occurs on $[a,u]$ and the large strip interval $I=[l,u]$ has $\int_I\mathcal C_r>.4w$, then
$$
 \frac1w\int_I W_N>.671,\qquad
 \int_I W_N\ge
 \frac{.4w-[B_N(z(A))]_l^u}{.236} .                          \tag{19}
$$
The second threshold can be vacuous for large positive endpoint increments. If the defect finishes no higher than it started, it forces a mean above $1.6949$. For the good-event score alone subtract $10^{-42}$ from $.4$ in the comparison. If neither situation occurs, the smaller bound holds on that step and the tested rank means are at most $.4$. This is a sufficient test on stopped paths, with no need to assert smaller control at other scales in advance.

The proof is (13) at $s$, then (12), (14) and (17) at $N$. On **any** complete large crossing, without the rank or smaller assumption, (13) implies
$$
 \int_l^u W_N(t)\,dt\ge \tfrac12[G(.10)-G(.035)]>.18116 .   \tag{20}
$$
All lower bounds on $W_n$ integrals apply to $\sqrt{Q_n}$ as well. For instance a smaller hit requires an integrated nonnegative contrast $\int Q_s>.29427^2/.153$ by Cauchy–Schwarz. These statements use a common $t$ in all terms of (1).

A common exception in **coupling** is separate from $\mathcal G^c$ in configurations. For $|\mathcal T|\le10^{-8}/N^4$, removing $\mathcal T$ costs at most $\sqrt{96}\,n^2\sqrt{|\mathcal T|}$ in any $W_n$ integral by (7). Thus the bounds in (18) and (20) remain above $.294$ and $.1801$, respectively, off that same set. Subtract the same loss in (19) **before** dividing by $w$ for the mean. Each statement concerns its own integral. No lower bound on $w$ has been assumed.

These tests involve separated spacetime insertions on finite tori. For scale comparison the unconditional estimate from (7) alone is $\int_I W_n\le \sqrt{96w}\,n^2$. The missing estimate has to remove two powers of $n$ at fixed width on the remaining time-independent and nearby components. The projection in §4 explicitly pays for the separated components. It cannot change a large spectral diagonal.

## 7. Why extending the $.4$ test to whole steps would be hazardous

The following gives a different obstruction, on the actual transfer along increasing dyadic spatial sides. It clarifies the quantifier on the rank test. Denote the first excited lattice energy at spatial side $2n$ by $m(t,n)=-\log\rho_1(t,n)$. From this section onward $m(t,n)$ is an energy, distinct from the spatial link count in §§1–2.

### 7.1 A fixed-coupling thermodynamic spectral edge from one dyadic cold side

Suppose that at this $t>0$ some dyadic $n_0$ has $A(t,n_0)<.155$. Then
$$
 m_\infty(t)=\lim_{n\to\infty,\ n\ \mathrm{dyadic}} m(t,n)
 =\lim_{n\to\infty,\ n\ \mathrm{dyadic}}-\frac1n\log X(t,n)
 \quad\text{exists in }(0,\infty).                            \tag{21}
$$
No continuum convergence is used here.

To prove this put $d_0=32/5$. By [#2850:872–905](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L872) the sequence $-\log(d_0 A(t,n))/n$ is nondecreasing on successive doublings from $n_0$, and starts positive. It is bounded above since $A\ge\log(1+X)\ge\rho_1^n/2$ and K (16) gives a positive lower bound on $\rho_1$ independent of side at fixed $t$. Let the limit be $b$. We have $X\to0$ and $A/X\to2$, so $-\log X/n\to b$.

At the **same** spatial side $2n$ let $D_{1/2}=\sum_{j\ge1}\rho_j^{n/2}$. For the three transverse doublings from $A(t,n/2)$, each new defect is at most three times the old one by monotonicity of purity under doubling the time and nonnegativity of the transverse defect. In detail $\sum p_j^4\ge(\sum p_j^2)^3$ by Jensen in the probabilities $p_j$, giving this estimate from the fourth-moment formula. At the final geometry
$$
 1+D_{1/2}\le e^{27A(t,n/2)/2}\sqrt{1+X(t,n)}.
$$
Thus $D_{1/2}\le C(A(t,n/2)+X(t,n))$ eventually for an absolute constant, so $\liminf -\log D_{1/2}/n\ge b/2$. The inequalities
$$
 \rho_1^n\le X\le \rho_1^{n/2} D_{1/2}
$$
give $\liminf m(t,n)\ge b$ and $\limsup m(t,n)\le 2b-b=b$. This proves (21). In particular $(R/r)^{1/n}\to e^{-b}$ for every fixed rank since $\rho_1^n/r\le R/r\le\rho_1^n$. This argument compares the genuine spectra only through traces. There is no labeling of excitations across volumes.

### 7.2 A check from the actual local cube

There is a useful independent upper bound on (21) for large $t$ for which a dyadic cold side exists. This uses the scale choice in [the growing-seam paper §4](WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md#L254) with a direct two-distance comparison at fixed $t$.

The [24-face normalized cell](../LEAN/aperanton/Aperanton/ContinuumO4Restoration4D.lean#L641) has absolute value at most one. Use the [connected covariance](../LEAN/aperanton/Aperanton/ColdCubeAllAxisCellCovAndTail4D.lean#L84) in the full cube at time displacements $j=d,2d$. Let $L_*=1/(16\pi^4)$ here and choose an integer $D_0\ge34$ with $16^8|\mathrm{pairPrice}|/D_0^4\le L_*/4$. Put $b=\lfloor t^{1/40}/D_0\rfloor$ and $d=8b$. At sufficiently large $t$, followed by $n\to\infty$, the hypotheses of [all_pairs:291–296](../LEAN/aperanton/Aperanton/DisplacedWilsonPairAtThePriceOfTwoPowers4D.lean#L291) hold with inner $b$, outer $D_0b$, $4b+3\le j$, $2(j+1)\le D_0b$, $16(D_0b)^4\le 2n$ and $(D_0b)^{40}\le t$. By [tendsto_pairKernel:312–314](../LEAN/aperanton/Aperanton/LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D.lean#L312),
$$
 L_*/2\le j^8t^2 C(j)\le 3L_*/2,\qquad C(d)/C(2d)\le768 .
$$
Here $C(j)$ denotes this local cube covariance, not (1). The two limits are used only to choose a sufficiently large fixed $t$ and then sufficiently large dyadic sides. There is no numerical onset claimed.

For the centered cell insertion $J$ divided by the top transfer eigenvalue, time reflection gives self-adjointness by exchanging the two spatial ends of the cell. The absolute kernel is bounded by $2T$, so $\|J\|\le2$. The exact two-mark trace is
$$
 C(j)=\frac{\sum_{a,b'}\rho_a^{2n-j-1}\rho_{b'}^{j-1}|J_{ab'}|^2}
                {1+Y_2},\qquad 1<j<2n-1 .
$$
For either displacement the part with $a>0$ is at most $4X$ when $2n-j-1\ge n$, by summing the row squares. Centering gives $|J_{00}|\le2X$. In the remaining row with $b'>0$, changing displacement from $d$ to $2d$ multiplies each term by at most $\rho_1^d$. Therefore
$$
 C(2d)\le \rho_1^d C(d)+4X+4X^2 .
$$
Divide by the positive lower bound for $C(d)$ at **fixed** $t$ and take the dyadic limit using (21). This proves $m_\infty(t)\le(\log768)/d=O(t^{-1/40})$. This part requires no surviving continuum state. It would already force an unbounded cumulative whole-step rank integral if all the schedule endpoints had dyadic cold boxes.

### 7.3 Whole-step signed rank velocities and a surviving state

Suppose for each $t_i$ there is a dyadic cold side as in (21), as would follow from the sought ladder. Set $\gamma_i=1-e^{-m_\infty(t_i)}$. The initial coupling has such a side by §8. For every fixed rung, (4) gives
$$
 \lim_{M\to\infty,\ M\ \mathrm{dyadic}}
 \int_{t_{i-1}}^{t_i}\mathcal C_{16384}(t,2^i M)\,dt
 =\log(\gamma_{i-1}/\gamma_i).                               \tag{22}
$$
This is an endpoint limit at fixed $i$, with no interchange of derivative and thermodynamic limit. Both endpoints have vanishing rank mass, so the integral is unchanged for sufficiently large base if the integrand is replaced by $1_{\{R<1/4\}}\mathcal C_r$. Use the primitive in (4) clipped at $R=1/4$ and the absolutely continuous chain rule. Consequently (5) applies to this clipped version even with intermediate excursions. The sum of the limits through $i=J$ is $\log(\gamma_{-1}/\gamma_J)$. Section 7.2 implies a lower bound $(\log t_J)/40-O(1)$ under just these cold hypotheses.

For a stronger result assume the **one-base** ladder $A(t_i,2^i M_0)<.10$ for all $i$ at some fixed dyadic $M_0$. Use $N_i=2^i M_0$, $a_i=\ell/N_i$ with $\ell>0$. Assume also survival in the iterated order of just one centered positive-time datum. Concretely let $k_i=\lfloor\tau/a_i\rfloor$ for fixed $\tau>0$. At each $i$ take centered vectors in the top-normalized transfers at spatial sides $2n$ whose squared norms have thermodynamic limits bounded above by one fixed finite $B$ for all large $i$, and whose time-$k_i$ diagonal elements have thermodynamic limits bounded below by one fixed $b>0$. For this test it suffices to have these bounds along subsequences of the dyadic sides for each $i$. Convergence of a normalized nonzero centered state to a strongly continuous positive self-adjoint time semigroup at fixed physical time would supply this for some $\tau$.

The lattice norm bound at time $k_i$ and (21) give $b\le B e^{-k_i m_\infty(t_i)}$. Thus $m_\infty(t_i)\le C2^{-i}$. In the reverse direction, the one-base ladder gives $A(t_i,2N_i)\le.035$, hence (21) and its monotone sequence give $m_\infty(t_i)\ge \log(125/28)/(2N_i)$. It follows that $\gamma_i$ is between two fixed positive multiples of $2^{-i}$. Therefore
$$
 \boxed{\lim_{J\to\infty}\frac{\displaystyle
   \sum_{i=0}^J\ \lim_{M\to\infty,\ M\ \mathrm{dyadic}}
   \int_{t_{i-1}}^{t_i}\mathcal C_{16384}(t,2^iM)\,dt}
 {t_J-t_{-1}}=\frac1c=\frac{6\pi^2}{11}.}                    \tag{23}
$$
The numerator is $J\log2+O(1)$ and the denominator $cJ\log2+O(\log(2+J))$. This is a width-weighted statement. In particular there are arbitrarily late rungs whose limiting full-step mean exceeds $5$ and at each of them sufficiently large finite dyadic bases with the same strict inequality. The clipped good-event integrals satisfy the corresponding liminf bound with loss at most $10^{-42}$ in the weighted mean.

This **conditionally excludes a global $.4$ mean hypothesis** extending to every whole step at every large base. It is compatible with the original strip test. If, in addition, every coupling on a fixed step has some dyadic side with $A<.155$, continuity gives an open cover of that compact step. A finite subcover, followed by the fixed-coupling mirror inequality on the finitely many sides, makes $A$ uniformly below $.035$ for all sufficiently large dyadic bases on that step. The large full-step mean then occurs entirely below the strip. This extra condition follows, for example, if one has excluded complete crossings throughout every step at one common base by the first-hit argument. Without it (23) alone does not locate the response within a step.

## 8. Cold ladder, histories and scope of formal evidence

**Ladder.** At $t_{-1}$ keep the centered allowance $.0804$ in [#2882:1539–1546](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1539) and the side-two deduction inside [#2851:130–173](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L130). As detailed in [the signed windows paper §5.1](WILSON_SIGNED_WINDOWS_AND_TRANSFER_PURITY_20261227_615C4A_6F42.md#L271), this gives $A(t_{-1},2)\le.1549$. The existential conclusion alone would not choose a common side. At fixed coupling root 2850 gives $(32/5)A(t,2^jn)\le((32/5)A(t,n))^{2^j}$ under $.155$, and $A(t,n)<.10$ gives $A(t,2n)\le.035$. Use $(124/125)^{64}<.64$ to start at every indicated initial dyadic $s$.

For each subsequent rung take $s=2^{i-1}M$ at $t_{i-1}$, using the preceding success on the same base. Starting below $.10$ there gives $A(t_{i-1},N)\le.035$. Any first hit of $.10$ at size $N$ forces a complete crossing from the last visit to $.035$. By K §§3–4, a smaller defect at the upper endpoint at most $.28$ then forces the rank mean to exceed $.502$. Indeed the shorter-time tail is below $.001943$, $R(l)<.01782$, and at mean at most $.502$ the primitive gives $R(u)<.04923$, contradicting $X(u)>.05127$. This uses the smaller bound at the **upper** coupling. Thus the requested two estimates on the specified paths would exclude all such hits. Alternatively (20) alone would do so if its necessary large spacetime contrast were excluded. The one-sided angular ceiling $.019996$ on any strip interval follows already if $\int_I W_N\le.159968$, since the signed local angular integral in $N^4$ units is $[G(A)]_l^u/16$ by S (1). No such uniform integral upper bound has been proved here.

One fixed dyadic $M$ and every $i\ge0$ are needed for this induction. Success would give $A(t_i,4N_i)\le(32/5)(.035)^2=49/6250<1/80$, supplying [#1501:125–141,199–208](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125) with base $4M$, intercept $2c$ and errors zero. Use length $4\ell$ with that base to preserve $a_i=\ell/N_i$. No conclusion about all rungs follows by testing a finite list or by changing the base independently for each rung.

**Horizon and masks.** In (2) the earlier auxiliary transition is $R_0=T^{N/2}(x,y)\Omega(y)/\Omega(x)$, different from the pointwise conditional redraw $P$. For an endpoint function $b$, $r_b=R_0 b_x-\pi R_0 b_x$ and $u_k=\sum_{j<k}R_0^jr_b$, the signed identity at $k=\lceil12\log N\rceil$ is
$$
 \nu Qb-\mu Pb
 =\nu(Q-R_0)(b_x+u_k)-\mu(P-R_0)(b_x+u_k)
    +(\nu-\mu)R_0^k r_b.
$$
The exceptional slice set is $\{\mu>N^8\Omega^2\}$. Keep the terminal contribution on that set and its complement until stationary integration. Removing the vacuum column as in [V (4)–(7)](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L78) cancels the terminal term against its own correction in the signed sum on the same two sets. Explicitly let $M_b=T^{N/2}(x,y)b(x,y)$ pointwise and $q=(I-|\Omega\rangle\langle\Omega|)M_b\Omega$. The correction $q(x)\Omega(y)/T^{N/2}(x,y)$ has zero mean under both joints in (2) and the same $r_b$ as the original. On the scalar diagonal the correction vanishes. This does not set the two starting laws equal. The bridge difference in (8) instead conditions on opposite cuts of the full torus, with its own adjoint.

On positive link bases of the **short rectangular** law, retain the two parities of collars $(s_0+2j,s_0+2j+2]$, $j\ge0$, at fixed $1\le s_0\le N/16$. The mask is the refreshed complement. For their conditional projections let $C=P_{s_0}Q_{s_0}P_{s_0}$, $d_0'=\lfloor(N/4-s_0-2)/4\rfloor$, $k_0=\lfloor(d_0')^2/(8\log N)\rfloor$. The earlier vector is
$$
 -12\Pi\,1_{(0,8\log N/k_0)}(1-C)\ C^{k_0}S_{s_0}^{<}
$$
with cube predictor labels $1\le j<J_N=\lceil(8/5)\log N\rceil$ and scalar transfer diagonal $\Pi$ applied last. No mask moves in this argument. The prior [V (8)](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L145) bound before integration remains $12[4N^{-8}+N^{-8}+6\cdot10^{12}(1+t)^8 e^{19.34t-5J_N}/(J_N+1)^3]$, with integrated $N^4$ cost below $.00000278$. This leaves the earlier $.020000$ allowance for the projected response from a $.019996$ local estimate. Separately, retaining only the differentiated temporal labels $\ell\le\lceil6\log n\rceil$ in K (4b) costs $24n^{-5}<10^{-30}$ on $R\le1/4$ and leaves the eigenvectors and all other weights intact. The clipped probability-angle test S (20)–(21) uses $n^{-2}<p_{\mathcal A}<1-n^{-2}$ and costs less than $.0011$ in its own angle units. None of these cuts is used as a substitute for (5) or (11).

**New registered source.** [#1793:173–185](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L173) gives the cube masks. The new [#2918:762–785,794–885](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L762) uses the update order $PQP$ and proves signed history and charged-lag identities on its own Wilson cube. Its [opening discussion and hypotheses](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L15) concern the physical normalization of a separated cube pair. The rectangular extension remains a paper step. The identities for a charged autocorrelation do not identify $C$ with $\mathscr T$, with the vacuum transition, or with the spherical derivative in (3). For example (9) has eigenvalue one on every equal-transfer block, quite independently of the collar radius. The projection $\Pi$ is not commuted through a radial update here.

**Physical limit.** The one-base cold hypothesis gives, at fixed $i$ and $L_j=2^j(2N_i)$, $A(t_i,L_j)\le(5/32)(28/125)^{2^j}$. Since $\operatorname{Tr}T^{L_j}-1\le2A(t_i,L_j)$ in this range, each ratio to that power is at most $(28/125)^{2^j}$. On the gauge-invariant vacuum complement this yields for every integer $k\ge0$
$$
 \|T_{ij}^k Q_{ij}\|\le
 \exp[-a_i k\log(125/28)/(2\ell)]
$$
with each transfer normalized by its own top and $Q_{ij}$ removing its own normalized vacuum. To reconstruct, first take the temporal period to infinity at each fixed cutoff, spatial side and separation, using the simple top and trace tail. Next take compatible spatial volumes to infinity at fixed cutoff, then $i\to\infty$ with times $\lfloor\tau/a_i\rfloor$. Require Gram, normalized vacuum-overlap and matrix-element convergence on all finite sums of a dense gauge-invariant family, with vacuum identification and a strongly continuous positive self-adjoint reconstructed semigroup. The displayed norm bound passes by convergence and density. The spectral theorem then gives the gap and vacuum uniqueness for that system. Independent work is required for OS positivity, regularity, Euclidean symmetry, locality, continuation, covariance, normalization, field survival and the nontriviality requirements of the target theory. A simultaneous volume and cutoff path requires its own error control. Survival on just one simultaneous sequence does not automatically provide the iterated hypothesis of (23). See [#781:122–170](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean#L122) and [#2908:1326–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1326) for explicit input hypotheses. Neither the cold ladder nor this reconstruction has been discharged.

## 9. Verification and next test

I read S at `70fceda8413fee177605e918e044fd03e701b9bb` and the additional source at `47df20a4063be703f1cb134a1269e9912d891464`. [The stored #2918 report](../LEAN/aperanton/Probes/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D/Verification.txt) records a module build and a 69-declaration standard-axiom probe. That report concerns its module. This paper is a manual proof. I did not run a competing Lean build. The earlier 540-second wait in the transfer work expired before Lean began.

For the numerical comparisons I used integer intervals at 32 decimal places, with square roots by integer bisection. For the logarithm reduce by powers of two and sum the odd atanh series through degree 99 for arguments at most $1/3$. For exponentials divide by 128, use the degree-24 series and square seven times. For $G$ sum the alternating arctangent series through degree 79 and enclose the next term. The numerical checks do not evaluate the remaining Wilson covariances.

The concrete open calculation is to control (11) or its pairing with $b_r-\lambda_x\xi$ on the stated stopped intervals. The latter pairing has the exact defect primitive removed. The two-period subtraction removes a positive, explicitly measured part of the spacetime susceptibility. Controlling the near-equal excited pairs and the diagonal at physical scale remains essential. No upper estimate on the absolute size of the unsplit local action at a single time proves this cancellation.
