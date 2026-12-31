# The visible part of low predictable mass at a Wilson trial

27 December 2026. I split the low predictable-mass term under the original localized square. The error of replacing its exterior projection by a two-wall difference is polynomially small at the original threshold. I give an exact two-sided comparison with one-copy observation energy and a lower bound in terms of the actual ordinary site alone. The projection error and the part orthogonal to the force are paid. The resulting exterior pairing still lacks the required uniform bound.

## 1. Test, normalized probabilities and sigma fields

Use [Exterior coupling](AnExteriorCouplingForTheTwoNormalizedWilsonChildren4D.md) (E), [Predictable mass](PredictableMassAndSignedPairPathsAtTheWilsonTrial4D.md) (P), [Separate costs](SeparateOverlapCostsForTheTwoWilsonChildren4D.md) (S) and [Deleting observations](DeletingRotationalObservationsInTheWilsonAnnulus4D.md) (D). Take the full actual LF274 stopping prefix, including earlier paths, tethers, evidence, gauges and solves. Integrate undisclosed coordinates of incomplete records and use no later success condition. Fix this placement, sign vector and pivot. Write $z$ for its fresh link in the single prescribed invariant frame. Use the two ordinary-periodic-centered stencils $\psi$ with electric $01$ and transported magnetic $12,23$ differences respectively. With $d=(\lfloor R/2\rfloor+1)^4$, $u_j=32R\sigma_j/c_{h_j}$, take
$$
 X=d\sum_j u_j\psi_{h_j}(z_j),\quad
 T=\exp\left(\sum_j u_j\sum_{y\in z_j+[0,\lfloor R/2\rfloor]^4}
                         \psi_{h_j}(y)\right),\quad A_X=32d\sum_j|u_j|.
$$
For $(a,b,x)=\int w(1,T,X)dU$ and $(A_0,B_0,X_0)=\int(a,b,x)dz$ put
$$
 p=w/a,\qquad q=wT/b,\qquad N=b/a .
$$
The two incoming probabilities are $w/A_0,wT/B_0$ on $(z,U)$ and the two trial densities are $a/A_0,b/B_0$. The likelihood increment is $\log N-\log(B_0/A_0)$ and the ordinary site increment $x/a-X_0/A_0$ subtracts this likelihood. Thus with $F=\nabla_z\log w$, $|F|\le12\beta$,
$$
 G=\operatorname{Cov}_p(F,X),\quad L=E_q F-E_p F,\quad C=G-L .
$$

For a nonnull polynomial test at this pivot take the probability
$$
 d\rho_\phi(z)=\frac{\phi^2\widetilde H^2\,dz}{Z_\phi},\quad
 \widetilde H=\tilde a^2\tilde b,\quad Z_\phi=\int\phi^2\widetilde H^2\,dz.
$$
Keep the original CG418 degree and tolerance. All joint test laws in this note have this marginal in $z$. In each box use the **last even tangential wall** of P, with $2k$ transitions of spacing $16(\lceil\beta\rceil+4)$ from $\lfloor R/2\rfloor+3$ and ending by $R-2$. It lies outside D's bands eventually. Let $Y$ be their joint configuration,
$\mathcal Y=\sigma(z,Y)$ and $\mathcal O=\sigma(z,\text{all raw exterior variables including }Y)$, with the prefix fixed. For pairs include both copies' variables and the **one** $z$.

In general $F$ is $\mathcal O$-measurable. It need not be $\mathcal Y$-measurable. At each fixed trial and wall the density factors into an inner and an outer factor by radial span one. All evidence stays in the outer factor and $X,T$ are inner. Thus for $\rho_\phi p$ and $\rho_\phi q$ respectively the projections of an inner scalar $B$ on $\mathcal O$ agree with those on $\mathcal Y$ and equal
$$
 B_p=E_p[B\mid Y],\qquad B_q=\frac{E_p[TB\mid Y]}{t(Y)},\qquad
 t(Y)=E_p[T\mid Y].
$$
Each expectation uses this fixed trial. The conditional exterior distribution is the same given $Y$. Put $\pi=p_Y$, $r=t/N$, $m=E_p[X\mid Y]-x/a$, $s=1+r$. The tilted wall law is $r\pi$ with $\int r\,d\pi=1$. The full wall law can correlate all boxes. The conditional site prediction is a sum of single interior predictions and $t$ is a product given the walls. $N$ is the integral of that product against the joint law.

For clarity the incoming ordinary wall law $\pi^-$ and its conditional trial density $p_y(z)$ give
$$
 \pi(dy)=\frac{p_y(z)\pi^-(dy)}{a(z)/A_0},\qquad
 E_\pi v=E_{\pi^-}v+\frac{\operatorname{Cov}_{\pi^-}(v,p_y(z))}{a(z)/A_0}.
$$
Here $v$ can be the fixed inner prediction $t$ or the uncentered inner site prediction. Thus the tilted wall divisor changes from $B_0/A_0$ to $b/a$, not a product of single-box divisors. The test probability is used only after making this update.

## 2. Orthogonality including the weight

For $\kappa=p,q$ and a square-integrable $B$ use $\bar B_\kappa=E_\kappa[B\mid\mathcal O]$, with the trial coordinate kept, also when $B$ reads both sides. For any exterior test $H$,
$$
 \langle H,B-\bar B_\kappa\rangle_{\rho_\phi\kappa}
 =\int d\rho_\phi(z)\int d\kappa_{\mathrm{out},z}\,
             H(z,O)\,E_{\kappa,z}[B-\bar B_\kappa\mid O]=0 .       \tag{1}
$$
Use square-integrable products or bounded tests and closure. In particular take each coordinate of $F$ here. The Gram factor is measurable because $z$ is retained. In the tilted inner product the ordinary projection would leave the additional term
$$
 \frac{1}{N}E_p\big[H\operatorname{Cov}_p(T,B\mid\mathcal O)\big]
$$
at fixed $z$. For $B=X$ this term need not vanish. In (1) for $q$ the posterior includes the likelihood before projecting. More generally with an extra density $D_0\ge0$ the projection is $E_\kappa[D_0B\mid\mathcal O]/E_\kappa[D_0\mid\mathcal O]$ on positive mass. The same formula handles a path restriction. No such restriction is assumed exterior-measurable below.

At fixed $z$ take
$$
 \mathbb R=\tfrac12 p\otimes p+\tfrac14(q\otimes p+p\otimes q).
$$
Under each component the exterior conditional projection is obtained by integrating the two conditional interiors separately, with the indicated $t(Y^i)$ for each tilted interior. Denote those three projections by $\mathcal P_{pp},\mathcal P_{qp},\mathcal P_{pq}$. Equation (1) holds separately in each corresponding pair test law. The actual pair projection is
$$
 \mathcal P B=
 \frac{2\mathcal P_{pp}B+r_0\mathcal P_{qp}B+r_1\mathcal P_{pq}B}
      {s_0+s_1},\qquad r_i=r(Y^i),\quad s_i=1+r_i .              \tag{2}
$$
Indeed the posterior component weights are $2,r_0,r_1$ divided by their sum. The ordered pair exterior law has density $(s_0+s_1)/4$ relative to the ordinary exterior product. The left side of (1) for $\rho_\phi\mathbb R$ vanishes with projection (2) by conditional integration. For this last statement the residual $B-\mathcal PB$ need not be orthogonal in each separate component. Its conditional mean there is $\mathcal P_{\kappa\kappa'}B-\mathcal PB$, and the three posterior-weighted means sum to zero. This distinction is important on the low-mass event.

Consequently for any signed $B=B_G-B_L$ the identity of squared norms under $\rho_\phi\mathbb R$ is
$$
 \|B\|^2=\|\mathcal P B_G-\mathcal P B_L\|^2+
       \|(B_G-\mathcal P B_G)-(B_L-\mathcal P B_L)\|^2 .          \tag{3}
$$
Both differences keep their cross term. For a component-by-component audit the second term is the weighted sum of the component residual squares **plus** the weighted squares of the component posterior mean minus (2). This follows by (1) within each component. Only the first term of (3) can pair with $\Delta F=F^0-F^1$.

## 3. What part of low predictable mass reaches the exterior

Use E (2)–(6). Under $\mathbb R$ the variables $a_G=2S/(1+W)$, $a_L=2W\chi/(1+W)$, $a_C=a_G-a_L$ read the ordered exteriors and earlier unordered wall pairs. Their image law uses $\Xi=(1+W)\Pi/2$, with $\Pi$ from the ordinary pair. Recall that $S$ is the ordinary conditional expectation of $(X^0-X^1)/2$ on those data, $W$ that of $(T^0+T^1)/(2N)$ and $W\chi$ that of $(T^0-T^1)/(2N)$. Each uses the same fixed trial. The true vectors are $D=E_{\mathbb R}[\Delta F a_D]$.

For the actual predictable probabilities of P (1) let $V_j$ be their sum in box $j$ after revealing the ordered even neighbors. Write
$$
 v=(40/u_0+18)\log R/(1-e^{-1}),\qquad u_0=2/(1+e).
$$
Let $\mathcal B=\{\min_j V_j<v\}$ and $\mathcal G=\{\min_j\sum_r(1-|\tau_{jr}|)\ge40\log R\}$. Take $B_D=1_{\mathcal B\cap\mathcal G^c}a_D$ on the ordered extension. These variables are never projected as a product of the two projected factors.

Here is a bound at the **original** $v$. Put $h_j=\prod_r\tau_{jr}$. The two odd-strip determinants are integrated against the same normalized pair of densities $H_0H_1/(C_0 C_1)$ of P (1). Given the ordered even walls and component, different open strips factor. By S (4)–(5) the conditional expectation of $|h_j|^2$ is at most $\exp[-(2u_0-u_0^2)V_j]$. The bound is unchanged after averaging over the posterior component. Thus
$$
 \|1_{\mathcal B^c}h_j\|_{L^2(\mathbb R)}\le R^{-57}
$$
because $(2u_0-u_0^2)v>114\log R$. On $\mathcal G$ each $|h_j|\le R^{-40}$. With $A_j=32d|u_j|$ one has $|a_G|\le\sum A_j|h_j|$, $|a_L|\le2\sum |h_j|$. This follows from the ranges of the two site entries and the bound on the hyperbolic tangent of the sum in E (3). Therefore
$$
 \|a_D-B_D\|_2\le e_D,\qquad
 e_G=A_X b_R,\quad e_L=2n b_R,\quad e_C=e_G+e_L,\quad
 b_R=R^{-40}+R^{-57}.                                          \tag{4}
$$
This uses the history-dependent probabilities without any lower bound on their sum. The same inequalities hold in the original test laws. In particular they bound the difference between the scalar on $\mathcal G^c$ in E (9) and its low-mass part, even if $\mathcal B$ reads the orientations. They do not bound the norm of $B_D$ from above by a small quantity.

The formula for the visible part is particularly simple. Define
$$
 \theta_G=m,\qquad\theta_L=r-1,\qquad\theta_C=m-(r-1),\qquad
 H_D=\frac{2(\theta_D(Y^0)-\theta_D(Y^1))}{s_0+s_1}.
$$
Then
$$
 \mathcal P a_D=H_D,\qquad
 \|\mathcal P B_D-H_D\|_2\le e_D,\qquad
 E_{\mathbb R}[\Delta F B_D]=E_{\mathbb R}[\Delta F H_D]+\xi_D,
 \quad |\xi_D|\le24\beta e_D .                                 \tag{5}
$$
To verify the first identity, multiply $a_G,a_L$ by the image density $(1+W)/2$ and then condition the resulting ordinary integrals $S,W\chi$ on the ordered exteriors. They give $(m_0-m_1)/2$ and $(r_0-r_1)/2$. Divide by $(s_0+s_1)/4$ from (2). The exterior condition is crucial here. There is no claim that $\mathcal P B_D$ itself is a function of just the tangents independently of the indicator. The other two assertions follow from (1)–(4). In fact $E_{\mathbb R}[\Delta F H_D]=D$ exactly. The original unprojected squared price in E (9) includes a nonnegative residual orthogonal to the force, which can be dropped in the **vector** route. Dropping it is not an upper bound for E (9).

## 4. A two-sided test and a source-specific lower bound

Write at this trial
$$
 J_D=2\int \theta_D^2/s\,d\pi,\qquad
 Q_D=E_{\mathbb R}H_D^2
     =\iint\frac{(\theta_D(y)-\theta_D(y'))^2}{s(y)+s(y')}
                                             d\pi(y)d\pi(y').
$$
Then
$$
                 J_D/3\ \le Q_D\ \le J_D .                      \tag{6}
$$
Here are details including the constants. Abbreviate $\theta_D=\theta$, $M=\int\theta^2/s$, $g=\theta/s$. We have $\int\theta=0$, $\int s=2$, $s\ge1$ with respect to $\pi$. In the upper bound expand the square. The cross integral of $\theta\theta'/(s+s')$ is nonnegative since it equals $\int_0^\infty(\int \theta e^{-ts}d\pi)^2dt$. The remaining terms cost at most $2M$. For the lower bound the integral of $(\theta-\theta')(g-g')$ against the ordinary product is $2M$. By Cauchy its square is at most $Q_D$ times
$$
 \iint (s+s')(g-g')^2=2M+4\int g^2\le6M ,
$$
using $\int sg=0$. This proves (6), including $M=0$. In particular the constant does not grow when the tilted and ordinary wall laws have a large density ratio.

The quantity $J_D$ is precisely $\|E_\mu[b_D\mid Y]\|^2$ for the actual one-copy mixture and centered inputs of D §1. Let $u=r-1$, $w_1=\omega_i$, and temporarily $\alpha=w_1/(1+w_1)$. Pointwise the joint price before integration satisfies
$$
 \frac{2w_1[u^2+w_1(m-u)^2]}{2+u}
 \ \ge\ 4w_1\left[(1+w_1)
   \big(\sqrt{4+\alpha(m^2+4m)}-2\big)-w_1m\right]
 \ \ge\ w_1^2\,\frac{m^2}{2+|m|}.                              \tag{7}
$$
The first expression on the right is the exact minimum over $u>-1$. Differentiate the quotient, or complete the square in $2+u$. The minimizing $2+u$ is the displayed square root, at least $\sqrt2$ for $0\le w_1\le1$. For the last lower bound, if $u\le|m|$, use $u^2+(m-u)^2\ge m^2/2$ and $w_1\ge w_1^2$. Otherwise use the increasing function $u^2/(2+u)$ at positive $u$. Both bounds hold for all $u$ and hence at the minimizer. No pointwise minimizer has been substituted for the physical likelihood.

Thus at every original square,
$$
 \omega_i Q_L+\omega_i^2 Q_C
 \ \ge\ \frac{\omega_i^2}{3}\int\frac{m^2}{2+|m|}\,d\pi .        \tag{8}
$$
Here $m=d\sum_j u_j(E_p[\psi_{h_j}(z_j)\mid Y]-E_p\psi_{h_j}(z_j))$ is the actual ordinary forecast. This is a limitation on how much **any** tilted likelihood can offset the ordinary site in the joint projected squared test. It is not a lower bound on the angular response. A scalar can be large yet orthogonal to the exterior force.

In the reverse direction, a first-moment bound on the current uses fewer tails. Set
$$
 A=\int m^2/(2+|m|)\,d\pi,\qquad B=\int (r-1)^2/(1+r)\,d\pi.
$$
Cauchy gives $(\int|m|)^2\le A(2+\int|m|)$ and $\int|r-1|\le\sqrt{2B}$. Consequently
$$
 |G|\le12\beta(A+\sqrt{2A}),\qquad
 |L|\le12\beta\sqrt{2B},\qquad
 |C|\le12\beta\int|m-(r-1)|d\pi .                              \tag{9}
$$
These follow by integrating the same exterior mean of $F$ given $Y$ against the three signed measures. In particular the large ordinary-site tail can be charged linearly in $A$ before taking the original trial square.

## 5. A limitation of bulk bounds for the actual signed sources

At this same pin consider full fields before outer projection. With $\widehat r=T/N$ we have
$$
 \widehat J_L=2E_p[(\widehat r-1)^2/(1+\widehat r)]
   =4-8E_p\frac{\widehat r}{1+\widehat r}
   \ \ge\ 4-8(e^{-n\beta d/4}+ne^{-d}) .                       \tag{10}
$$
Indeed the overlap integral is at most $\int\min(p,q)\le p(B)+q(B^c)$ for the actual simultaneous saturation event of [Ordinary stopping (4)–(5)](OrdinaryStoppingAndSaturationOfTheSignedWilsonCore4D.md). The conditional cap there gives $q(B^c)\le ne^{-d}$ and the held energy comparison gives $p(B)\le e^{-n\beta d/4}$ at late onset. Both use the prescribed transported heads, unrestricted joint source and actual child divisors. By (6) the pair-energy formula on full raw fields therefore costs at least $(4-o(1))/3$ in this channel, uniformly at every trial. An argument that needs a small **bulk** second moment here cannot work.

Under $\mu=(p+q)/2$ the label contrast $b_L=2(q-p)/(q+p)$ has this squared norm. Its projection onto $Y$ has squared norm $J_L$, with loss exactly
$$
 \widehat J_L-J_L=8\left(\int\frac{r}{1+r}d\pi
                           -E_p\frac{\widehat r}{1+\widehat r}\right).
$$
Concavity only gives the sign. Small $J_L$ would require the first integral close to $1/2$. The lower bound (10) gives no lower bound for the wall energy or the signed response. For $b_C$ the loss uses the difference of the two residuals including their cross term as in (3).

## 6. The original square and both low-loss cases

For nonnegative fields $f_D$ write
$$
 \mathcal W(f)=\left(\frac1n\sum_{i,D=L,C}w_{D,i}
          \sup_\phi\int f_{D,i}\,d\rho_{i,\phi}^\sigma\right)^{1/2},
 \qquad w_{L,i}=\omega_i=(r_i-R)/R=(R+1-j(i))/R,\quad
 w_{C,i}=\omega_i^2 .
$$
Take the actual residual list, $n>0$, and separate suprema at their own records. With $Q_D^-=\|\mathcal P B_D\|_{L^2(\mathbb R)}^2$ at fixed trial, (4)–(6) give
$$
 \mathcal W(J)/\sqrt3-\epsilon_*
 \le\mathcal W(Q^-)\le\mathcal W(J)+\epsilon_*,
 \qquad\epsilon_*=48R^2\sqrt{e_L^2+e_C^2}.                       \tag{11}
$$
Apply the triangle inequality at each test, then to the supremum and the list of at most $2304nR^4$ pivots. Here $24\beta\epsilon_*\le R^{-30}$ eventually. Also the original E (9) price satisfies
$$
 \frac{P_*}{24\beta\sqrt n}\ge\mathcal W(Q^-)\ge
 \left(\frac1{3n}\sum_i\omega_i^2\sup_\phi\int A_i(z)d\rho_{i,\phi}^\sigma
       \right)^{1/2}-\epsilon_* .                              \tag{12}
$$
For the first inequality use (3) and $\mathcal B\cap\mathcal G^c\subseteq\mathcal G^c$. For the second use (8) on a common square before taking both suprema. Thus a large ordinary forecast at the indicated scale would obstruct that particular squared-charge route. No such lower bound is assumed or proved.

For the direct vector route take $D'=E_{\mathbb R}[\Delta F\mathcal P B_D]$ and $v_D=\widetilde J_D/\widetilde H-D'$. Use $C'=G'-L'$, $v_C=v_G-v_L$. The integrands under the same $\rho_\phi$ are
$$
 |L'|^2+2L'\cdot v_L+|v_L|^2,\qquad
 |G'|^2+|L'|^2-2G'\cdot L'
 +2(G'-L')\cdot(v_G-v_L)+|v_G|^2+|v_L|^2-2v_G\cdot v_L .
$$
The mixed term at every outer shell is a product of vector means. The orthogonal residual in (3) never enters these means. Equations (5) and CG418 (13) bound the two Gram numerators by
$$
 \left[24\beta\left((\sup_\varphi\int Q_D^-d\rho_\varphi)^{1/2}
                     +e_D\right)+R^{-16}\right]^2 Z_\phi .
$$
Null forms vanish. Thus
$$
 \mathcal T/\sqrt n\le24\beta\mathcal W(Q^-)+24\beta\epsilon_*
                       +48\sqrt2 R^{-14}.                         \tag{13}
$$
For [Local angular loss](LocalAngularLossInTheInvariantWilsonTransfer4D.md) (20),(24)'s $\mathcal P/\sqrt n$ replace the last term by $576\beta R^2\sqrt{4+(2+A_X/\sqrt2)^2}\,b_{\rm err}\le R^{-14}$ eventually. In this notation the scalar price $\mathcal P$ in that paper is distinct from the conditional projection operator used here. For the full $H_D$ use $D'=D$ and replace the first two terms in (13) by $24\beta\mathcal W(J)$ by (6).

D (6) outwards on $b_D$ and contraction from its last interface to $Y$ give $J_D\le \|b_D\|_\infty^2(e^{-S_{b_D}}+4q_0\epsilon)$, where $q_0$ counts bands and $\epsilon=O_n(R^{-188})$ is D (1). All consecutive bands between $5R/8$ and $7R/8$ are available on this pass. For a two-ended estimate keep the disjoint halves in D (7), with $f=F-E_\mu F$. It follows from (5) that
$$
 |D'|\le 24\beta e_D+24\beta\|b_D\|_\infty
     (e^{-(S_f+S_{b_D})/2}+4\sqrt{q_0\epsilon}+4q_0\epsilon).      \tag{14}
$$
This pays the actual low predictable-mass **vector** whenever aggregate loss is at least $80\log R$, regardless of the probability of insufficient predictable mass. There is no extra exceptional-history event for that part. The original unprojected test E (9) still includes the second term in (3).

## 7. One signed scalar test on the ordinary history space

The following uses the actual source on one fixed terminal wall, without any high power of the bulk likelihood. Take the joint $Y$ above in the original periodic experiment before the prescribed disclosures. Write $\lambda$ for its ordinary marginal. For a sign vector $\sigma$ let
$$
 U^\sigma=\frac{E_0[T^\sigma\mid Y]}{E_0 T^\sigma}-1,\qquad
 M^\sigma=E_0[X^\sigma\mid Y]-E_0 X^\sigma,\qquad H^\sigma=M^\sigma-U^\sigma .
$$
Use all boxes inside the same $E_0 T^\sigma$. The numerators given this $Y$ are the same inner predictions at every stopped prefix by separation. Let $0<\tau\le1/32$ and define the **single** ordinary terminal variable
$$
 Z=\max_\sigma
  \left(\frac{(U^\sigma)^2+(H^\sigma)^2}{2+U^\sigma}-\tau^2\right)_+ .
                                                                    \tag{15}
$$
This keeps the signed product $-2M^\sigma U^\sigma$. It has only linear growth in a large positive likelihood for bounded $M^\sigma$. It is measurable before choosing a trial test, and the maximum is taken on the same field for the full sign family.

At any child put $d_1=E_\pi U^\sigma$, $d_2=E_\pi H^\sigma$, omitting $\sigma$ on the right below. The following identities retain the local shift of the divisor:
$$
 1+d_1=\frac{b/a}{E_0T^\sigma},\quad
 \theta_L=\frac{U-d_1}{1+d_1},\quad
 \theta_C=H-d_2+\frac{d_1}{1+d_1}(U-d_1),\quad
 s=\frac{2+U+d_1}{1+d_1}.
$$
The incoming version uses $(B_0/A_0)/E_0T^\sigma$. If $E_\pi Z\le\tau^2$ then
$$
 d_1^2,\ d_2^2\le2\tau^2(2+d_1),\qquad
 |d_1|,|d_2|\le3\tau,\qquad J_L,J_C\le100\tau^2 .                \tag{16}
$$
The first bounds follow by Cauchy with weight $(2+U)^{-1}$. Solve the quadratic for $d_1$ first. In this weighted $L^2(\pi)$ norm both $U-d_1$ and $H-d_2$ have norm at most $(\sqrt2+3)\tau\le5\tau$ since $2+U\ge1$. Both signed normalized inputs have norm at most $5\tau/(1-3\tau)$. Then $1/s\le(1+3\tau)/[(1-3\tau)(2+U)]$, giving $J_D\le 50(1+3\tau)\tau^2/(1-3\tau)^3<100\tau^2$. The change of measure has been made on the same trial.

Work in the ordinary filtration of [Forecast increments §5](ForecastIncrementsAndRareTrialsInTheSignedWilsonPrice4D.md#5-a-common-event-without-an-exponential-prefactor), including auxiliary randomness, stopping and all intervening unpriced items. The process $E_0[Z\mid\mathcal H_i]$ is a nonnegative martingale of **one fixed variable**. Pad after stopping. For every active trial the positive cap integration of [Ordinary stopping (2)](OrdinaryStoppingAndSaturationOfTheSignedWilsonCore4D.md) gives
$$
 E_\pi Z\le K_\beta E_0[Z\mid\mathcal H_{i-}],\qquad
 K_\beta=(24\beta)^3e^{1+24\beta}/c,\quad c=8/(3\pi^3).
$$
Indeed on the angular cap of radius $1/(24\beta)$ at the given argument the six-face weight with all other coordinates fixed changes by at most a factor $e^{1/2}$ and $Z$ reads no fresh link. Integrate the numerator inequality and use $a(z)/A_0\ge e^{-24\beta}$. This comparison is uniform even for the points selected by polynomial localization. Stopping at the first crossing of $\tau^2/K_\beta$ by the ordinary martingale proves
$$
 P_0(\text{some failure of (16) on the list for some sign or trial})
 \le\min(1,K_\beta E_0Z/\tau^2).                                 \tag{17}
$$
There is no tilted martingale in this inference.

Take $\tau=\min(1,\sqrt{C_{\rm tar}})/(2^{18}\beta R^2)$. On the success set of (17), (13) with $H_D$ instead of $\mathcal P B_D$ gives
$$
 24\beta\mathcal W(J)\le 1152\sqrt{200}\,\beta R^2\tau
                         <\sqrt{C_{\rm tar}}/8 .
$$
This would pay both $\mathcal P/\sqrt n$ and the weighted (51) with room for the stated errors. The unproved terminal estimate for this route is
$$
 E_0 Z\le K_\beta^{-1}\tau^2 C_{n,h,\delta} e^{-\gamma R}.         \tag{18}
$$
Here the leading constants, head normalizations and $\gamma$ must precede the ordered repeated list. The event is per placement. Even a union-free (17) has no small right side from the estimates available. For example $U\ge-1$, $E_\lambda |U|\le2$, $|M|\le A_X\epsilon_\beta$ by held ordinary prediction. Thus (15) gives
$$
 E_0 Z\le 6\cdot 2^n +2 A_X^2\epsilon_\beta^2
$$
by $U^2/(2+U)\le |U|$ and $H^2\le2U^2+2M^2$. This bound prices the sign maximum explicitly and leaves (17) at one eventually. For an attempted replacement of $Y$ by the full field the first summand of (15) alone gives expectation at least $2-4(e^{-n\beta d/4}+ne^{-d})-\tau^2$ for one sign by (10). The bulk replacement thus cannot prove (18). The projected terminal estimate is open.

Keep the four retention logs $\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$ in the moving likelihood. The ordinary increment is $(x-d_x)/(aR_0(h,z))-(X_0-d_{X_0})/(A_0R_0(h))$ before subtracting that corrected likelihood. The one ordinary lower failure $M_c e^{-4v_c}$ and motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$ of [Central signs §7](CentralSignsAndNoisyRotationsAtTheWilsonTrial4D.md#L180), with $M_c\le n(4R+1)^4$, $v_c=6\lfloor R/8\rfloor^4$, remain separate. No unpaid wall estimate goes into that failure.

This is a finite calculation. The low predictable-mass part invisible from the outside can be removed from the signed current exactly. For the visible part, the case of low aggregate loss and the tail in (18) are still unresolved. Neither the lower bound (12) for a sufficient test nor the obstruction (10) for a finer observation disproves CG418 (51).
