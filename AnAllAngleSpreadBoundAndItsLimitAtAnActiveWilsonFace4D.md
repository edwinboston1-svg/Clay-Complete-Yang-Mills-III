# An all-angle spread bound and its limit at an active Wilson face

27 December 2026. Continue [One boundary sphere](OneBoundarySphereForTheSixWilsonDetours4D.md) (S) and [Removing high angular degrees §6](RemovingHighAngularDegreesFromTheMeasuredWilsonVariations4D.md) (A). I show that the added angular covariance is bounded by twice the squared radius deficit at **every** angle. I also prove a lower bound on a corresponding spread under both actual child laws whenever one detour is still open. This limits the gain of a spread estimate. It is no lower bound on the signed current.

## 1. The reflected direction

In scaled coordinates take $|H|\le r_0$, $|U|=r_0$, $|z|=1$. The positive measure $\mu_H$ of S §1 satisfies $\int e^{w\cdot U}d\mu_H=e^{w\cdot H}$ for every unit $w$. The **probability** in this section is $K(dU)=e^{z\cdot(U-H)}\mu_H(dU)$. By the intrinsic first and second derivatives in S §§2–3, with $\alpha=z\cdot H$ and $\delta=E_K(z\cdot U)-\alpha$,
$$
 E_K U=H+\delta z,\quad
 \operatorname{Cov}_K(U_T)=\delta\,{\rm Id}_3,\quad
 \delta^2+(3+2\alpha)\delta+\operatorname{Var}_K(z\cdot U)
                         =D,\qquad D=r_0^2-|H|^2 .
$$
In particular $\delta\ge0$. For all $\alpha$,
$$
             \delta\le\min\{r_0-\alpha,\,2D\}.                       \tag{1}
$$
Indeed the first bound is immediate. If $\alpha\ge0$, even $\delta\le D/3$. This covers $H=0$ and $r_0=0$. Otherwise let $n=H/|H|$, $b=-z\cdot n>0$ and $w=z+2bn$. Since $|w|=1$ the transform gives
$$
 E_K e^{2b n\cdot(U-H)}=1 .
$$
Set $R_0=2r_0$, $\theta=(r_0-|H|)/R_0$, $Y=(r_0-n\cdot U)/R_0$ and $s=2bR_0$. Then $0\le Y\le1$, $E_KY=\theta+b\delta/R_0$ and $E_K e^{-sY}=e^{-s\theta}$. Concavity of $1-e^{-sy}$ gives
$$
 \theta+b\delta/R_0\le(1-e^{-s\theta})/(1-e^{-s})
                           \le\theta+s\theta(1-\theta).
$$
For the last inequality the difference of the right and middle expressions, as a function of $\theta$, vanishes at both endpoints. Its derivative starts at $1-s/(e^s-1)>0$ and is concave since its own second derivative is $-s^3e^{-s\theta}/(1-e^{-s})$. The derivative's nonnegative set is an initial interval, so the difference is nonnegative. It follows that $\delta\le 2R_0^2\theta(1-\theta)=2D$. This includes $|H|=r_0$. The reflected direction is used only to integrate a **single** kernel, never as an independently chosen argument of a Gram numerator.

In the Brownian construction the same conclusion holds with $\delta$ the mean exit time under the drift. To see the precise law, write $B_t$ for standard Brownian motion from $H$ and $\tau$ for its first exit. On paths up to time $t$ the drift-$z$ measure has density $L_t=\exp[z\cdot(B_t-H)-t/2]$ by completing the Gaussian squares on every partition and then using the cylinder monotone class. The drifted and ordinary exit times have geometric tails at integer times. On any next unit interval an increment longer than $2r_0$ ensures exit and has fixed positive probability independently of the past. For each bounded stopping time $\tau\wedge t$ the restricted derivative is $L_{\tau\wedge t}$ by the martingale identity. The stopped densities are bounded by $e^{2r_0}$. For events measurable at exit intersect first with $\{\tau\le t\}$ and pass to the limit, obtaining $L_\tau$ on the whole stopped field. The exit point thus has the normalized law $K$ by the representation and uniqueness of S §1. Under the drift, optional stopping of $B_t-H-tz$ at $\tau\wedge t$ and integrability of $\tau$ give $E^z B_\tau-H=z E^z\tau$. This verifies the identification independently of (1).

## 2. Variation within and between completions

Use the original sphere $r_0=6\lambda=12\beta$, $H=\lambda\sum_{j=1}^6 p_j$ where $p_j$ are the six oriented unit detours. Each $p_j$ is held as a function of the raw complement at this prefix and misses the trial link. A fully held detour is included as a constant. The deterministic path spread is
$$
 D=\frac{r_0^2}{72}\sum_{j,k}|p_j-p_k|^2 .
$$
Use the genuine uncut child probabilities $p_z=w_z/a(z)$ and $q_z=w_z T/b(z)$ of [Drawn child](ObservationVariancesAtTheDrawnWilsonChildAndThePriceAtEveryTrial4D.md) (D0), for the full joint tilt of the ordered heads. For any of $\nu=p_z,q_z,(p_z+q_z)/2$ put
$$
 S_\nu=\inf_{c\in\mathbb R^4} E_\nu\frac16\sum_j|p_j-c|^2
      =1-|E_\nu H/r_0|^2,\qquad
 r_0^2 S_\nu=E_\nu D+E_\nu|H-E_\nu H|^2 .                         \tag{2}
$$
The last term matters, since the common direction may fluctuate. Let $\bar\nu=(p_z+q_z)/2$ and $S_*=S_{\bar\nu}$. The two normalized children are mixed **after** division by their own positive integrals. For a unit trial tangent $v$, conditional variance and (1) give
$$
 \operatorname{Var}_{\nu K}(v\cdot U)
 =\operatorname{Var}_\nu(v\cdot H)+E_\nu\delta
 \le r_0^2\min(1,2S_\nu).
$$
Here the notation $\nu K$ includes the auxiliary transition depending on the completion. This prices every unfavorable direction under its actual probability. The elementary upper bound $r_0^2$ follows from the support. No exceptional event or tilt transfer is involved.

Let $I_Y,J_Y$ be S §4's projected site variance and ordinary-to-tilted entropy on the sphere. In S (2) center the force at its ordinary mean for the first response and at its mixture mean for the second. Both centered coefficients have zero ordinary integral. For the likelihood coefficient $V-1$ use $(V-1)^2/(V+1)\le2(V-1-\log V)$, $V=dQ_z/dP_z$. The other factor in Cauchy uses the sum $P_z+Q_z$ of the projected laws. Taking unit directions gives
$$
 |G|^2\le r_0^2 A I_Y,\qquad |L_1|^2\le4r_0^2 B J_Y,\qquad
 A=\min(1,2S_{p_z}),\quad B=\min(1,2S_*).                          \tag{3}
$$
The site energy has its own price even for $J_Y=0$.

For the radius-twelve construction of A, $D$ includes the additional $\lambda^2(12^2-6^2)$, so the small-spread implication in (3) is not used with that larger sphere. Its bound $|U|\le24\beta$ is paid in A §5.

## 3. A lower bound from an actually free detour link

At a raw prefix let $k$ be the number of detours each containing at least one unheld raw link, besides the fresh pivot which is absent from all detours. Work at any fixed trial. For every law in §2 one has
$$
             S_\nu\ \ge\ k/(48\beta).                              \tag{4}
$$
Indeed on each such path choose a free link and condition on all remaining links. It is outside the core stencils eventually, since its base radius about the pivot center is at least $R$ and the different centers have distance at least $16R/3$. Its conditional density under either of the two children is proportional to $e^{t v\cdot u}$ against unit probability Haar, where $v$ is a unit quaternion and $0\le t\le12\beta$. This follows by orienting its six incident plaquettes, including all already fixed links. The entire multiplier $T$ misses this coordinate. The posterior mixing proportions may depend on the conditioned links, but these two one-link kernels agree. Each selected link occurs just once on its path since the period exceeds the size of the elementary detour. Multiplication on either side by held unit factors and inversion act orthogonally on $\mathbb R^4$.

Under this one-link kernel let $x=v\cdot u$ and $m=E x\ge0$ by pairing $x,-x$. Rotation invariance gives $E u=m v$. Integrating the derivative of $(1-x^2)^{3/2}e^{t x}$ from $-1$ to $1$ gives $3m=t E(1-x^2)$ since the coordinate density before reweighting is proportional to $\sqrt{1-x^2}$. If $m<1/2$, the trace variance is $1-m^2>3/4$. Otherwise $t>0$ and $1-m^2\ge3m/t\ge1/(8\beta)$. Thus for every deterministic center $c$, the expected square on this path at this parent is at least $1/(8\beta)$ by first conditioning on the other links. Add the inequalities before taking the infimum in (2). No independence among paths is required. The proof uses the uncut child and does not assume the same density after a rough restriction.

Thus $k\ge1$ implies $A,B\ge1/(24\beta)$. If $k=0$ all six detours are fixed and $G=L_1=C=0$ by constancy of the force, as in [root 3025](Aperanton/AUniformTrialDensityComparisonForTheWilsonStar4D.lean). At an active star, even the improved multipliers can reduce the variance and entropy allowance in (3) by at most a factor $24\beta$ on the squared scale. This statement is about the specified upper estimator. It gives no positive lower estimate for $|G|,|L_1|$ or $|G-L_1|$.

## 4. One adaptive event and the original signed square

At each active pivot use the same weight $w=(r-R)/R$, and set
$$
 D_{\rm sp}(z)=w^2 A(z) I_Y(z)+w B(z)J_Y(z).
$$
The two $S_\nu$ in (3) are nonnegative infima against their respective raw laws. At distance $\eta$ in trial angle, each normalized raw density ratio is bounded by $e^{24\beta\eta}$ in both directions, also for their mixture. The centers in (2) range over a fixed space and each path misses the trial, so this same comparison holds for $A,B$. The projected costs of S §5 have the same factor separately. Hence the comparison for $D_{\rm sp}$ is $e^{48\beta\eta}$ including zeros. Measurability follows from (2) by raw integration and S §5 for the projected costs. At fixed seed take the first parent with $\max_{\sigma\in\mathcal S_i}\sup_z D_{\rm sp}^\sigma(z)>2b_{r_i}$. Select the first violating point in the fixed countable dense enumeration and then the first violating active sign as in S §5. This is a decision in the **original** incoming sigma field. The selected sign still violates $b_{r_i}$ on a cap of radius $1/(96\beta)$. Its actual conditional probability is at least
$\kappa=c(96\beta)^{-3}e^{-24\beta}$, $c=8/(3\pi^3)$, by $a(z)/\bar a$ and the polar Haar formula. Summing only disjoint first indices and integrating the seed proves the conversion with factor $\kappa^{-1}$.

Use $a_*=\min(1,\sqrt{C_{\rm tar}})$ and $b_r=a_*^2\theta_r/(2^{32}\beta^2 R^3)$ with S §6's $\theta_r$. S (4) costs at most $b_r/2$ eventually since $A,B\le1$. Only $I_Y,J_Y$ are approximated by the restricted observations there. $A,B$ remain the **uncut** costs. The sufficient estimate for the failure probability is now
$$
 P\{\exists i,\sigma\in\mathcal S_i:
   w_i^2 A^\sigma(Z_i) I_{Y,g}^\sigma(Z_i)
    +w_i B^\sigma(Z_i)J_{Y,g}^\sigma(Z_i)> b_{r_i}/2\}
       \ \le\ C_{n,h,\delta}\,\kappa e^{-\gamma R}.                \tag{5}
$$
This is unproved. There is no extra sign or placement factor. The two-loop size of $\kappa^{-1}$ is $\Theta_\delta(R^{44/\pi^2}(\log R)^{3+1224c_1/121})$, $c_1=11/(6\pi^2)$. The inverse spread gain on an active star is at most logarithmic in $R$ by (4).

On the complement of the incoming first violation use $|C|^2=|G|^2+|L_1|^2-2G\cdot L_1$ at one argument and (3). Then $w U_L^2\le1152\beta^2 b_r$ and $w^2 U_C^2\le2304\beta^2 b_r$ at the two completed suprema. Summing over the $2304nR^3$ upper count per layer gives $\mathcal N^2\le2304\cdot3456\,a_*^2 n/2^{32}$. Apply the CG418 (13) tolerances at that pivot to the original denominator $\int\phi^2\widetilde H^2$. The two (51) prices are $U_L+R^{-16}$ and $U_C+R^{-16}$ as in S §6. The second numerator includes $-2\int\phi^2\widetilde J_G\cdot\widetilde J_L$ with the unaltered test. The linear and quadratic corrections, $\mathcal P/\sqrt n$ and the two-label moving and fixed cut accounting are unchanged from D0 §4 and L §§3–4. In particular neither the variance comparison nor the small-spread case is paid from a new ordinary charge exception. Leading constants and rate precede the ordered list. The first layer stays joint and the inward force at $R+1$ uses D0's deeper integrated wall.

The favorable path-spread factor and its limit above are finite paper results. No root for them or for (5) is claimed. The comparison still needs control of the observable conditional variation inside regular walls or a stronger signed pairing estimate.
