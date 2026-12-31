# Inside the interpolation interval with three Wilson weights at a time

27 December 2026. Paper proof supplement to [the shifted comparison](TheTwoShiftedWilsonWeightsAndTheActualHiddenSubtraction4D.md) at e6ff6c9def. A one-sided test of the true normalized densities suffices on an explicit finite mesh. It uses two additional points near the ends. It does not require physical inputs at any extrapolated coupling. The bound on the resulting positive parts remains open.

## 1. Fixed middle law

Let $X$ be real, $|X|\le H$, $H>0$, $K(t)=\log E\exp(tX)$ and $D(t)=K(t)+K(-t)$. Write $v=\operatorname{Var}_r X$ under density $\exp(rX-K(r))$, and $m_j$ for the central moments there. Direct differentiation gives $K''=v$, $K'''=m_3$, $K''''=m_4-3v^2$. For instance $m_j'=m_{j+1}-jv m_{j-1}$ since the tilted mean has derivative $v$. Differentiation is justified on every compact real interval by the bounded support. For independent copies under this **same tilted probability**,
$$
  2m_4+6v^2=E_r(X-X')^4\le 4H^2 E_r(X-X')^2=8H^2v .
$$
Since $m_4\ge v^2$ and $v\le H^2$,
$$
 -2H^4\le -2v^2\le K''''(r)\le 4H^2v-6v^2
     =\tfrac23 H^4-6(v-H^2/3)^2\le\tfrac23 H^4.                      \tag{1}
$$
The lower and upper bounds occur for laws supported on $\{-H,H\}$ with variance $H^2$ and $H^2/3$, respectively. Also $|K'''|\le 2Hv\le2H^3$.

Taylor with the two fourth-order remainders therefore gives at **every** nonzero $t$
$$
 -H^4t^2/6 \le D(t)/t^2-\operatorname{Var}X \le H^4t^2/18 .           \tag{2}
$$
The factor is $2/24$ times (1), since the odd terms cancel at the middle. With any observation $\mathcal G$, write $M=E[X\mid\mathcal G]$, $v_{\mathcal G}=\operatorname{Var}(X\mid\mathcal G)$. Then
$$
 0\le D(t)/t^2+H^4t^2/6-Ev_{\mathcal G}-\operatorname{Var} M
 \le 2H^4t^2/9 .                                                       \tag{3}
$$
This improves the proposed $1/3$ upper excess. It does not assume $E X=0$. That centering is needed for $\operatorname{Var} M=E M^2$. A replacement lower certificate $L\le Ev_{\mathcal G}$ adds exactly $Ev_{\mathcal G}-L$ to the excess.

## 2. One Wilson conditional fiber

Take [the actual law, signs and schedule](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L19), $P_u=e^{uT}P_0/Z(u)$, $Z(u)=P_0 e^{uT}$. Use $X=T-P_uT$ frozen at the middle and $H=(1024/\min c_h+10^6)nR^5$ at common fixed-tuple onset. The oscillation of $T$ is at most $H$, so this bound also holds after centering under **any** of the conditional tilted laws. On the torus $P_0=\mathsf W$ and the full $T$ is the signed sum of core heads at $32R/c_h$ with all periodic subtractions. On the mixed interpolation $P_0$ is the product of the ordinary fillings at the prescribed exteriors and the score also has the negative crossing-exponent difference to the maximizing exteriors for this sign choice. Do not change the data at the three parameters. No shift in field coordinates is needed here. A shift preserving only the global reference, without preserving a conditional fiber, cannot be used inside its conditional partition.

Let $\mathcal G$ be the full separating near wall $Y_0$ on the single joint strip or a fixed raw exterior. Put
$$
 Z_y(u)=E_{P_0}[e^{uT}\mid\mathcal G=y],\qquad
 g_y(u)=Z_y(u)/Z(u).
$$
Both are strictly positive. These are versions given by compact Haar integration over exactly the same free coordinates at each parameter. The ordinary conditional denominator in $Z_y$ and the global denominator in $g_y$ are both required. Thus $P_u^\mathcal G=g_y(u)P_0^\mathcal G$. The two total exponential moments in (2) are $e^{\mp tP_u T} Z(u\pm t)/Z(u)$. The two fiber moments are $e^{\mp tP_u T} Z_y(u\pm t)/Z_y(u)$. In both products the frozen shift cancels. For an observation with an auxiliary selection kernel one would have to include its likelihood in the fixed base and use it unchanged at all three parameters. Changing the stop with the parameter inside this calculation is not permitted.

Define
$$
 d_y(u)=\operatorname{Var}_{P_u}T-\operatorname{Var}_{P_u}(T\mid y),
 \quad A_y(u,t)=\frac1{t^2}\log\frac{g_y(u)^2}{g_y(u-t)g_y(u+t)} .
$$
Subtract the two (2)'s. For $0<t\le\min(u,1-u)$,
$$
 |d_y(u)-A_y(u,t)|\le2H^4t^2/9,\qquad
 |d_y'(u)|\le4H^3,\quad |d_y''(u)|\le8H^4/3 .                         \tag{4}
$$
The derivative bounds extend to the endpoints. In particular the conditional variance subtraction is tested on that **same configuration**, even when the difference is negative. Its signed mean under $P_u^\mathcal G$ is exactly the projected squared norm. For a posterior on a **fixed** additional record the same statement holds under its own middle law. No such law replaces the original probability in the unconditional energy.

## 3. A mesh using only the positive side

Choose $\ell>0$ and set
$$
 m=\max(3,\lceil H\rceil,\lceil H^2/\sqrt\ell\rceil),\quad
 h=1/m,\qquad t_*=\min(h/2,\ell/(8H^3)).
$$
Use the $m-1$ tests $(ih,h)$ for $1\le i<m$ together with $(t_*,t_*)$ and $(1-t_*,t_*)$. Denote this set by $\mathcal N$. It has $m+1$ elements. Every parameter of every test is in $[0,1]$. No lower bound for $A_y$ will be used.

At a mesh center the error is at most $2\ell/9$. Between the first and last centers interpolate $d_y$ linearly at consecutive centers. By (4) the interpolation error is at most $(8H^4/3)h^2/8\le\ell/3$, since the distance product to the two endpoints of an interval of length $h$ is at most $h^2/4$. On either terminal segment of length $t_*$ use the nearest center and $4H^3t_*\le\ell/2$. Thus at every $u$ one has
$$
 (d_y(u)-2\ell)_+
 \le\sum_{(v,t)\in\mathcal N:\ |v-u|\le h} (A_y(v,t)-\ell)_+.         \tag{5}
$$
Indeed the two relevant positive interpolation weights sum to one, and in the endpoint case $2\ell/9+\ell/2<\ell$. A uniform step of size $h$ extrapolated to an endpoint using only one-sided bounds on interior values would not follow from the second derivative bound.

Set $B(v,t)=P_v[(A_y(v,t)-\ell)_+]$ using the middle **tilted** law for each test. For $|u-v|\le h$, the Radon–Nikodym ratio of $P_u$ against $P_v$ is bounded by $e^{Hh}\le e$, including both normalizers. Each test is used on length at most $2h$. Therefore
$$
 \int_0^1 P_u[(d_y(u)-2\ell)_+]\,du \le 2eh\sum_{\mathcal N}B(v,t).
                                                                         \tag{6}
$$
There is no factor of the mesh size multiplying the largest $B$ beyond $2eh(m+1)\le 8e/3$. This uses the same law for the conditional square, its center and the density-ratio test at each knot.

For the two signed experiments, the full joint near-wall energy is at most $2\ell+2eh\sum B$. At the stopped predictive stage use [the full denominator](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L144), not a changed prefix. All visits and their detours are central and are screened by the same $Y_0$. With the indicated buffered bound $\eta_j\le1$ for each list, the sum of the six clean energies integrated over $u$ is at most
$$
                  24(2\ell+2eh\sum_{\mathcal N} B).
$$
There is no gap due to the mesh at a moving stop, since the mesh is used only for the full joint wall **before** any stopping. For the order-$n$ price alone one can use the weaker signed mean test $\int_0^1 P_u d_y(u)\,du=O(n)$ without the positive parts. The estimate does not identify the sign of each cross term separately.

## 4. A separate ordinary test for the other tail

Take the torus, $\ell=nC_v/4$. The right side of (6), maximized over all sign choices, bounds $K_0$ of [the joint comparison](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L295). Put $b_v=2\ell$. For the ordinary oscillation use [the distinct far force](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L332) $O_\epsilon$ with $\mathsf W O_\epsilon=0$ and $|O_\epsilon|\le H$. Increase $H$ if necessary so that the range of $O_\epsilon$ is at most $2H$. For $s>0$ define $G_s=E_{\mathsf W}(e^{sO_\epsilon}\mid Y_0)/\mathsf W e^{sO_\epsilon}$. Conditional Jensen and the global bound on the second derivative of the log partition by $H^2$ give
$$
 E_{\mathsf W}(O_\epsilon\mid Y_0)
      \le s^{-1}\log G_s+sH^2/2 .
$$
For $s=\min(1,nc_o/(2H^2))$ a sufficient bound for the positive-part price at $nc_o/2$ is
$$
 K_o=\max_\epsilon\mathsf W[(s^{-1}\log G_s-nc_o/4)_+].
$$
This last test uses an auxiliary tilt containing the site, not a knot of the core tilt. Test it under the ordinary measure. It is insufficient to replace the site by the spatial sum or to choose the sign as a function of the field inside the partition.

The [first-loss and nesting argument](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L309) now bounds the full ordinary failure probability by
$$
  2^n\sqrt2 e^{b_v+1}\sqrt{K_0}/(\chi\sqrt{b_v})
         +2^{n+1} K_o/(nc_o),
 \qquad \chi=\min(1/2,1/H,b_v/(4H^3)).
$$
This serves the $R$ link-base exteriors simultaneously, the two head labels with any repetitions and all parameters and signs, within the stated separation and period conditions. If $h\sum B$ and $K_o$ are bounded by $C_{n,\delta,\mathrm{labels}}e^{-\gamma R}$ for a common $\gamma>0$ chosen before the tuple, every smaller rate than $\gamma/2$ works at fixed-tuple onset. The mesh itself proves neither bound. In particular a useful estimate must price the log curvature on the scale $t^2\ell$, not just show that the three densities have the same exponential order. For an interior knot with $h$ of order $\sqrt n/H^2$, this is of order $n^2/H^4$. At the two additional endpoint tests it can be as small as order $n^3/H^6$. The finite, centered pressure comparison alone has no such implication.
