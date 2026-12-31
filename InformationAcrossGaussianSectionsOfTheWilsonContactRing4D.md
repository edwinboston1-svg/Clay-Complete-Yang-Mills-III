# Information across Gaussian sections of the Wilson contact ring

27 December 2026. III/master, Integrated Ring. Paper results continuing `c25e824cb3` and `c59d4aa88a`. The Gaussian integrations below split actual Wilson factors exactly. They never replace a Wilson link by a linearized field. The result isolates a collective variance estimate at a specific scale. I do not have that estimate.

## 1. The experiment and an integrated bound

Use [the two signed heads and contact order](FromAngularDerivativesToFunctionSizeOnWilsonContactLayers4D.md#L5), with the full density and global centering of [J (5)](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L66). In fact any deterministic order of the same full layers works here. Use the fundamental full trace on the periodic $N^4$ lattice with $4\mid N$, $N>8R+8$, $\beta\ge1$. Set $a=\lfloor3R/5\rfloor$, $b=\lfloor4R/5\rfloor$. For a fixed separated tuple of length $n\ge1$ and fixed signs, use
$$
 S_i=\epsilon_i(32R/c_{h_i})\sum_{v\in z_i+[0,\lfloor R/2\rfloor]^4}
        (E_{h_i}(v)-\mathsf W E_{h_i}(0)),
$$
where $E$ is the transported-minus-present electric–magnetic expression in [H §1](HiddenVarianceAndPropagationOfTheCleanWilsonContactScore4D.md#L5), for F112 or F123. The arguments apply to each of these experiments.

* Use the mixed path in the ball through $b$, with log tilt $(1-t)S_i+tD_{y_i}$ on ordinary filling at its maximizing exterior and score $X_t$ equal to $D_{y_i}-S_i$ minus its **whole** current mean. Take the product at fixed exteriors for separated balls and sum the scores. This handles every choice of those exteriors.
* Use the simultaneous torus law proportional to $\exp(t\sum_i S_i)\,d\mathsf W$ and score $X_t=\sum_i S_i-E_t\sum_i S_i$. There is one joint denominator, with no freezing or factoring of the outer field.

Constants below precede the tuple, placements, physical $\delta$ and signs, with the two positive head constants fixed. Take the common onset after those data and impose the schedule and separation in H. Thus $\beta=(11/(6\pi^2))(\log R+(51/121)\log\log R)+O_\delta(1)$ and $a_m d_\infty\ge\delta/3$. Throughout $0\le t\le1$. In either case
$$
 \int_0^1 E_t X_t^2\,dt \le C n R^5                                         \tag{1}
$$
by differentiating the mean of the uncentered exponent derivative and using its oscillation. The ordinary centering constants are retained until they cancel.

Consider contact at radius $a$ for $j=0$, or the pairs at $a\pm jD$ for fixed $1\le j\le5$ with the free buffer $D$ of J. At each origin use all positive links of those base radii. Let $D_j^2(t)$ be the sum of squared clean prediction norms over all the rows, with $G_i=\{|v_i|>s_0\}$, $s_0=1/10$ or $1/4$, where $v_i$ is the sum of the six staples. More explicitly the increment is
$$
 \frac{E_-[X_t1_{G_i}k_i(q)]}{E_- k_i(q)}-E_-[X_t1_{G_i}],
 \qquad k_i(q)=\frac{e^{2\beta q\cdot v_i}}{\int e^{2\beta q'\cdot v_i}\,dq'}.
$$
Use the preceding prefix for $E_-$ and the true prediction $E_-k_i$ to integrate its square. There are no extra pins, pointwise posterior cuts or other disclosures.

The construction below defines a nonnegative number $B(t)$ by one-coordinate conditional variances of the **predicted score** on exact sections inside the ring. Put
$$
 A_\beta=5\beta \exp(10000\beta/2499),\quad
 \mathcal T=\{t:B(t)<7 A_\beta\log R\}.
$$
With $\eta$ of J (4) I obtain the following unconditional inequalities:
$$
 \begin{split}
 D_j(t)^2&\le(1+\sqrt{n\eta})^2 E_t X_t^2\,\exp(-B(t)/A_\beta),\\
 \int_{[0,1]\setminus\mathcal T} D_j(t)^2\,dt &\le 4 C n R^{-2}.          \tag{2}
 \end{split}
$$
This is a split of the integral in time. No time is deleted from the target. The term on $\mathcal T$ remains. For fixed data $7 A_\beta\log R=o(R^{3/4})$ because $110000/(14994\pi^2)<.744$. The available number of radial passages is of order $R$. The exact test is for the amount of variance detectable by coordinate updates, accumulated over them. It does not require a uniform spectral gap of the entire Wilson field.

## 2. A section of one passage

Write $H_i$ for the union of both complete layers at distances $(j+1)D+i$ on either side of $a$, for all centers. Take $0\le i\le L=\lfloor R/14\rfloor$. At sufficiently large cutoff the inner walls enclose the source links and the outer walls are strictly below $b-1$. For each $i$ the pair separates the contact from all terms of $X_t$. Use $I_i=\operatorname{Var}_t E_t[X_t\mid H_i]$. The first inequality to be used is $D_j(t)\le(1+\sqrt{n\eta})\sqrt{I_0}$. Indeed the conditional expectation of $X_t$ at $H_0$ can be substituted in every flagged increment by screening. The unflagged operator into the orthogonal sum of prefix differences has norm at most one. The squared norm of the removed vector is bounded by summing $E_t[1_{G_i^c}(E_t[X_t\mid H_0])^2]$ over contact rows and using J (4) conditional on $H_0$. This is the free-patch comparison before conditioning on the contact prefix. The fee is at most $n\eta I_0$ and $n\eta\le1$ eventually.

Between $H_i$ and $H_{i+1}$, each face having links on both sides has one consecutive arc on each in cyclic order. Indeed the four positive bases are $x,x+\hat\mu,x+\hat\nu,x$ in that order, with the repeated base cyclically adjacent. The masks cannot alternate. Write the two words as $u,v^{-1}$, with $u$ on the side nearer the contact. Both are unit quaternions, $u$ a function of $H_i$, $v$ of $H_{i+1}$. There is no longer interaction. The full factor is $e^{2\beta}\exp(-\beta|u-v|^2)$. Define the four-dimensional Gaussian density
$$
 p_\tau(w)=(\beta/(\pi\tau))^2 e^{-\beta |w|^2/\tau}.
$$
For **each** such face insert a vector $z$ by replacing its factor by
$$
 e^{2\beta}(\pi/\beta)^2 p_s(z-u)p_{1-s}(v-z)\,dz,\quad 0<s<1.            \tag{3}
$$
Integrating gives the original factor with its constant. Equivalently given the Wilson field the vectors are independent normals with means $(1-s)u+s v$ and covariance $\sigma_s^2 I$, $\sigma_s^2=s(1-s)/(2\beta)$. This conditional sampling rule uses the full mixed law at the specified $t$. The entire vector $Z$ screens the sides, not any one of its coordinates.

Write $\rho_s$ for its marginal density, $f_s=E[X_t\mid Z]$ and $I(s)=\int f_s^2\rho_s$. Then
$$
 I_i\le I(s)\le I_{i+1},\qquad
 I'(s)=\frac{1}{2\beta}\int|\nabla f_s|^2\rho_s .                          \tag{4}
$$
The inequalities follow from the chain $H_i,Z,H_{i+1}$ with $X_t$ on the last side. To prove the identity integrate each side separately. Write $\rho_s=l_s r_s/C$ and $f_s=h_s/r_s$ where $l_s$ integrates the contact side, $r_s$ the other side, and $h_s$ the other side with the signed insertion. $C$ is the actual partition with the fixed constants in (3) absorbed and does not vary in $s$. The forward equation is $\partial_s l_s=\Delta l_s/(4\beta)$, while $r_s,h_s$ solve the backward equation with the opposite sign. Hence
$$
 \partial_s f_s=-(\Delta f_s+2\nabla\log r_s\cdot\nabla f_s)/(4\beta).
$$
Substitute in the derivative of $\int l_s r_s f_s^2/C$ and integrate the Laplacian of $l_s$ twice by parts. All except $2l_s r_s|\nabla f_s|^2/(4\beta C)$ cancels. On closed subintervals of $(0,1)$ the kernels have Gaussian tails with bounded centers at fixed volume. $|f_s|\le\|X_t\|_\infty$ and its derivatives used here are bounded by differentiating ratios with the common Gaussian factor canceled. This justifies the operations. In particular the sign is fixed by orienting $v$ toward the sources and boundary. The gradient in coordinate $e$ is $(2\beta/(1-s))\operatorname{Cov}(X_t,v_e\mid Z)$, formed before taking any norm.

## 3. The price of one-coordinate resampling

For each $i,s$ let
$$
 V_{i,s}=\sum_e E\operatorname{Var}(f_s(Z)\mid Z_{\ne e}),\quad
 B(t)=\sum_{i=0}^{L-1}\int_{.49}^{.51}\frac{V_{i,s}}{I(s)}\,ds .          \tag{5}
$$
One coordinate here is the four-vector for **one face**. All variances in (5) use the actual marginal of the augmented field, not a product approximation. Set the ratio to zero at $I(s)=0$. If $I_0=0$ the prediction already vanishes. Otherwise $I(s)>0$ on every passage.

At each fixed value of the other readings, the conditional density of this coordinate is a mixture of normals with variance $\sigma_s^2 I$ and means of norm at most one. The other readings change the mixing distribution but keep these properties by (3). A Poincaré constant for any such mixture is
$$
 C_s=\sigma_s^2+2\exp(1/(2\sigma_s^2)).
$$
Indeed for a single normal the bound is $\sigma_s^2$. For clarity, interpolate two standard normals by the averaging operator $T_u g(x)=E\,g(e^{-u}x+\sqrt{1-e^{-2u}}Y)$. Gaussian integration by parts gives $\partial_u E(T_u g)^2=-2 E|\nabla T_u g|^2$, while $\nabla T_u g=e^{-u} T_u\nabla g$. Integrate to infinity and scale. For means $a,b$ the difference of expectations is the integral along $a\to b$ of the expected gradient dotted with $b-a$. Square and use $|b-a|\le2$. At parameter $v$ the intermediate normal density is at most
$$
 e^{v(1-v)|a-b|^2/(2\sigma_s^2)}
    ((1-v)p_a+v p_b)
$$
by completing the square and weighted AM-GM. Average over independent draws of the means with factor one half, then add the within-normal variance. This proves the stated bound even at a very unlikely fixed history.

On the interval of (5), $2\beta C_s\le A_\beta$. Apply the conditional inequalities in their respective coordinates and add. By (4),
$$
 \partial_s\log I(s)\ge \frac{V_{i,s}}{A_\beta I(s)} .
$$
Integrate and telescope the log ratios between $I_i$ and $I_{i+1}$. Since $I_L\le E_t X_t^2$, this proves the first part of (2). The second follows by (1) with $n\eta\le1$ eventually.

The number of passages, rather than the area of an interface, is available in the exponent. A sufficient new estimate is that the average of $V_{i,s}/I(s)$ in (5), divided by $.02 L$ after summing and integrating, is at least $R^{-1/4}$ throughout the path when $I_0>0$. It suffices even on a fixed positive fraction of these passages and times $s$, with any fixed positive multiple. The constants in (2) give the following converse test without any such premise. At every $t$ for which $D_j(t)^2\ge R^{-p}$ for fixed $p>0$, the average is bounded by
$$
 \frac{A_\beta}{.02 L}\left((10+p)\log R+\log(C n^2)\right)
     =o(R^{-1/4}) .                                                        \tag{6}
$$
This uses the pointwise oscillation bound $|X_t|\le C nR^5$ at the fixed tuple. In particular a substantial signed response would force low one-coordinate variance at many consecutive distances in the sense of small average over the whole interval of passages, not necessarily in a single uninterrupted run.

One can avoid a premise about a particular score by taking the infimum of the ratio in (5) on all nonconstant square-integrable functions of the section invariant under the available vertex gauges. These gauges act on the split vectors by left and right multiplications at the arc ends. They are orthogonal, rotate both arc words the same way, and preserve the integration measure. With free vertices inside the ring, the score and its projected version transform as scalars. The ratio for the projected score is therefore at least that infimum. This would be a sufficient spectral estimate solely on the marginal law of the section. It has not been established. Summing the individual conditional inequalities proves the bound on $V_{i,s}$ from **above** by a gradient integral. It does not bound $V_{i,s}$ from below by the full variance.

A check using only support and positivity illustrates the deficit. For $J$ faces, conditional on the field the section is a product normal of mean norm at most $\sqrt J$ in dimension $4J$. The preceding proof for the entire vector gives cost $\sigma_s^2+2J\exp(J/(2\sigma_s^2))$ on the full variance. Here $J$ is of surface order. Applying this in (4) loses the gain from the number of passages. This calculation uses the correct joint law, but does not test its collective modes sharply.

### A linear bound on the whole time interval

One can retain all interpolation times, including $\mathcal T$, with a single explicit remainder and **no division by a small score**. On the actual section law define
$
 \mathcal A=\sum_e (I-P_e),\qquad P_e f=E[f\mid Z_{\ne e}],
 \qquad \tau=R^{1/4}/2,\quad \lambda=(2\tau A_\beta)^{-1}.
$
These operators and $f_s$ depend on $i,s,t$. In particular the redraw here is under the integrated posterior of a section vector. It is not an update of a latent link with the rest of the field held. The continuous-time operator $\exp(-\tau\mathcal A)$ redraws each coordinate at rate one. To see this, with $J$ coordinates expand $e^{-\tau J}\exp(\tau\sum_e P_e)$ in its norm-convergent series. Each term is an ordered random sequence of conditional projections. No commutation is required.

Write $T=.02 L$, and concatenate the selected subintervals by $x=.02 i+s-.49$, $s\in[.49,.51]$. Then
$
 \int_0^1 D_j(t)^2\,dt
 \le 4 C n R^{-2}
    +4\int_0^T\lambda e^{-\lambda x}
          \int_0^1\|\exp(-\tau\mathcal A) f_s\|_{2,\rho_s}^2\,dt\,dx .     \tag{7}
$
Indeed $\langle f_s,\mathcal A f_s\rangle=V_{i,s}$. Functional calculus and $1-e^{-u}\le u$ give
$
 I'(s)\ge\lambda \big(I(s)-\|\exp(-\tau\mathcal A) f_s\|^2\big).
$
At the joins $I$ has only upward jumps by (4). Multiply by $e^{-\lambda x}$, integrate with those jumps included and use $I_L\le E_t X_t^2$. Since $\lambda T/\log R\to\infty$, the terminal term costs at most $R^{-7}E_t X_t^2$ eventually. Now apply (1) and the flag comparison. Every law is at the indicated actual time. The measure on $x$ has mass below one. No factor of the number of faces or of the number of passages multiplies the remainder. Equation (7) moves the open estimate to the signed return of a **single section**, at $R^{1/4}/2$ redraws per face on average. The previous diffusive time of order $R^2/\log R$ referred to alternating entire radial layers on a different space. One cannot infer the size of either return from its time alone.

## 4. A separate obstruction for an elliptic estimate at fixed neighboring layers

A free *Wilson* layer with its neighbors fixed has a relevant difficulty that is different from (5). For the very same radial geometry, the Poincaré constant of the whole free layer in its product round metric need not be bounded uniformly in $\beta$. There is a test that extends to a gauge-invariant function of the full configuration with fixed data included. This example does not prove a lower bound on either head's response.

Take one layer of positive bases at radius $r$ in the free buffer, for instance $a+\lfloor R/25\rfloor$. Choose the prefix to miss it and its two neighbors. Hold all links off this layer, setting those based at radii $r-1,r+1$ to identity. Other held fields are immaterial to the normalized layer law. In both experiments of §1 the conditional density is $\exp(-\beta Q)/Z$ relative to product probability Haar, with $Q$ the sum of $|1-U_p|^2$ over faces meeting the layer. The tilt has no support there. Write $J=256r^3+64r\le320r^3$ for the number of free links. Then
$$
 E Q\le-\log Z/\beta\le 160 J\log(2\beta)/\beta.
$$
The first inequality is relative entropy against Haar. The second uses chord caps of radius $\beta^{-1/2}$ around one, each of Haar probability at least $8\beta^{-3/2}/(3\pi^3)$. Each affected face then costs at most $16/\beta$, with at most $6J$ faces.

On the middle of the positive direction-0 face let $W_x$ denote the outgoing normal link at $(r,x)$ for three-dimensional integer $x$ of radius at most $\lfloor r/2\rfloor$. For tangential neighbors $x,x+\hat i$ the intervening tangential link $V$ on layer $r$ has $|1-V|^2$ equal to the inward temporal plaquette deficit since the other three links are fixed to one. The outward deficit equals $|W_x-VW_{x+\hat i}|^2$. Consequently the sum of $|W_x-W_{x+\hat i}|^2$ over those tangential edges is at most $2Q$, with no repeated charge within either list.

Let $m=\lfloor10^{-4}\sqrt{\beta/\log(2\beta)}\rfloor$, eventually positive and much smaller than $r$. There are at least $(r/(2m))^3$ disjoint cubes of $m^3$ such vertices. Choose one by the smallest expected sum of squared edge differences, independently of the sampled field. In it that expectation is at most $2\cdot160\cdot320\cdot8\,m^3\log(2\beta)/\beta$. Let $W$ be the arithmetic mean of the $m^3$ quaternions there. The variance over vertices of a fixed array is bounded by $m^2/m^3$ times its sum of squared edge differences. This follows by the product variance inequality on the uniform discrete cube and telescoping along a line, or by successive coordinate averages. Thus $E(1-|W|^2)\le1/2$ for this choice.

The fixed identity neighbors allow independent constant rotations of the two sides in the **layer integral**. To check corners, give all vertices at radius $r$ with any coordinate $-r$ the outer rotation, and the others the inner rotation. All vertices at smaller radii take the inner one and larger radii the outer one. Every fixed link based at $r-1$ that ends on the surface arrives at a positive extremum with no negative extremum. Every fixed link from $r+1$ ending on the surface arrives at a negative extremum. Thus fixed links in any affected face remain identity. Change only the free links by these vertex rotations. All affected face traces and product Haar are preserved. In particular $W\mapsto g W h^{-1}$ for independent $g,h$. Fixed data farther away are not rotated by this change of variables.

For unit imaginary quaternions $a_*,b_*$ use
$$
 \Phi=a_*\cdot(W b_* W^\dagger),
$$
where the dagger means quaternion conjugation even when the mean has norm below one. This is the restriction of a gauge-invariant full-field test. Transport each normal link to two common endpoints via the fixed inward links and paths in the two fixed walls before averaging. Use the imaginary parts of two plaquette words on the respective far sides, transported to these endpoints, as $a_*,b_*$. The paths to these words can use fixed links only. Choose the additional fixed data so those words are the desired pure units, with connecting paths identity. For example use tangential squares in the planes at normal coordinates $r-2,r+2$ with a single nonidentity edge away from the chosen access path. Thus the axes are fixed while varying the free layer. At the displayed flat neighbors all transports to the two endpoints can be identity.

Averaging in the independent rotations gives $E\Phi=0$ and $E\Phi^2=E|W|^4/3\ge1/12$. Only $m^3$ free links appear, with derivative norm at most $2/m^3$ apiece. Hence
$$
 \frac{\operatorname{Var}\Phi}{E|\nabla\Phi|^2}\ge m^3/48 .
$$
Any vector field with weighted divergence adjoint equal to $\Phi$ has $L^2$ norm at least $m^{3/2}/24$ by testing against $\Phi$. At each finite cutoff the strict weakened estimates persist on a positive-measure neighborhood by continuity. This gives no lower probability at the required exceptional scale.

Moreover at the exact flat neighbors the test has zero pairing with a force that is invariant under either one of the two side rotations. In particular a derivative of faces involving a fixed adjacent link on just one side is invariant under the opposite rotation. The link and its endpoints there are unchanged even when its value is varied. The score of §1 is constant given the full complement of this layer. Thus a scalar lower test for the inverse operator on **all** functions does not transfer to the one-sided force. A symmetry reduction can matter. The lower bound is also far below the power scale needed to disprove the collective test in §3, which concerns a different law.

## 5. Records and remaining scope

At a fixed exterior history the section calculation continues to hold if the added likelihood is entirely on the far side of each passage, with the correct normalized conditional law at that history and a new global center at that start. In particular, if all disclosed raw bases really have distance at least $R+1$ from **every** origin and the observations involve only those links and independent noise, the ring stays free. The radial layers above end strictly before that radius. An unanchored vertex rotation must preserve all fixed links and all likelihood factors in the relevant conditional experiment. The independent rotations in §4 need the stated identity neighbors and do not hold for arbitrary pinned tangents. I have not identified the full LF274 trial likelihood with this experiment. The [same-trial report](WilsonCurrentsThroughOneJointSeparatingLayer4D.md#L19) calls for a particular ordering and includes other data. No unverified layer correction or comparison of history laws is used.

The missing part of (2) is a uniform $O(n)$ estimate on $\int_{\mathcal T}D_j(t)^2\,dt$, with constants small enough for the angle route if it is used. The collective lower test for (5) would more than suffice. An estimate off ordinary exterior mass $C_{n,h,\delta}e^{-\gamma R}$ needs $\gamma$ fixed before tuple and separation and a common event for the required signs and radii. The individual-coordinate inequality, the fixed-wall obstruction and the Gaussian integral do not give that event or bound. No statement about a continuum limit or new Lean root follows.
