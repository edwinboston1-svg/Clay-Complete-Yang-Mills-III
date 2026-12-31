# Bare Wilson redraws, spherical caps and curvature after the update

27 December 2026. Paper proof. The [equilibrium comparison](ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md) at `34af929792045badd73e408e0a35fc22c7490bbe` specifies the F112/F123 law, both signs, exact contact and ordinary prefix. Its equations are cited with prefix E. The estimates here use those same full-trace kernels. Section 2 gives a direct no-tail coupling without a cap theorem. Section 4 keeps the change of all six based faces in the same coupling.

## 1. Audit of the cap inequality

Take $P=p_A$, $Q=p_B$ relative to probability Haar on the unit three-sphere, with $p_A(q)=e^{2A\cdot q-\Psi(A)}$. For this section write $r=|A|>0$, $s_B=|B|>0$, $u=A/r$, $v=B/s_B$, $\Delta=|A-B|$. Let $K=\{q:u\cdot q\ge c\}$, $0<c<1$, and assume $\inf_K v\cdot q\ge d_{\min}>0$. Put $\rho=2+2s_B d_{\min}$.

The geodesic ball has radius less than $\pi/2$, with convex smooth boundary, and the unit three-sphere has Ricci tensor $2g$. The Hessian on the sphere of $-2B\cdot q$ is $2(B\cdot q)g$, by restricting to unit speed great circles. The normalized restriction $Q_K$ therefore satisfies the curvature bound $\mathrm{RCD}(\rho,\infty)$ in intrinsic distance by [B.-X. Han, Corollary 2.5, pp. 5–6](https://arxiv.org/pdf/1709.10143#page=5). The density normalizer adds a constant to the potential. Along the entropy-convex Wasserstein geodesic from $Q_K$ to $P_K$, nonnegative entropy is at most $tD(P_K\Vert Q_K)-\rho t(1-t) W_{2,\rm int}^2/2$. Divide by $t>0$ and let $t\downarrow0$. This proves the cap transport estimate with constant $2/\rho$.

Couple the two restricted laws on mass $m=\min(P(K),Q(K))$, then couple the remaining subprobabilities arbitrarily. Chord distance is at most intrinsic distance on the cap and at most two everywhere. By partitioning relative entropy on $K,K^c$, one has $mD(P_K\Vert Q_K)\le P(K)D(P_K\Vert Q_K)\le D(P\Vert Q)$. Hence
$$
 W_{2,\rm chord}^2(P,Q)\le \frac2\rho D(P\Vert Q)+4\max(P(K^c),Q(K^c)).   \tag{1}
$$
The reference curvature is that of $Q_K$. For the reverse entropy use the corresponding curvature of $P_K$.

Let $H=\sum_{j=1}^6|q_0S_j-q_0S'_j|^2$ use the common evaluation link of (E4), and suppose that in the ordinary field $6-\sum_j d_j\ge s>0$, so $r\ge\beta s$. Then $\Delta^2\le6\beta^2 H$. If $\Delta>r/5$, the diameter gives $W_2^2\le4\le600H/s^2$. Otherwise $s_B\ge4r/5$ and $\angle(u,v)\le\arcsin(1/5)<\pi/12$ by the distance from $A$ to the ray of $B$. With $c=1/2$ use $d_{\min}=\cos(5\pi/12)$. Outside the cap the angle to either axis is at least $\pi/4$.

For a row with parameter length $b$, $Z=1-X$ for axial coordinate $X$ has density proportional to $z^{1/2}e^{-2bz}\sqrt{2-z}\,\mathbf1_{(0,2)}$. It is stochastically dominated by the gamma law of shape $3/2$ and rate $2b$, since the extra factor decreases. Thus $E e^{bZ}\le2^{3/2}$, $EZ\le3/(4b)$. By (1) and (E3),
$$
 W_2^2\le \frac{15H}{2\cos(5\pi/12)s^2}
  +8\sqrt2\exp[-4(1-1/\sqrt2)\beta s/5].                                \tag{2}
$$
These are the proposed constants. Summing the upper tail term over $J\asymp R^3$ rows would require $4(1-1/\sqrt2)c_1 s/5>3$ even for strict power decay of that price. The following avoids the tail completely.

## 2. A direct coupling on the entire sphere

Set $t=2r$, and let $\Theta_t$ be the quantile at a common uniform random variable of the density
$$
 f_t(\theta)=Z_t^{-1}\sin^2\theta\,e^{t\cos\theta},\qquad 0<\theta<\pi .
$$
The angular speed at quantile location $\theta$ has magnitude
$$
 v_t(\theta)=\frac{\int_0^\theta(\cos x-m_t)f_t(x)dx}{f_t(\theta)}
  =\frac{\int_\theta^\pi(m_t-\cos x)f_t(x)dx}{f_t(\theta)},\qquad
 m_t=E\cos\Theta_t.                                                       \tag{3}
$$
Indeed differentiate the distribution function at a fixed quantile. The numerator is nonnegative by monotonicity. All quantiles in the open unit interval are smooth in $t$ by strict positivity.

**Speed bound.** For $t>0$,
$$
 t^2 E v_t(\Theta_t)^2\le24,\qquad
 t^2 E v_t(\Theta_t)^2\le 400/t\quad(t\ge1).                           \tag{4}
$$
For $\theta\le\pi/2$ set $z=1-\cos\theta$. If $tz\le1$, use the first integral, $1-m_t\le3/(2t)$ from the gamma comparison, and
$\int_0^\theta \sin^2 x\,dx\le(\theta/2)\sin^2\theta$ by $\theta\le\tan\theta$. This gives $tv_t\le3e\theta/4\le 4$ and also $tv_t\le 4\sin\theta$, using $\theta/\sin\theta\le\pi/2$. If $tz\ge1$, use the second integral and $m_t-\cos x\le1-\cos x$. Changing variables to $w=1-\cos x$ gives
$$
 tv_t\le
 \frac{t\int_z^2 w^{3/2}\sqrt{2-w}\,e^{-t(w-z)}dw}{z(2-z)}
 \le \sqrt{\frac z{2-z}}\int_0^\infty (1+h)^{3/2}e^{-h}dh
 \le \tfrac72\sin\theta .
$$
Indeed $(1+h)^{3/2}\le(1+h)(1+h/2)$ and $2-z\ge1$. Thus this hemisphere costs at most $16$, also at most $48/t$ by $\sin^2\theta\le2z$.

On the other hemisphere $\sin x\le\sin\theta$ for $x\ge\theta$. Integrating a single $\sin x$ against $e^{t\cos x}$ in (3) gives $tv_t\le2/\sin\theta$. Thus this contribution is at most
$$
 \frac4{Z_t}\int_{\pi/2}^{\pi}e^{t\cos x}dx\le8,
$$
since $Z_t\ge\pi/4$ by symmetry and Jensen. For $t\ge1$ it is also bounded by $4 e^{1/2} b_0^{-1}(1+t)^{3/2}e^{-t}$ with $b_0=8/(3\pi^3)$, using the chord cap of radius $(1+t)^{-1/2}$ as in (E11). Since $t(1+t)^{3/2} e^{-t}\le2$ for $t\ge1$ (differentiate), this and $48/t$ suffice for (4).

**Simultaneous coupling.** Take a common uniform imaginary unit $n$ on the two-sphere independent of the quantile. Put $X=\cos\Theta_{2r}+n\sin\Theta_{2r}$ and $Y=\cos\Theta_{2s_B}+n\sin\Theta_{2s_B}$. Draw
$$
 q_{\rm new}=Xu,\qquad v_{\rm new}=Yv.
$$
The rows are correct by polar Haar disintegration and right multiplication. At zero length use any fixed axis $u$ or $v$. For $\tau=E\cos(\Theta_{2r}-\Theta_{2s_B})$, averaging over $n$ gives $E\bar X Y=\tau$, a real quaternion. Therefore
$$
 E|q_{\rm new}-v_{\rm new}|^2
 =2(1-\tau)+\tau |u-v|^2,\qquad
 2(1-\tau)\le \|\Theta_{2r}-\Theta_{2s_B}\|_2^2.                            \tag{5}
$$
By Minkowski and (4), for positive lengths the rightmost term is at most
$24\log^2(s_B/r)$. When $\Delta\ge r/3$ use the diameter. Otherwise $x=s_B/r>2/3$, $|\log x|\le 3\log(3/2)|1-x|$ by integration, and
$\Delta^2/r^2=(1-x)^2+x|u-v|^2$. Since $24(3\log(3/2))^2<36$, the coupling satisfies
$$
 \boxed{\quad E|q_{\rm new}-v_{\rm new}|^2\le36\Delta^2/r^2
       \le216H/s^2\quad(r\ge\beta s>0).\quad}                               \tag{6}
$$
This includes $B=0$ by the diameter case. There is no cap failure term.

**Large staples.** For $r,s_B\ge1/2$ the second bound of (4) instead gives
$$
 2(1-\tau)\le 800(1/\sqrt r-1/\sqrt{s_B})^2
   =\frac{800(1-x)^2}{s_B(1+\sqrt x)^2}.                                 \tag{7}
$$
For $r>1$ and $s_B<\sqrt r$, pay the diameter with coefficient $4/(1-1/\sqrt r)^2$ on $\Delta^2/r^2$. Otherwise $|u-v|^2\le4(\Delta^2/r^2)/(1+x)^2$, by maximizing the ratio over the angle. Thus a second coefficient in place of 36 in (6) is
$$
 \max\{4/(1-1/\sqrt r)^2,\ 4+800/\sqrt r\}.
$$
The limiting uniform coefficient 4 is sharp for arbitrary bare parameters. Take opposite axes, $r\to\infty$, $s_B=\sqrt r$. The two mean vectors approach opposite unit vectors by the gamma bound and Jensen bounds every coupling below by their squared separation, while $\Delta^2/r^2\to1$. This concerns a comparison of kernels. It makes no statement about the prevalence of those environments.

When $\Delta\le\alpha r$ with $0\le\alpha<1$, (5) and (7) give the much smaller coefficient
$$
 \max\left\{\frac1{1-\alpha},
     \frac{800}{(1-\alpha)r(1+\sqrt{1-\alpha})^2}\right\}                  \tag{8}
$$
as soon as $(1-\alpha)r\ge1/2$. At clean ordinary length $r=(6-o(1))\beta$ and $\alpha=o(1)$ the cost is at most $(1+o(1))H/6$. In particular if just one staple changes, the coefficient on its squared change is $(1+o(1))/36$ by using $\Delta$ directly. A sum of six coherent changes does not in general earn that factor.

## 3. What the transport price buys at a contact

For a single edge of (E5) the two input environments are drawn at the same past. Use the conditional quantile coupling, with independent auxiliary draws between edges when a conditionally independent color batch is used. The second environment can be under either growing sign at the maximizing outer assignment. No face of a contact edge occurs in $S$, and the specified exterior $G^\pm$ cuts read none of these links. Thus at fixed retained exterior the construction is exact. With more general masks or measurements depending on the current edge the row may cease to be bare, as in §3 of the equilibrium comparison. Invariance of a charge alone does not restore the spherical density.

Let $H_i$ be the sum of squared staple discrepancies in common coordinates after any admissible orbit coupling. If $r\ge2$, (6) gives $E[|q_{\rm new}-v_{\rm new}|^2\mid U,V]\le6 w(A)^2 H_i$ with $w$ of (E4). A small-length supplement is useful because the polar axes can turn rapidly near the origin.

For $1/2\le r<2$ use (6), giving at most $864\beta^2 H_i=96w(A)^2 H_i$. For $r<1/2$ the entire sphere with reference $p_A$ has Ricci plus potential Hessian at least $(2-2r)g\ge g$. By the same entropy-convexity argument on the sphere,
$$
 W_2^2\le 2D(p_B\Vert p_A)\le\Delta^2\le 6\beta^2 H_i.
$$
Here the reversal is local to this transport estimate. The chain rule for the contact KL retains its ordinary-first orientation. Optimal chord couplings can be chosen measurably by minimizing a continuous function on compact probability spaces with prescribed marginals. Concretely the feasible graph is closed and the minimal cost is continuous by gluing couplings and continuity of $W_2$ on compact spaces. Nested closed balls of shrinking diameter meeting the optimal fiber, chosen from finite covers, give a Borel selector. Thus the conditional squared distance can always be bounded by $96 w(A)^2 H_i$.

On the common ordinary exterior event of (E8), Hölder gives
$$
 \sum_i E|q_{\rm new,i}-v_{\rm new,i}|^2
 \le 96 J \big[(1-d_0)^{-2p}+(3\beta)^{2p}\eta_R\big]^{1/p}
          \big(\mathcal A_y H_i^{p'}\big)^{1/p'},\qquad p'=p/(p-1).       \tag{9}
$$
Expectations here run over the ordinary prefixes, conditional coupled completions and new draws. The prefixes for the next summand are again drawn from their ordinary law. Equation (9) bounds summed local transport, not the cost of one sequential coupling with two different random prefixes. With $\kappa$ of (E9) and $p=\kappa\beta/(4\log(3\beta))$, the bracket to power $1/p$ is eventually bounded. The desired discrepancy norm $O(1/(\beta J))$ would then give $O(1/\beta)$ for (9). No estimate in this direction can by itself recover an upper bound on KL from a small Wasserstein distance.

## 4. What happens to the six based plaquettes

This calculation applies to the actual **old** pair of fields at a redraw, expressed in fixed common frames. Use the polar coupling (5) rather than the small-length supplement. Let $P_j=q S_j$, $Q_j=v_{\rm old} S'_j$ be the incident plaquettes before the update. Write their means as $\alpha p$, $\zeta p'$ with unit $p,p'$ and $\alpha=r/(6\beta)$, $\zeta=s_B/(6\beta)$. In fact $p=q\bar u$, $p'=v_{\rm old}\bar v$ for positive lengths. After the update they are $X\bar p P_j$ and $Y\bar p' Q_j$. Put
$$
 R_j=P_j-\alpha p,\quad R'_j=Q_j-\zeta p',\quad
 D=|p-p'|,\quad Z=\sum_j|R_j-R'_j|^2,\quad
 H_{\rm old}=\sum_j|P_j-Q_j|^2.
$$
The sums of the centered vectors vanish. Therefore, writing $H_{\rm align}=\sum_j|\bar p P_j-\bar p' Q_j|^2$,
$$
\begin{aligned}
 H_{\rm old}&=Z+6(\alpha-\zeta)^2+6\alpha\zeta D^2,\\
 H_{\rm align}&\le6(\alpha-\zeta)^2+
               \big(\sqrt Z+\sqrt{6(1-\alpha^2)}D\big)^2,\\
 E[H_{\rm new}\mid U,V]&=12(1-\tau)+\tau H_{\rm align}.                 \tag{10}
\end{aligned}
$$
The middle line uses $\sum|R_j|^2=6(1-\alpha^2)$ and triangle in the six-vector norm with the first residual rotated to the second frame. The last identity follows as in (5) for each pair. It retains the same shared quantile and color axis throughout the six incident faces.

If $\alpha,\zeta\ge 9/10$, then by $2ab\le4a^2+b^2/4$ the cross term in the middle line is at most $24(1-\alpha^2) Z + D^2/4$ (take $a=\sqrt{6(1-\alpha^2)Z}$, $b=D$). Since $6\alpha\zeta-6(1-\alpha^2)-1/4\ge3$, and (7) bounds the radial error,
$$
 E[H_{\rm new}\mid U,V]\le
 H_{\rm old}-3D^2+24(1-\alpha^2) Z+\frac{400}{\beta}(\alpha-\zeta)^2 .    \tag{11}
$$
Indeed $12(1-\tau)\le 6\cdot800(1/\sqrt{6\beta\alpha}-1/\sqrt{6\beta\zeta})^2\le400(\alpha-\zeta)^2/\beta$ by the mean-value theorem. Formula (11) uses a second length condition for the change in the six faces, whereas (6) only uses the first length. For batch experiments the mean fractions violating the two length tests tend to zero by (E8) and (E16). This alone does not pay a summed absolute error at fixed price.

**Failure of strict local contraction even for clean Wilson stars.** At the first contact edge take both old links equal to one. Choose $z=\exp(i\theta)$ in a quaternion circle with $0<\theta<1/4$. In one field prescribe incident products $(z,\bar z,1,1,1,1)$, in the other $(1,1,z,\bar z,1,1)$. The eighteen surrounding links are distinct. Realize these assignments by prescribing one link or its inverse in each staple and leaving the other two equal to one. They lie inside the free ring, independently of the source or exterior. Both length fractions are $(2+4\cos\theta)/6>9/10$ and all neighboring plaquettes in a unit background are as clean as desired as $\theta\to0$. These are admissible local assignments in the actual finite positive Wilson densities, for either head or sign. At a retained exterior the specified outer cut also leaves the star free.

The two fresh rows are identical. More strongly, $\sum_j P_j\bar Q_j=2+4\cos\theta>0$ is real, even after conjugating the second star by any single rotation. For arbitrary unit new values $x,y$,
$$
 \sum_j|xP_j-yQ_j|^2=12-2(2+4\cos\theta)\operatorname{Re}(x\bar y)
                         \ \ge\ H_{\rm old}>0 .
$$
Equal fresh draws attain equality. No choice of conditional coupling yields a strict multiplicative contraction of the whole based-face cost at every clean pair. For each proposed factor below one the violation persists on product neighborhoods of positive mass by compact minimization and continuity. This does not force such pairs under an optimized joining of the two equilibrium fields, nor rule out a loss estimate integrated over other updates. It explains why the negative term in (11) needs a coercivity argument relating the changing directions to the residuals.

Also a based plaquette rotated to another starting vertex uses a field-dependent conjugation. The six costs in (10) are all based at the current edge tail. To telescope a global discrepancy through other updates one must transport the two frames and account for their relative transport. One cannot charge each face as if it retained this base throughout a sweep.

## 5. The Fisher path with the requested signs

Use the entire ball through $b$ in (E1), with $C$ its contact at radius $a$. Use the ordinary ball law $\nu_*=\nu_{y_*}$ at the sign-specific maximizer and the fixed contact reference $\mu=\nu_*^C$. Let $B_y$ be the part of the log Wilson weight of faces crossing $b$, as a function of the filling. Set
$$
 D_y=B_y-B_{y_*},\quad
 d\nu_t=\frac{e^{(1-t)S+tD_y}}{Z_t^{\rm path}}d\nu_*,
 \quad Z_t^{\rm path}=\nu_*e^{(1-t)S+tD_y},\quad
 A_{\rm path}=D_y-S .                                                   \tag{12}
$$
Here $t$ is a path parameter, distinct from the radial variable in §2. The subtraction uses the maximizing boundary in the second term. Exterior-only log weights can be dropped. $Z_0^{\rm path}=z_1(y_*)$ and $Z_1^{\rm path}=D_0(y)/D_0(y_*)$ in the notation of (E1)–(E2). Therefore $g_t=d\nu_t^C/d\mu$ has endpoints $T,f_y$ respectively. Intermediates interpolate actions and need not be Wilson laws at a single exterior. The identity holds for each fixed head, exterior and sign separately. At an exterior cut the endpoint can be studied on its own filling even if $y_*$ is outside the retained event. No cut has been inserted into the definition of the maximizer.

Given $C$, the inside and outside factor even along (12). In particular
$$
 g_t(C)=
 \frac{E_*[e^{(1-t)S}\mid C]E_*[e^{tD_y}\mid C]}{Z_t^{\rm path}} .
$$
Set $M_t=E_{\nu_t}[D_y-S\mid C]$ and $\lambda_t=\nu_t^C$. Finite compactness and positivity permit differentiation at fixed cutoff. The score is $M_t-\lambda_t M_t$. The square-root density in $L^2(\mu)$ has unit norm and speed $\sqrt{\operatorname{Var}_{\lambda_t}M_t}/2$. Its spherical distance between endpoints cannot exceed the integrated speed (differentiate the angle to the initial vector, or subdivide the curve). Thus, with
$$
 \mathcal L=\int_0^1\sqrt{\operatorname{Var}_{\lambda_t}M_t}\,dt,\quad
 H_y=\int\sqrt{Tf_y}\,d\mu,\quad o_y=\int\min(T,f_y)d\mu,\quad
 r_y=z_1(y)/z_1(y_*),
$$
for $\mathcal L<\pi$ one gets
$$
 H_y\ge\cos(\mathcal L/2),\qquad o_y\ge H_y^2/2,\qquad
 r_y=\mu(Tf_y)\ge H_y^2.                                                \tag{13}
$$
For the overlap use $H_y^2\le o_y(2-o_y)$ by Cauchy. This distinguishes the two quantities as in C51D01 lines 359–379. A fixed margin $\mathcal L\le\pi-\varepsilon$ off ordinary $y$-mass $p$ for each sign suffices for the partition at $R$ with price $\log2-2\log\sin(\varepsilon/2)$ off mass $4p$ simultaneously. The price has no extra factor two for the overlap.

## 6. Full score costs volume in variance, even at every fixed contact

For $\lambda=32R/c_h$, $Y=\epsilon\sum_v E_h(v)$ in the filled box of (E1), $S=\lambda Y$ plus a constant. For either sign and either head, every $y$, every contact value $c$, every $0\le t\le1/2$ and every sufficiently late physical level,
$$
 \operatorname{Var}_{\nu_t}(D_y-S\mid C=c)\ \ge\ c_0 d/100,\qquad
 c_0=\frac1{16(64e)^2},\quad d=(\lfloor R/2\rfloor+1)^4.                 \tag{14}
$$
This holds for the explicit conditional kernel, not just for almost all values. Here is the proof.

Work in translated coordinates. Along one quaternion circle assign link angles $\theta_0=0$, $\theta_1=-(-1)^{x_0}\pi/4$, $\theta_l=-\epsilon(-1)^{x_0}\pi x_k/2$, others zero on the enlarged cube of source links. The electric, present and transported angles at every source base are $(-1)^{x_0}(\pi/2)(1,-\epsilon,\epsilon)$ by taking differences, also when $k=1$. Hence $Y=16d$. On caps of chord radius $1/R$ about these assignments on the at most $12d$ distinct links one has $Y\ge(16-144/R)d$ by telescoping the words of lengths 4, 4 and 6 in (E1). Indeed the error is at most $8(2\cdot4+4+6)/R$ per term. Under the base with $tD_y$ and **without** the source, fixing $c$ and even all links outside this set, these caps have joint mass at least
$$
 (b_0R^{-3}e^{-24\beta})^{12d}.
$$
The six faces at a link have total log oscillation at most $24\beta$, the boundary interpolation is remote, and Haar gives the stated cap factor. One may integrate one conditional bound at a time. This also checks the partition normalization in this application of the earlier maximizing-field argument.

Comparing with the restricted denominator in the tilt gives
$$
 \nu_t(16d-Y>d/4\mid C=c)
 \le\exp\left[-(1/4-144/R)(1-t)\lambda d
        +12d(24\beta+3\log R+\log(1/b_0))\right]\le1/2                     \tag{15}
$$
eventually, since $\lambda/\beta\to\infty$. This uses the simultaneous source on the whole core. It is uniform in $c,y$ with no interchange of limits.

Select all positive $l$-links at bases in the core with $x_0,x_k\ge1$. There are $(L-1)^2 L^2\ge d/2$. Each enters exactly four magnetic terms (two neighboring $kl$ faces, each in one present and one transported term). It never occurs in the electric face nor in a transporter since $l=2$ or $3$ and the electric indices are $0,1$. The total $Y$ is a sum of $2d$ signed terms, each at most 8. The four terms through such an edge $e$ are a linear functional $b_e\cdot U_e$, $|b_e|\le32$, since multiplication and inversion are real linear in a single quaternion occurrence. Each individual term has two $l$-edges. Hence
$$
 \sum_{e\ {\rm selected}}(32-b_e\cdot U_e)\le 2(16d-Y).
$$
On the good event of (15) at most $d/32$ selected edges have $|b_e|<16$. The expected number with $|b_e|\ge16$ at fixed contact is thus at least $15d/64$.

Split the selected links by the parity of the sum of their base coordinates. Within either class no face or individual signed summand uses two selected links, so given all other links that class is independent with row parameters in the exponent
$$
 h_e=2\beta\sum_j a_j+(1-t)\lambda b_e,\qquad |h_e|\le12\beta+32\lambda.
$$
All coefficients $b_e$ in this class are then fixed. The conditional variance of $D_y-S$ is the sum of the variances of $\lambda b_e\cdot U_e$. This uses the **altered** source kernels, even though the earlier contact calculation used bare ones.

For density proportional to $e^{h\cdot q}$ the least covariance eigenvalue is the axial one by (E3), bounded below by $c_0/(1+|h|)^2$ by the two axial intervals preceding (E14). Thus at $\lambda\ge\beta\ge1$ every large coefficient pays at least $c_0(16/45)^2$. Apply total variance at fixed $c$ to each parity, then average the two lower bounds. Since $(15/128)(16/45)^2>1/100$, this proves (14). The argument is uniform also under holding additional links outside the source star region. It uses neither a claim about all tilted cuts nor a mixing limit.

In particular the full Fisher length is at least $\sqrt{c_0d}/20$ and cannot pay the sub-$\pi$ test. For comparison it is at most $O_{h,\delta}(R^2\log R)$ by the following argument. Under $\nu_y$ the reverse path at $w=1-t$ is the normalized exponential of $w(S-D_y)$. Its log partition $F(w)$ satisfies
$$
 \int_0^1 w F''(w)\,dw=F'(1)-F(1)=D(\nu_{t=0}\Vert\nu_{t=1}).
$$
Here $\nu_{t=1}$ is the ordinary law at $y$, and $\nu_{t=0}$ is tilted at $y_*$. Comparing the maximum exponent with the cap denominator as above bounds the right side by
$$
 144\lambda d/R+12d(24\beta+3\log R+\log(1/b_0))+\operatorname{osc}D_y .
$$
There are at most $5000 R^3$ crossing faces, each contributing at most $8\beta$ to this oscillation. Cauchy with $\int_{R^{-6}}^1dw/w=6\log R$ bounds the length there. On the omitted interval use $\sqrt{F''}\le32\lambda d+\operatorname{osc}D_y$. This upper estimate is also valid for the projected length, but is far too large.

In contrast the required integrand squared is
$$
 \operatorname{Var}_{\nu_t} A_{\rm path}-
 E_{\nu_t}\operatorname{Var}_{\nu_t}(A_{\rm path}\mid C).
$$
The lower bound (14) is on the **subtracted** part. It does not show even a positive lower bound on the remainder.

## 7. Direct projected score without the extensive subtraction

Let the observations be the contact links in the deterministic order of (E5). At the prefix $\omega$ under **the same** $\nu_t$ use
$$
 m=E_t[A_{\rm path}\mid\omega],\quad p_i(q)=E_t[p_A(q)\mid\omega],\quad
 J_i(q)=E_t[(D_y-S-m)p_A(q)\mid\omega].
$$
The path score has no occurrence of the current contact link. Therefore the exact update of its conditional mean is $J_i(q)/p_i(q)$ by Bayes' formula. Martingale orthogonality gives
$$
 \operatorname{Var}_{\lambda_t}M_t
   =\sum_i E_t\int J_i(q)^2/p_i(q)\,dq .                                 \tag{16}
$$
This is a sum of squares **after** taking the signed covariance. The row law is bare for every $t$, since the interpolation changes only remote terms. For an initial forest of reveals all the terms vanish by gauge invariance, as do rows joining two previously separate tree components, because both the joint law and $A_{\rm path}$ are invariant.

For a finite test replace only $p_A(q)$ inside $J_i$ and $p_i$ by the polynomial in (E17) with $\xi=12$. Write the results as $\widehat J_i,\widehat p_i$ and retain the exact prefix distribution and mean. Reweighting the posterior as after (E18) gives
$$
 \left|\frac{J_i}{p_i}-\frac{\widehat J_i}{\widehat p_i}\right|
 \le(32\lambda d+40000\beta R^3)\frac{R^{-12}}{1-R^{-12}} .
$$
Consequently in (16) use $\int p_i(\widehat J_i/\widehat p_i)^2$ instead. The integrated square-root price changes by at most $\sqrt J$ times the displayed error by the triangle inequality in the direct sum, uniformly in $y$ and both signs. This is $O_{h,\delta}(R^{-11/2})$ on the physical schedule. A fixed sub-$\pi$ margin for these low-degree signed posterior integrals off ordinary mass $C_{h,\delta}e^{-\gamma R}$ would therefore suffice in (13). It has not been proved. Replacing the covariance by a bound on full $A_{\rm path}$ loses the bulk cancellation just quantified in (14)–(15).

For comparison a core-only tilt at a held contact has no direct Fisher effect on the observed link at a forest step, even though its conditional variance can satisfy (14). The closing-edge terms of (16), or a sufficiently correlated coupling for (E10), are still needed for the partition bound. The signed site has a different numerator with the ordinary field $\psi_h(z)$, and requires the separate estimate (E19). For the wider downstream hypotheses and source pins see §9 of the equilibrium comparison. No continuum assumption is used.

### Independent checks

* At equal nonzero lengths the radial quantiles coincide, so the polar coupling is right multiplication by the two target axes on the same sample. In (5) its cost is exactly the squared axis chord. At identical parameters it vanishes.
* At $B=0$ the polar angle is Haar, and (6) holds by diameter without an axis convention affecting either marginal.
* The direction in the cap entropy is $D(p_A\Vert p_B)$. The small-reference argument after (8) uses $D(p_B\Vert p_A)$ only to exhibit a local transport coupling.
* The site and partition identities use the sign in (E1), where $d_p$ is the half-trace deficit. The source has one positive and one negative magnetic contribution per base. The face-deficit cost under `joint_moment` is twice $d_p$.
* For histories or restrictions entering the contact star, recompute the conditional likelihood and normalizer of §3 of the equilibrium comparison. The present argument uses a free contact star at prescribed exterior and contact prefix. It gives no unconditional guarantee for arbitrary adaptive pins.
