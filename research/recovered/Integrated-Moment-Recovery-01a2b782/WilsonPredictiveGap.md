# A Poincaré bound with the known staples held fixed

27 December 2026 · ordinary SU(2) Wilson square closures · paper proof

The step is the suggested score estimate for the **actual predictive law**, [Closing](originals/III-WilsonClosingMoments.md) (C), (42)–(44), (54)–(56). It is independent of the higher-degree recursion in [D](WilsonSeparatedContacts.md). The price below is smaller than the full $e^{24\beta}/3$ density comparison of C §6.2. It still grows and does not prove (60). I also give a sharp obstruction **for the class of mixtures with this support information**. That obstruction does not assert that Wilson prefixes realize a two-point prior.

## 1. Estimate at an incoming history

Use the actual order in [S §8.2](originals/III-WilsonSignedShell.md), also allowing C §5's postponed squares. Fix the prefix before row $i$ and use probability Haar $du$ on the round $S^3$. The fresh variable $u$ is the oriented closing square, an isometry of the fresh link. At this prefix let $k$ be the number of incident faces whose other three links are known, $m=6-k$, and $b$ the sum of the $k$ **unit** known staple poles transformed into this coordinate. Write $c=|b|$. Always $k\ge 1$. If $k=1$, $c=1$. We allow complete cancellation for higher $k$.

Write $\nu_x(du)=e^{2\beta x\cdot u}du/Z_x$ for the link law at fixed completion, where $x=A/\beta$. The actual predictive law is $\nu=p_i\,du=\int\nu_x\,\mu(dx)$, the image mixture of C (42). In particular the measure $\mu$ includes $Z_x$ in the hidden marginal. Its support is in $|x-b|\le m$, $|x|\le6$. Define
$$
 \Phi(c,m)=
 \begin{cases}
 0 & m=0,\\
 \sqrt{m^2-c^2} & m>0,\ 0\le c\le m/\sqrt2,\\
 m^2/(2c)&m>0,\ c\ge m/\sqrt2 .
 \end{cases}
$$
The two nonzero branches agree at their common endpoint. For every smooth real $f$ and every prefix with this conditional law,
$$
 \operatorname{Var}_{\nu} f
 \le K_i\int|\nabla f|^2\,d\nu,\qquad
 K_i=C[1+\beta^2 m^2 (1+\beta)^{3/2}e^{2\beta\Phi(c,m)}].             \tag{G1}
$$
All constants are numerical. No upper or lower probability of that prefix is required. In particular $2\Phi\le4\sqrt6$ for every row, since $k=1$ gives $2\sqrt{25-1}$ and $k\ge2$ gives $2\Phi\le8$. A constant mixture parameter gives a numerical bound.

For the positive fraction of postponed rows in C §5 with four known unit poles each within $1/8$ of the identity, $m=2$ and $c\ge4(1-1/128)=127/32$. Thus $2\Phi\le128/127$. These are exactly the prefixes for which C exhibits extremely small predictive density on the opposite cap. The bound holds there without removing that cap. This statement makes no simultaneous probability assertion across the rows. On the two-loop schedule with slope $11/(6\pi^2)$, the exponents of $r$ in these upper bounds are, up to $o(1)$,
$$
 \frac{22\sqrt6}{3\pi^2}\quad\hbox{on all rows},\qquad
 \frac{704}{381\pi^2}\quad\hbox{on the stated four-pole rows}.
$$
They are about 1.82 and 0.187. The full density ratio costs about 4.46.

## 2. Proof

First each individual $\nu_x$ has a numerical Poincaré constant independent of its field. Use polar angle $\theta$ about $x$ (any pole when $x=0$) and uniform direction on $S^2$. The angle density $w$ is proportional to $\sin^2\theta\,e^{2\beta |x|\cos\theta}$ and is unimodal. The sign of its derivative on $(0,\pi)$ equals the sign of $\cos\theta-\beta |x|\sin^2\theta$, decreasing through zero on the first half, then negative. If $a$ is the mode of $w$, for $\theta\ge a$,
$$
 |g(\theta)-g(a)|^2 w(\theta)
 \le (\theta-a)\int_a^\theta |g'(v)|^2 w(v)\,dv .
$$
Reverse the limits on the other side. Integrating gives the angle variance bound with constant $\pi^2$. Apply it to the direction average, differentiating under this fixed average. The direction variance uses the round $S^2$ inequality with constant $1/2$ (for example expand in spherical harmonics with eigenvalues $\ell(\ell+1)$). Its energy is bounded by the angular part of the full energy, which has the additional factor $1/\sin^2\theta$. Thus a common constant $C_0=\pi^2$ suffices.

For two possible hidden fields $x,y$ put $z=(1-t)x+ty$, $0\le t\le1$. The key exact geometric bound is
$$
 (1-t)|x|+t|y|-|z|\le\Phi(c,m).                                     \tag{G2}
$$
Indeed the weighted mean of the squares is at most $m^2+2 b\cdot z-c^2$. With $s=|z|$, the gap is bounded by $\sqrt{m^2+2cs-c^2}-s$ wherever the radicand is nonnegative. For $c=0$ the bound follows directly. For $c>0$, differentiation gives the maximum at $s=c-m^2/(2c)$ when nonnegative, otherwise at 0. This proves (G2), including the trivial $m=0$ case.

On the cap of angular radius $(1+2\beta|z|)^{-1/2}$ at its pole the unnormalized density of $\nu_z$ is at least $e^{-1/2}e^{2\beta|z|}$. Integration of $\sin^2\theta$ on that cap gives $Z_z\ge c_0(1+\beta)^{-3/2}e^{2\beta|z|}$ for $|z|\le6$, with a numerical $c_0>0$. Using $Z_x\le e^{2\beta|x|}$ and (G2), the exact interpolation of densities and the weighted arithmetic-geometric mean inequality yield
$$
 \frac{d\nu_z}{du}
 =\frac{Z_x^{1-t}Z_y^t}{Z_z}
   \left(\frac{d\nu_x}{du}\right)^{1-t}
   \left(\frac{d\nu_y}{du}\right)^t
 \le C(1+\beta)^{3/2} e^{2\beta\Phi(c,m)}
      \frac{d((1-t)\nu_x+t\nu_y)}{du}.                                \tag{G3}
$$
The interpolated parameter need not be a possible completion. It serves only to compare these two fully normalized integrals.

Differentiate $\nu_z f$ in $t$. The result is $2\beta\operatorname{Cov}_{\nu_z}(f,(y-x)\cdot u)$. By Cauchy–Schwarz, $|y-x|\le2m$ and the component inequality, its square is at most $16\beta^2m^2 C_0\,\nu_z|\nabla f|^2$. Integrate on the unit interval, use Jensen and (G3), then integrate the endpoints independently against $\mu$. The variance of $\nu_x f$ under $\mu$ is one half the resulting mean square difference. Adding the $\mu$-mean of the within-component variances proves (G1).

## 3. Actual signed closing price

For $U=X_{12},X_{23}$ or the corresponding full $V_j$ of C §2 the insertion does not read the fresh link in the raw remaining coordinates. In particular F112 retains its two scalar traces in the covariance. With $d_i(u)=E[U\mid\mathcal H_{i-1},u]-E[U\mid\mathcal H_{i-1}]$ and $n_i=p_i d_i$, C (44) and (G1) give
$$
 \boxed{\displaystyle
 \sum_i P\int \frac{n_i^2}{p_i}\,du
 \le 4\sum_i P\left[K_i\int p_i(u)
 \left|(I-uu^\top)\operatorname{Cov}_{\mu_u}(U,A_{\rm rest})\right|^2\,du\right].}  \tag{G4}
$$
Here $P$ integrates the original incoming histories, $A_{\rm rest}$ includes $\beta$ and $\mu_u$ has the predictive denominator. The half-traces in F112 do not contain the closing link. For an insertion that does, the energy instead uses the **sum** of the explicit posterior derivative term $\mu_u\nabla_u U$ and the twice projected covariance before squaring. If the coordinate change itself depends on $u$, its likelihood derivative must also be included.

Writing $v_i$ for the measured covariances of S (35) summed against their Haar polynomials, the square root of the left side changes by at most $2\sqrt{n_c}\|U\|_\infty(1+\sqrt D)r^{-60}$ under the substitution $n_i\mapsto v_i$ by S (36). Thus the weighted right side at $O(r^{-10})$ would suffice at $p=2$. This sufficient condition has not been proved. C (54) bounds the derivative in the reverse direction up to growing factors. Combining that inequality with (G4) gives no contraction. No typical-prefix replacement of $K_i$ has been made.

## 4. Sharpness of the exponent from support alone

Fix $m>0$, $0\le c\le6-m$, and a unit vector $e$ in the direction of $b$ (arbitrary at zero). Choose a perpendicular unit vector $v$. Put
$$
 s=\max(0,c-m^2/(2c))\ \text{if }c>0,\qquad s=0\ \text{otherwise},\qquad
 h=\sqrt{m^2-(c-s)^2},\qquad x_\pm=s e\pm h v .
$$
Both fields lie on the support ball, $h>0$, and $|x_\pm|-s=\Phi(c,m)$. This realizes equality in (G2). For the equal mixture $\tfrac12(\nu_{x_+}+\nu_{x_-})$ take a smooth odd function of $\beta v\cdot u$ equal to the two signs outside $[-1,1]$, with bounded derivative in its argument. Its mean is zero. In the intervening band, $x_\pm\cdot u\le s+h/\beta$. The cap lower bound on the two partition functions therefore bounds the band probability by $C(1+\beta)^{3/2}e^{-2\beta\Phi(c,m)}$. The variance tends to one while the energy is at most $C\beta^2$ times that band bound. Consequently the exponent $2\Phi$ cannot be lowered uniformly over the support class, even allowing fixed polynomial factors in $\beta$.

The two-point law is a test of the comparison argument only. The real hidden law has a Wilson weight and shared links. Improvement of the exponent in (G1) for that law can use such additional information. Nothing here provides a lower bound on the actual signed F112 or F123 signal.
