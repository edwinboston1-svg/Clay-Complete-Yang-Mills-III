# The Wilson square at one physical unit

29 December 2026 · seat 6F42 · continuation of root 3052

The [build verdict](../STDLIB/build/aperanton/signal_6f42_3052/build_signal.verdict.txt) records five Lake targets, 102 public declaration queries with standard axioms only, five changed-claim controls, and elaboration of the complete 3275-import candidate. The source namespace is `Aperanton.WilsonSquareSignal`.

| Root | Checked contribution |
|---|---|
| 3271 | Gauge invariance and a dual witness for strict transfer response |
| 3272 | Log convexity, normalization from two earlier separations and monotonicity of the quotient |
| 3273 | Independent return limit for the unweighted Wilson circle |
| 3274 | Physical clock, conditional variance, cylinder measurement, uniform lower response and survival conditional on matching |
| 3275 | Signed first-step cost on the spatial profile, including the vacuum limit |

The uniform lower response uses a cutoff-dependent calibration. A bounded half-unit price and matching to a continuum field remain open. Sections 6–8 develop further paper estimates and tests.

## 1. Which limit is at issue

Use probability Haar throughout. In the notation of [root 1674](../LEAN/aperanton/Aperanton/NormalizedReplicaIdentityForTheWilsonMeasure4D.lean#L287) let $K$ be the symmetric Wilson layer. Thus $\chi=2\operatorname{Re}$ on unit quaternions, the Boltzmann exponent is $t\sum\chi$, and a spatial slice contributes its square root to each incident step. Write $\sigma$ for spatial Haar. Take $\lambda>0$, $v>0$ continuous, invariant, $Kv=\lambda v$ and $\int v^2\,d\sigma=1$. Such a pair exists at each volume by [3048, wilson_wave](../LEAN/aperanton/Aperanton/ThePositiveEigenfunctionOfTheExactWilsonLayer4D.lean#L273). All the estimates below work with any such pair. Write $W=K/\lambda$. The factors $\lambda$ and $v$ belong to the full transfer. In particular the eigenvalue of a character for the temporal convolution alone is never used as $\lambda$.

For a real profile $p$ of nonzero sum let
$$
 A(x)=\sum_z p_z\chi(x_{z,0}x_{z+\hat0,1}x_{z+\hat1,0}^{-1}x_{z,1}^{-1}),\quad
 \mu=v^2\sigma,\quad F=A-\mu A,\quad f=vF.
$$
Here $0,1$ label the first two **spatial** directions, hence $1,2$ in four dimensions. For example take $p_z$ proportional to
$\prod_{j=1}^3 h(8a\tilde z_j)$ where $h(u)=\exp[-1/(1-u^2)]$ for $|u|<1$, zero outside, and $\tilde z$ is the centered representative. Divide by the sum, which includes a positive origin term. This is a fixed positive spatial bump. Its support plus the square fits in the boxes below for late indices. Finite-volume tests allow any profile, including this one. The orientation and the field multiplier are common to both cuts.

At the first cut define
$$
 C_j=\langle f,W^j f\rangle_\sigma,\qquad E_i=\|W^i f\|^2=C_{2i},\qquad q_j=C_{j+1}/C_j .
$$
The physically shifted state at $j=2i$ is $W^i f$. The probability
$Q(dx,dy)=v(x) W(x,y)v(y)\,\sigma(dx)\sigma(dy)$
has both marginals $\mu$. For $P g=v^{-1} W(vg)$, $g_i=P^iF$, the exact deficit is
$$
 1-q_{2i}=\frac{\int(g_i(x)-g_i(y))^2\,dQ}{2E_i}.
 \tag{1}
$$
Centering at a periodic mean would change this formula. The numerator uses the same $Q$ at every shift. The proof expands the square, uses both marginals and $Wv=v$. Positive type and Cauchy give $q_{2i}^2\le E_{i+1}/E_i\le q_{2i}\le1$. Applying positive type to $W^{i+1}f-q_{2i}W^i f$ proves $q_{2i+2}\ge q_{2i}$.

### Scales

With $M>0$ fixed, set $b_i=2^i M$, $\ell=1$, $a_i=1/b_i$. For $i\ge3$ take $d=b_i/8$. Then $2d$ steps give the quarter separation, $4d$ steps give the half, $8d$ steps give one. This is exact without rounding. The [two-loop schedule](../LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean#L249) used here is
$$
 t_i=b+c_1 i\log 2+c_1(51/121)\log(b/c_1+i\log2)+e_i,
 \quad b\ge2c_1,\quad e_i\ge-c_1 .
$$
The stated bounds suffice for $t_i\to\infty$. The estimate $t_i=O(i+1)$ used in the sparse obstruction additionally requires $e_i=O(i+1)$, as for zero correction. Set $m_i=2^{K_i}b_i-1$ and take spatial side $4(m_i+1)$ in every direction, as in [3052, halfIndex and full_side](../LEAN/aperanton/Aperanton/TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.lean#L173). The physical side is $4\cdot 2^{K_i}$. Letting $K_i\to\infty$ exhausts space in a diagonal limit. An iterated limit instead sends $K\to\infty$ at fixed $i$ first. Finite tests are uniform in $K$. Neither limit of correlations has been constructed here. A finite physical side would leave a finite box.

## 2. Where strict positivity comes from

[StrictVacuumResponseOfSpatiallySmearedWilsonSquares4D](../LEAN/aperanton/Aperanton/StrictVacuumResponseOfSpatiallySmearedWilsonSquares4D.lean) uses roots 2027, 2032 and 2055. Each of the four links is different on sides at least two. Each trace has Haar mean zero and value two at the identity. Therefore $A$ varies, independently of where its vacuum mean lies. For the spatial half-weight $H$ and the temporal kernel $J$ one has $K(x,y)=H(x)H(y)J(x,y)$. Let $Z_0$ be the row integral of $J$ and $s$ the fundamental spin level. Then $JA=Z_0s^4 A$. In particular
$$
 K\left(\frac{A-s^4\mu A}{H}\right)=H Z_0s^4 F,\qquad
 \left\langle\frac{A-s^4\mu A}{H},K f\right\rangle= Z_0s^4\int H v F^2\,d\sigma>0 .
$$
The proof uses $t\ge32956/100000$, where the source gives $s\ge1618759/10000000$. This test restores both spatial factors. Cauchy gives $E_1>0$. Log convexity of $E$ implies strict positivity for every integer lag, including $E_0$. No bound on the size of the dual wave as the spatial volume increases is needed for this conclusion.

## 3. Removing only the return arc

[RemovingThePeriodicReturnFromAnyTwoWilsonSlices4D](../LEAN/aperanton/Aperanton/RemovingThePeriodicReturnFromAnyTwoWilsonSlices4D.lean) extends the marked-chain calculation of root 1674 to unequal lengths. For a continuous signed test $B$ on two cuts at $0,m+1$, write $J_j=W^{j+1}$ for the integrated kernel and
$$
 I_n(B)=\int B(x,y)J_m(x,y)J_n(x,y)\,d\sigma^2,\qquad
 I_\infty(B)=\int B(x,y)J_m(x,y)v(x)v(y)\,d\sigma^2.
$$
The actual periodic expectation at period $n+m+2$ is $I_n(B)/I_n(1)$. The division by $\lambda^{n+m+2}$ applies to both four-dimensional integrals. In particular $I_n(1)$ is the normalized **full** periodic partition function. $I_\infty(1)=1$. For $n=m$ the same limiting integral is exactly the single likelihood replacement of [3050, wilson_endpoints](../LEAN/aperanton/Aperanton/VacuumReweightingOfTheTwoPhysicalCutsOfTheWilsonCircle4D.lean#L131). Here there is no likelihood insertion at finite $n$.

For a fixed box use [3049, finite_contraction](../LEAN/aperanton/Aperanton/TheWholeThermalRemainderOfTheExactWilsonTransfer4D.lean#L107) on $W$ to obtain $0<r<1$. Rowwise centering of $W-v\otimes v$ and iteration yield
$$
 |I_n(B)-I_\infty(B)|\le L_B r^n,\quad
 L_B=\|J_m B\|_{L^2(\sigma^2)}\|W-v\otimes v\|_{L^2(\sigma^2)} .
$$
If $L_1r^n\le1/2$, the normalized error is at most $2r^n(L_B+|I_\infty(B)|L_1)$. Apply also to each single-cut mean when taking a periodic covariance. At fixed cutoff and spatial volume remove the return first. For a diagonal implementation, for each $i$ and spatial box choose a common even return large enough to make all these errors $\le2^{-i}$ for the finite list of lags through $i$ and the calibration tests, including all field multipliers. One can simultaneously impose smaller tolerances relative to the strictly positive calibration signals. No bound on the required length uniform in $i$ follows. In particular an isotropic period or the short period in a cold test cannot be substituted for this choice.

## 4. Two earlier reflections and the price of the normalization

[EarlierWilsonReflectionsAndTheOneStepPhysicalRate4D](../LEAN/aperanton/Aperanton/EarlierWilsonReflectionsAndTheOneStepPhysicalRate4D.lean) and [TheReflectedWilsonSquareAtOnePhysicalUnit4D](../LEAN/aperanton/Aperanton/TheReflectedWilsonSquareAtOnePhysicalUnit4D.lean) use
$$
 Z=\frac{E_d}{E_{2d}^{3/2}},\quad
 u=\frac{\log E_d-\log E_{2d}}{d},\quad
 f_* = ZW^{4d}f .
$$
Neither calibration reads the unit response. Increasing log slopes give $E_{j+1}\ge e^{-u}E_j$ at $j\ge2d$, whence
$$
 Z^2 E_{4d+n}\ge e^{-nu},\qquad
 Z^2 E_{2d}=(E_d/E_{2d})^2.
 \tag{2}
$$
Thus $\|f_*\|^2\ge1$ on the actual late schedule. For integer $k\ge0$ the tested matrix element is exactly the vacuum limit of the periodic two-cut test $Z^2 F(x)F(y)$ with $m+1=8d+\lfloor k/a\rfloor$. The additional floor is $kb_i$ in these units. The centering and continuity of $f_*$ are automatic. The amplitude $Z$ is homogeneous under rescaling of the profile and is allowed by the literal [Matches definition](../LEAN/aperanton/Aperanton/TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.lean#L119). That definition does not certify renormalization of a common continuum field. In particular a divergent unit response, a collapse at all later times or a volume-dependent field strength without a compatible limit could each invalidate the proposed matching.

If $q_{2d}\ge1-M_*a$ with $M_*a\le1/2$, monotonicity gives $E_{2d}/E_d\ge q_{2d}^{2d}\ge e^{-M_*/2}$. Thus the half-unit price is at most $e^{M_*}$. In fact its asymptotic upper bound is $e^{M_*/2}$ by the exact power. Conversely a price at most $B$ gives $u\le4a\log B$ and $q_{2j}\ge1-4a\log B$ for $j\ge2d$. This converse begins at the **half** separation. No step moves it back to the quarter separation.

## 5. What a one-link rotation can and cannot pay

[ASpatialWilsonSquarePaysForItsFirstTimeStep4D](../LEAN/aperanton/Aperanton/ASpatialWilsonSquarePaysForItsFirstTimeStep4D.lean) combines [1404, test_pair and test_product_far](../LEAN/aperanton/Aperanton/SU2WilsonVariance4D.lean#L101) with [454, carrier_exp_plaquette_deficit_le_evenBox](../LEAN/aperanton/Aperanton/CarrierSmallBallRate4D.lean#L420). Assume $p\ge0$, all sides even and at least two, $t\ge1$ and
$\text{carrierRateConst}(2)t^{64}\le e^t$. The last test holds eventually independently of size. The tangent to the exponential at $t$ then gives $\mathbb E\chi_p\ge1$ for every face. A mean theorem requiring one side equal to four would not suffice.

Rotate the outgoing first-direction bond at site $z$ in the first slice. Let $D_z$ be two minus the sum of the forward and backward Wilson density ratios for this bond at $24t(1-\cos\theta)=1$. On a face containing the bond the signed pairing with $D_z$ is $2(1-\cos\theta)\mathbb E\chi_p$. On every other face it is zero. With $Y=A_0-A_b$ at any distinct time $b$ and $P_2=\sum p_z^2$,
$$
 \mathbb E[Y\sum p_zD_z]\ge P_2/(12t),\qquad
 \mathbb E[(\sum p_zD_z)^2]\le192P_2.
$$
The second estimate uses the positive part of the rotation Gram matrix. Each row has at most 24 possible nonzero entries of size at most 8 from above. Cauchy and removal of the return through even total periods give, with $V=E_0$ and $R=C_1$,
$$
 P_2\le 27648t^2\mathbb E Y^2,\qquad P_2\le55296t^2(V-R).
 \tag{3}
$$
For the second inequality $b=1$. No absolute value of an incident signed staple was used. For profiles of sum one, $V\le4$. Thus $1-q_0\ge1/(221184t^2 N_{\rm supp})$. On the logarithmic trajectory a single square, or any smearing with $a t^2 N_{\rm supp}\to0$, violates every proposed unshifted $1-M_*a$ bound eventually. This includes quadrature of a smooth fixed bump on a mesh with only polynomially many sites in $i$, even though the mesh can become physically dense. The full lattice bump from §1 has order $a^{-3}$ sites and is **not** excluded. For that bump the unshifted test would require $V/P_2\ge1/(55296 M_*a t^2)$.

The rotation test against a face on a distinct slice vanishes exactly. In particular rotating a link of the middle slice against either distant endpoint is invisible. Moving a rotation to the endpoint does not reproduce (3) with $V$ replaced by $E_d$. The shifted predictor in (1) depends on the entire middle slice and its conditional normalization.

## 6. A uniform bound on every shifted quotient by polynomial differentiation

**Paper proof.** This estimate uses the exact SU(2) exponential, the conclusion of (3), and integration by parts on the product of three-spheres. The following proof is separate from the Lean files. Take $t\ge72$ and the hypotheses of (3). Then for the entire nonnegative spatial profile, at every finite spatial volume as above,
$$
 q_{2j}\ \ge\ q_0\ \ge\ 1/(1+3\cdot10^9),\qquad j\ge0 .
 \tag{4}
$$
In particular this lower estimate does not deteriorate with the volume or the number of smearing sites. It still leaves a large distance from the required $1-O(a)$.

**Spatial derivatives.** Realize each link as a unit quaternion with the unit round metric. On two adjacent slices change variables on the second slice by the gauge transformation given by the time links. For gauge-invariant scalar insertions the two-cut integral becomes
$$
 \lambda^{-1}\int h(x)h(y)e^{2t x\cdot y}\,d\sigma(x)d\sigma(y),\qquad h=Hv ,
 \tag{5}
$$
with insertions in the integrand. The dot product sums the real four-coordinate products on corresponding spatial links. Product Haar is unchanged. This is a different representation of invariant integrals. The full unprojected density in (5) has marginal $\mu$ since integration against the invariant $h$ already performs the gauge average. No replacement of an arbitrary noninvariant observable under $Q$ is used.

Glue two such transition laws at a common middle slice $x$, dividing by the middle marginal. Conditional on the outer slices $y,z$, $x$ has Haar density proportional to
$$
 \exp U(x)=H(x)^2\exp(2t x\cdot(y+z)).
$$
This follows directly from (5), with the two factors of $v(x)$ canceled. In particular the changed frames of the two outer slices can be chosen independently while leaving $x$ fixed. The two temporal neighbors and all four incident spatial staples are present. Write $\nabla,\Delta$ for the gradient and Laplacian in $x$ and $L=\Delta+\nabla U\cdot\nabla$ at fixed outer slices.

For one face the absolute value of any unit mixed second derivative on two links is at most two by multiplicativity of quaternion norm. The same bound on a single link follows from the great-circle second derivative. Thus the quadratic form of its Hessian in a product tangent vector $w$ is bounded by $2(\sum_{e\in p}|w_e|)^2\le8\sum_{e\in p}|w_e|^2$. Four spatial incidents and two temporal terms give $\|\nabla^2 U\|_{\rm op}\le36t$, hence also $\le48t$. A single square has at most $12^2$ nonzero Hessian entries in an orthonormal product frame, each at most two. At most two squares of the fixed orientation use any named link. Consequently $\|\nabla^2 F\|_{\rm HS}^2\le1152P_2$ pointwise.

Write $G_1=\int|\nabla F|^2d\mu$. Integration by parts conditionally on $y,z$, followed by averaging, gives $G_1=-\mathbb E[F LF]$. For completeness, apply $L$ to $|\nabla F|^2/2$. The product rule gives the squared Hessian, $\langle\nabla F,\nabla LF\rangle$ and $(\mathrm{Ric}-\nabla^2 U)(\nabla F,\nabla F)$, by commuting the two covariant derivatives of the gradient. The integral of the left side is zero and the middle term integrates to $-\mathbb E(LF)^2$. The product has Ricci tensor twice the metric. There is no boundary. Therefore
$$
 G_1^2\le V\mathbb E(LF)^2
 \le V(1152P_2+50tG_1),\qquad
 G_1\le8100t V.
$$
For the last inequality use $P_2\le55296t^2 V$ from (3) and $R\ge0$. Indeed $8100^2>50\cdot8100+1152\cdot55296$.

**A signed Gram inequality.** Extend $F$ to an ambient polynomial $P$ by replacing each quaternion coordinate vector $x_e$ in the trace by $\phi(x_e)=(3-|x_e|^2)x_e/2$, using quaternion conjugation at reversed links. Keep the subtracted mean constant. On the sphere $\phi(x)=x$ and $D\phi$ is the orthogonal tangent projection. The degree is at most 12, and the ambient first derivative is the intrinsic gradient. On the sphere the norms of the first three derivatives of $\phi$ on unit arguments are bounded by $1,3,3$ by differentiating the cubic. Higher derivatives vanish. Each entry of the $r$th derivative tensor of a single extended face has magnitude at most $2\cdot3^r$ and at most $16^r$ entries can be nonzero. For any ordered list of derivative indices with $r\ge1$, its first link belongs to at most two faces. Hence
$$
 \|D^rP\|_{\rm HS}^2\le8\cdot144^r P_2\qquad (r\ge2).
$$

Here is the exact comparison including its denominator. Put $b'=2t$ and use the real Hilbert vector $\Phi(x)$ with entries $\sqrt{(b')^{|\alpha|}/\alpha!}\,x^\alpha$ for all multi-indices. The Gram kernel is $\exp(b' x\cdot y)$. Set $\Psi(x)=P(\partial_x/b')\Phi(x)$. All differentiated series converge in the Hilbert norm uniformly on compact sets, by the factorial denominators even after multiplying the squared terms by a fixed polynomial in the indices. Direct differentiation gives
$$
 \langle\Psi(x),\Phi(y)\rangle=P(y)e^{b' x\cdot y},\quad
 \langle\Psi(x),\Psi(y)\rangle=e^{b' x\cdot y}
 \sum_{r=0}^{12}\frac{\langle D^rP(x),D^rP(y)\rangle}{r!(b')^r}.
$$
For the second formula differentiate $P(y)e^{b'x\cdot y}$ in $y$ and collect by the number of derivatives hitting $P(y)$. Thus for the two vectors obtained by integrating $F(x)\Phi(x)$ and $\Psi(x)$ against $h(x)d\sigma(x)/\sqrt{\lambda}$, the scalar product is $V$, their squared norms are $R$ and $R+J$ respectively. In particular **$V^2\le R(R+J)$**. Only now bound the higher signed derivative pairs by their marginal second moments, using the actual positive density (5). This yields
$$
 J\le G_1/(2t)+8P_2\sum_{r=2}^{12}(72/t)^r/r!
 \le 4050V+8\cdot72^2 P_2/t^2<3\cdot10^9 V .
$$
Here $\sum_{r\ge2}1/r!<1$. Since $R\le V$, (4) follows. This avoids an exponentially small bound from the minimum of a spatial Boltzmann weight. The same computation of $V^2\le R(R+J)$ applies to any gauge-invariant polynomial on the slice, with its own degree and derivative costs.

**An alternative bounded calibration at the unit separation.** For $Z_{\rm adj}^2=1/E_{4d-1}$, computed two lattice steps earlier, (4) gives
$$
 (1+3\cdot10^9)^{-2}\le Z_{\rm adj}^2 E_{4d}\le1 .
$$
The shifted norm is now bounded above and below, including along either volume order. Every subsequent matrix element is bounded by one by contraction. A diagonal subsequence of these scalar data exists. This changes the normalization in (2). It does not control its half-unit price, earlier positive times, or a common locally renormalized OS field. In particular bounded integer data could have zero limits at every strictly later integer, which a nonzero vector of a strongly continuous self-adjoint positive semigroup could not do. The estimate (4) still allows an exponentially small ratio over $2d$ steps.

## 7. Testing an extended trial against the actual shifted vector

**Paper proof.** Set $k=2d$ and $u=W^d f/\sqrt{E_d}$. Work in the centered real gauge-invariant Hilbert space. Schur contraction and positivity extend there by continuity and density. A shift does not reintroduce a vacuum component. If a normalized trial has overlap at least $\alpha>0$ and deficit at most $M_*a$, the spectral projection onto $[1-La,1]$ with $L>M_*/\alpha^2$ catches at least $(\alpha-\sqrt{M_*/L})^2$ of $u$. This follows from the complement bound $M_*/L$ for the trial's squared mass there. For $La<1$ this gives
$$
 E_{2d}/E_d\ge (1-La)^k(\alpha-\sqrt{M_*/L})^2 .
$$
The projection may be taken in the centered sector. In particular adding a vacuum component cannot evade the following optimization.

The unshifted spatial trial $f/\sqrt V$ has overlap $C_d/\sqrt{V E_d}$ and deficit $(V-R)/V$. Equation (3) excludes the first-step requirement on the sparse family even if its overlap were excellent. For the full bump the two quantities are independent tests. Here is an extended gauge-invariant trial which **optimizes a joint test over all trials**, including other spatial smearings. Put
$$
 D_0=I-W,\quad H_k=I+kD_0,\quad
 z=H_k^{-1}u=\sum_{r\ge0}\frac{1}{1+k}
 \left(\frac{k}{1+k}\right)^r W^r u,\quad
 B_k=\langle u,z\rangle,\quad J_k=\langle z,z\rangle,\quad w=z/\sqrt{J_k}.
$$
The transfer is the exact one used in §3. Each term divided by $v$ is a conditional Wilson predictor. The tail in Hilbert norm after terms $0$ through $r$ is at most $(k/(1+k))^{r+1}$. Fixed-volume $v$ is continuous and strictly positive on a compact space, so the predictor series also converges uniformly, by the Markov contraction on continuous functions. This supplies a continuous gauge-invariant trial at each cutoff. Both normalization and overlap are determined by the actual two-cut law,
$$
 B_k=\sum_{r\ge0}\frac{(k/(1+k))^r}{1+k}\frac{C_{k+r}}{C_k},
 \qquad
 J_k=\sum_{r\ge0}\frac{(r+1)(k/(1+k))^r}{(1+k)^2}\frac{C_{k+r}}{C_k}.
$$
For finite sums use the independent-return limit of §3, then the geometric tail bound. At varying cutoffs choose the truncation before choosing the returns. For example taking $r+1\ge(1+k)\log((1+k)^3/\epsilon)$ makes the norm error at most $\epsilon/(1+k)^3$ for $0<\epsilon<1$, sufficient even given just $\|z\|\ge1/(1+k)$. The geometric weights have total mass one in both formulas.

Direct computation and Cauchy in the $H_k$ inner product give
$$
 |\langle w,u\rangle|^2=B_k^2/J_k,\quad
 \langle w,D_0w\rangle=(B_k/J_k-1)/k,\qquad
 \sup_{\|y\|=1}\frac{|\langle y,u\rangle|^2}{1+k\langle y,D_0y\rangle}=B_k .
 \tag{6}
$$
Indeed $\langle y,u\rangle=\langle y,H_k z\rangle$, with equality in the upper bound at $w$. Also $B_k^2\le J_k\le B_k$. A successful trial anywhere forces $B_k\ge\alpha^2/(1+M_*/4)$. Conversely $B_k\ge b_*>0$ gives this particular trial overlap $\ge\sqrt{b_*}$ and deficit $\le4a(1/b_*-1)$. The optimized score uses the true signed correlations before estimation.

The actual lower estimate (4) and convexity of $x\mapsto(1+k(1-x))^{-1}$ give $B_k\ge1/(1+k(1-c))$, $c=1/(1+3\cdot10^9)$. Thus the proved estimates for this trial alone give overlap at least $1/\sqrt{1+k(1-c)}$ and deficit at most $1-c$. Both are insufficient. There is a precise failure test. If $B_k\to0$ on a subsequence, **every** family with deficits $O(a)$ loses overlap there. For the spectral variable $b=1-x$, $x^k\le(1+kb)^{-1}$ on $[0,1]$. Conversely $B_k\ge b_*$ implies at least $b_*/2$ mass where $kb\le 2/b_*$, by bounding the integrand on the complement by $b_*/2$. This recovers a physical lower ratio for large $k$. This analysis identifies exactly what the optimized trial leaves open. It does not prove that the failure occurs.


### Direct physical-window estimate with penalty $1/a$

Use $h=1/a=8d=4k$ in place of $k$ in $H_k$ and the geometric weights in (6), **keeping the starting vector at $k=2d$**. Let $\rho=(1+a)^{-1}$. The optimum is
$
 \mathcal J_a=\langle u,(I+D_0/a)^{-1}u\rangle
  =(1-\rho)\sum_{r\ge0}\rho^r C_{k+r}/C_k .
$
Thus $B_k/4\le\mathcal J_a\le B_k$. With the exact penalty, a trial of deficit $M_*a$ and overlap $\alpha$ forces $\mathcal J_a\ge\alpha^2/(1+M_*)$. For $\mathcal J_a\ge b_*>0$, choose $1/(1+L)\le b_*/2$. The mass in $[1-La,1]$ is at least $b_*/2$, hence $E_{2d}/E_d\ge(b_*/2)(1-La)^k$ when $La<1$.

One can test this window with **only the first $d$ even predictor norms**, without ignoring the tail or losing a power of $a$. Put $S_d=\sum_{j=0}^{d-1}E_{d+j}/(dE_d)$. For every cutoff under discussion,
$
 (1-\rho)d\,\rho^{2d-2} S_d
 \le\mathcal J_a\le \frac{(1-\rho^2)d}{1-\rho^{2d}} S_d.
$
The lower estimate keeps just the indicated even terms. For the upper estimate the odd term following each even one is bounded by that even term. Group the resulting sum in blocks of $d$, compare every block to the first using contraction, and sum the full geometric tail. In particular the lower coefficient is $\ge e^{-1/4}/9$ and the upper one is $\le e^{1/4}$ since $\log(1+a)\le a$. The corresponding exact Wilson window test can also be written
$
 S_d=1-\frac1{dE_d}\sum_{j=0}^{d-2}(d-1-j)
       \int\operatorname{Var}_{P_x} g_{d+j}(Y)\,d\mu(x).
 \tag{6a}
$
Indeed stationarity and conditional expectation give the variance term $E_{d+j}-E_{d+j+1}$. This expression charges the predictor at **every** intermediate time against the same stationary law.

To estimate the whole window directly, use (4) and conditional Cauchy in (1). They imply $E_{j+1}\ge c^2 E_j$ and $C_{2j+1}\ge c E_j$. In particular $C_{2j+2}\ge c C_{2j+1}$ by $E_{j+1}\ge q_{2j}^2 E_j$. Summing the actual correlations gives
$
 \mathcal J_a\ge \frac{a}{1+a-c},\qquad
 S_d\ge\frac{1-c^{2d}}{d(1-c^2)}.
$
This uses the Wilson estimate for *each* shift, without an assumed physical step rate. It improves the lone $r=0$ term but still pays order $a$. Applied to (6a), the local bound only controls the weighted loss by $1-O(1/d)$ from above in units of $dE_d$. A fixed positive fraction of $dE_d$ must instead remain. In particular a sufficient and necessary missing window bound is that the weighted loss in (6a) be $\le(1-\eta)dE_d$ for a fixed $\eta>0$ on all late boxes being used. Each variance is a difference of two matched Wilson predictions with their full conditional weights. The first-cut rotation of §5 annihilates the separated insertions and gives no such saving. No pointwise $1-O(a)$ estimate was used here.

For a direct periodic implementation of $S_d$ choose the return separately at each spatial cutoff, simultaneously for $j<d$. An absolute tolerance $\epsilon c^{2d}P_2/(55296t^2)$ in each unscaled correlation including $E_d$ suffices by (3),(4). Since $E_{d+j}\le E_d$, the induced error of the normalized average is at most $2\epsilon/(1-\epsilon)$ when $0<\epsilon<1$. This fully pays the denominator before either spatial or cutoff limits.


### First conditional loss and a filter with guaranteed overlap

Use the exact pinned probability $P_x(dy)=W(x,y)v(y)\,d\sigma(y)/v(x)$. Conditional on $x\sim\mu$, take $Y,Y'$ independently from $P_x$. Define $\Delta_j=E_j-E_{j+1}$. Then
$
 C_k-C_{k+2}=\Delta_d
 =\mathbb E(g_d(Y)-g_{d+1}(x))^2
 =\tfrac12\mathbb E(g_d(Y)-g_d(Y'))^2.
 \tag{6b}
$
This is a two-step loss. Formula (1) has a different numerator. At a finite period $m+n+2$ the transition of the marked cuts uses density proportional to $J_m(x,y)J_n(x,y)$ at fixed $x$. It is not $P_x$ even when $m=0$. Apply §3 to the continuous squared innovation with the **vacuum** predictor held fixed, then use the conditional law above.

A direct signed calculation on the fiber in (5) is possible. Let $Y,Y'$ be drawn with both time frames based at $x$. For $y_s=(1-s)Y+sY'$ use probability $\pi_s(dz)$ proportional to $e^{2t y_s\cdot z}h(z)\,d\sigma(z)$. The line segment lies in ambient real coordinates. There is no assertion that it is a unitary link. Differentiation of this normalized integral, including its denominator, gives
$
 \Delta_d=2t^2\,\mathbb E\left[\left(\int_0^1
 \operatorname{Cov}_{\pi_s}\big(g_{d-1}(Z),(Y'-Y)\cdot Z\big)\,ds\right)^2\right].
$
The signed integrals for all spatial bonds occur inside the square. In particular no endpoint score can be squared independently before summing. A loss in bounding this expression by pointwise Cauchy can be measured exactly. The integrated score variance is
$
 4t^2\int_0^1\operatorname{Var}_{\pi_s}((Y'-Y)\cdot Z)\,ds
 =2t(Y'-Y)\cdot(\mathbb E_{\pi_1}Z-\mathbb E_{\pi_0}Z).
$
The right side is bounded above by $8tm$ for $m$ spatial links. This estimate leaves the potentially ill-conditioned intermediate variance of the predictor and already has a factor of the spatial volume. The pointwise bound $|g_{d-1}|\le4\sum|p|$ gives only $\Delta_d\le4tm(4\sum|p|)^2$ by this method.

The positive transfer itself gives a stronger absolute estimate. $\Delta_j$ is decreasing, by log convexity and arithmetic-geometric mean. Summing from $j=d-r$ through $d$ gives $(r+1)\Delta_d\le E_{d-r}$ for all $0\le r\le d$. In particular
$
 \Delta_d\le16a E_{\lceil d/2\rceil},\qquad
 \Delta_d\le (1-c^2)E_d.
$
These are genuine volume-independent bounds. The first has an earlier physical separation in the denominator of the comparison. The second has the correct energy but loses the factor $a$. A relative estimate $\Delta_d\le M_* a E_d$ would give $E_{2d}/E_d\ge(1-M_*a)^d$ directly by repeated log convexity. A positive fraction of low modes need not imply this stronger estimate.

There is also a filter with a fixed overlap that can be chosen before knowing any slow-mode mass. For $0<\gamma<1$, take the largest integer $j\le d$ with $\|W^j u\|^2\ge\gamma$. Such an integer exists since $j=0$ works. The normalized trial $w_j=W^j u/\|W^j u\|$ has overlap at least $\sqrt{\gamma}$ by $W^j\ge W^{2j}$. This trial is a Wilson predictor at time $d+j$. Its per-step conditional loss is at most $(1-\gamma)/[\gamma j]$ for $j>0$, by summing the decreasing losses over the preceding $j$ advances. Its squared norm before renormalization is measured by the same finite set of correlations, with a common return as above. Conversely
$
 \gamma\min(1,(j+1)/d)\le S_d\le \gamma+(1-\gamma)\min(1,(j+1)/d).
$
Thus for suitable fixed $\gamma$, obtaining an advance of order $d$ with this guaranteed overlap would be sufficient and is necessary up to constants for a positive window bound. Estimate (4) only guarantees a number of advances independent of $d$ for fixed $\gamma$. Replacing that by a fixed **fraction** of $d$ remains the obstruction.

## 8. The shifted conditional calculation

**Paper proof.** Here is an explicit way to try the derivative estimate on the quarter-shifted predictor itself. Let $\nu$ be the probability with density $h/\int h$ with respect to $\sigma$ as in (5), let $m$ now count spatial links, and set $B=2tm$. For $d\ge1$,
$$
 g_d(x)=\frac{\int e^{2t x\cdot y-B}g_{d-1}(y)\,d\nu(y)}
 {\int e^{2t x\cdot y-B}\,d\nu(y)}.
 \tag{7}
$$
The exact derivative includes the subtraction from the denominator. For tangent $\xi$ it is the conditional covariance formula
$\partial_\xi g_d(x)=2t\,\mathrm{Cov}_{P_x}(g_{d-1}(Y),\xi\cdot Y)$
in the time frame of (5). For invariant tests the framed normalized fiber in (7) gives the same expectations as $P_x$. The coordinate covariance uses the framed fiber. In particular a raw uncentered force against the preceding value gives a different answer.

There is an explicit finite polynomial trial for this calculation. Replace the exponential in (7) by $e^{-2B}\sum_{j=0}^N(B+2t x\cdot y)^j/j!$. Its error on the two slices is at most $\delta=(2B)^{N+1}/(N+1)!$, by Taylor's theorem. The new denominator $D_N$ lies in $[e^{-2B},1]$. Multiply the new numerator by $\sum_{i=0}^s(1-D_N)^i$ to get a polynomial $P_{N,s}$. Gauge invariance follows by changing $y$ by the same gauge transformation as $x$. On the slice, with $A_0=4\sum|p_z|$,
$$
 \|P_{N,s}-g_d\|_\infty\le A_0(2e^{2B}\delta+e^{-(s+1)e^{-2B}}).
$$
Indeed the exact and truncated numerators are bounded by $A_0$ times their respective denominators. Even a relative error $\le\sqrt{M_* a E_d}/2$ can be enforced by finite $N,s$ without presupposing survival, since (3),(4) imply $E_d\ge c^{2d}P_2/(55296t^2)$. Center the polynomial in $\mu$, which can only improve the squared $L^2$ error. Denote the result by $P_*$. One may also compose its arguments with $\phi$ of §6, retaining its values on the slice.

The **remaining sufficient estimate**, for some fixed $M_*>0$ independent of $i,K$, is
$$
 \sum_{r=1}^{\deg P_*}
 \frac{\int\langle D^rP_*(x),D^rP_*(y)\rangle\,dQ_{\rm frame}(x,y)}
 {r!(2t)^r}\ \le\ \tfrac12 M_*a E_d .
 \tag{8}
$$
Here $Q_{\rm frame}$ is exactly (5), and the derivatives are ambient tensors. Any polynomial meeting the relative approximation test and (8) suffices. By the Gram inequality of §6, the Dirichlet loss of the polynomial is at most half the left side, since $(V-R)(V+R)\le RJ$. For the error the loss is bounded by its squared norm by positivity. The triangle inequality for the square root of $I-W$ now gives $1-q_{2d}\le M_*a$. This sufficient derivative criterion is stronger than a test on the quotient. Only the approximation part has been paid. Taylor degree and geometric truncation alone allow enormous derivative costs. Even the first derivative from (7) gives only
$$
 \int|\nabla g_d|^2d\mu\le4t^2 m (E_{d-1}-E_d)
$$
by conditional Cauchy and the variance decomposition. In the first term of the comparison the resulting upper price is $2tm(E_{d-1}-E_d)$. The required total is $O(a E_d)$. The ratio of these scales is not controlled by the static contact identity or (4). Formula (8) keeps the signed two-endpoint tensor contractions in order to avoid this dimensional loss.

## 9. Status and source boundary

In the [unit response source](../LEAN/aperanton/Aperanton/TheReflectedWilsonSquareAtOnePhysicalUnit4D.lean#L89), see lines 89–126 for the ground-law calculation, 157–190 for the unit floor and reverse price implication, 191–249 for the quarter test, 258–353 for the pinned predictor and variance, 355–402 for the cylinder and 435–452 for the scheduled floor and conditional OS conclusion. In the [rotation source](../LEAN/aperanton/Aperanton/ASpatialWilsonSquarePaysForItsFirstTimeStep4D.lean#L119), see lines 119–187 for the spatial Gram bound and 230–317 for the remote contact, two laws and necessary price. In the [return source](../LEAN/aperanton/Aperanton/RemovingThePeriodicReturnFromAnyTwoWilsonSlices4D.lean#L38), see lines 38–123 for the centered contraction and 192–245 for the unweighted periodic law.

The five Lean sources, their declaration probes and the full candidate import list are recorded in the companion build verdict. The estimates through (3), including the finite-volume response, independent-return limit, conditional quarter test and the implication from matching to survival, have Lean statements. The sparse asymptotics, (4), alternative calibration, trial optimization and shifted derivative analysis are paper arguments. No all-rung cold sequence is assumed for the finite results. The one-step physical estimate on the quarter shift, uniform original half-unit price and a positive lower limit of (6) remain open.

[3052, survives_of_floor](../LEAN/aperanton/Aperanton/TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.lean#L166) applies on a nontrivial filter refining the late indices if this lift matches one element of a separately constructed OS datum. The zero-step norm is the response at time one. The other diagonal limits use the very same element and normalization. For a mass gap [3052, two_loop_bridge](../LEAN/aperanton/Aperanton/TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.lean#L195) additionally needs eventual coldness on one base on the same filter, and matching on a generating family spanning the input space. Existence of the common infinite-volume and continuum data, Euclidean covariance, locality and OS reconstruction with the required field interpretation, consistent scale choices and generation are independent obligations. There is a small quantifier issue in combining the two statements. Root 3052 chooses dummy data off the cold event at lines 207–215. The scheduled floor uses genuine ground waves for every index. If the eventual cold premise is supplied, fill the other indices with the genuine waves from 3048. Limits on that filter are unchanged by this replacement. At a fixed cutoff any two positive unit waves coincide. Symmetry and their positive scalar product first imply equal eigenvalues. Subtract the projection onto one from the other and apply the strict centered contraction, then use continuity and full support. This also rules out an ambiguity in vacuum centering between the tests.

Neither the existence of the matched generator nor a continuum mass gap follows here.
