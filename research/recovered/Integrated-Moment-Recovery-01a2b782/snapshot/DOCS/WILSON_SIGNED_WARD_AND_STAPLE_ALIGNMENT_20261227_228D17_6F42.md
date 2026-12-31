# The signed Wilson response after integration of a bond

**27 December 2026 · Codex 6F42 · finite-volume paper and verification ledger**

This continues [the rectangular crossing paper, §6 (24)–(26)](WILSON_RECTANGULAR_CROSSING_AND_TERMINAL_HISTORY_20261227_B5E59E_6F42.md#L360), denoted by R. I use its actual low radial projection. I obtain three results.

* A Haar identity removes the marked bond's self term even **inside** the truncated predictor. Integrating each of four central bonds in turn gives a second formula for the signed charge. Only the mismatch of six oriented staples remains, with the complete conditional normalizer. The universal radial contribution cancels.
* The volume average of this remaining angular observable has variance at least $c/[N^4(1+t)^2]$. This is a lower bound under the actual rectangular Wilson law. It rules out recovering the missing two powers of $N$ by bounding that bulk fluctuation. Even arbitrary finite-range Ward corrections face a variance obstruction on fixed coupling intervals. Neither lower bound applies to the signed time diagonal.
* There is an exact obstruction **on the signed component**. Only the part of an endpoint current that depends jointly on the two cuts can change it. I give the sharp cost of a specified change and a quantitative stability estimate through R's radial filter. The remaining inner collar carries the entire unfiltered charge.

For dyadic base $M\ge 2^{22}$ the signed integral in R is at most $0.001888/N^4$ on any subinterval remaining in the stated strip. This uses the strip endpoints and does not exclude a crossing. In fact **if a complete crossing occurs**, the same integral is greater than $0.001886/N^4$, above $1/(600N^4)$. The open part is to prevent that change in the signed angular response. I do not know whether such a crossing occurs on the schedule.

## 1. The laws and the quantity to be bounded

Use probability Haar on positive links, unit quaternions for SU(2), $\chi(u)=2\operatorname{Re}u$, $\mathcal S=\sum_p\chi(U_p)$ once per plaquette and weight $\exp(t\mathcal S)$. Write
$$
 c=\frac{11}{6\pi^2},\quad p=\frac{51}{121},\quad
 t_{-1}=0.32957,\quad t_i=c(2+i\log 2+p\log(2+i\log 2)),\quad
 N=2^i M,\quad a_i=\ell/N,\quad \ell>0 .
$$
Take $i\ge0$, $M$ a power of two at least $2^{22}$ and $t\in[t_{i-1},t_i]$ at this one size. The width is less than $1/6$ by substitution at $i=0$ and by $c\log 2+pc\log(1+(\log 2)/2)$ thereafter. Here [#492:604–620](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604) uses the defining carrier with $c_R=4$, intercept $2c$, zero correction. Use the unnormalized totals of [#1501:44–68](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44)
$$
 V=8N^4,\quad H=Z(N,2N,2N,2N)=\operatorname{Tr}K^N,\quad
 F=Z(2N,2N,2N,2N)=\operatorname{Tr}K^{2N},\quad A=\log(H^2/F).
$$
Throughout the signed comparison take $I=[l,u]$ in that step with $w=u-l>0$ and $\alpha=.035\le A\le\gamma=.10$ throughout $I$. All conclusions about complete crossings take $A(l)=\alpha,A(u)=\gamma$. The variance theorems below do not require this strip.

The symmetric time transfer $K$ integrates the intervening time links, includes all temporal plaquettes and half the spatial action at each end. It acts on spatial link Haar, with the local gauge average included. Its positive eigenspaces are gauge invariant in the sense that their vectors are fixed by the local gauge actions. Write $L=K^{N/2}$, $J=K^{3N/2}$. Retain the slab $[-N/4,N/4]$ and denote its two spatial end slices by $x,y$. Their density under $H$ and the full-to-short density on the **whole retained slab** are
$$
 p_H(x,y)=L(x,y)^2/H,\qquad
 D=\frac H F\frac{J(x,y)}{L(x,y)},\quad
 \sigma=\sqrt{e^{A/2}-1},\quad Z=(D-1)/\sigma .
 \tag{1}
$$
Kernel squares here are pointwise. The common path cancels in the ratio. Integrating the square gives $\mathbb E_H D^2=H\operatorname{Tr}K^{3N}/F^2\le e^{A/2}$ by division by powers of the top eigenvalue. In particular $Z$ is centered and $\|Z\|_H\le1$. No such division is made inside the tilted comparison of #1501. Its integrand is $e^{-rt}(46F-45H^2)$.

Use $h=\sum_{p\in\mathcal C}\chi(U_p)/48$ on [the 24 faces](../LEAN/aperanton/Aperanton/ContinuumO4Restoration4D.lean#L627) of the unit cube at zero. Let $f^\circ=f-\mathbb E_H f$. Define $S_s(f)$ by conditioning $f^\circ$ on all positive links based strictly outside sup radius $s$ on the rectangle. Thus $S_s=S_s(h)$. The conditional kernel divides by the partition function at its own fixed exterior, as in [regionCondExpect:179–206,279,451](../LEAN/aperanton/Aperanton/RegionConditionalExpectation4D.lean#L179). For any common-slab observable set
$$
 \mathfrak g(f)=-\langle Z,f\rangle_H
      =\frac{\mathbb E_H f-\mathbb E_F f}{\sigma},\qquad
 g=\mathfrak g(h),\qquad G(A)=4\arctan\sigma .
$$
Translation counting gives $(\log H)'=12V\mathbb E_Hh$ and $(\log F)'=24V\mathbb E_Fh$. Consequently
$$
 (G(A))'=192N^4g,\qquad \mathfrak g(S_s)=g\quad(1\le s<N/4).
 \tag{2}
$$
Use the density ratio only on its stated domain. The pairing with $Z$ on arbitrary functions of the short torus remains defined even when the full-law expression is unavailable.

### The precise radial operation

Fix $1\le s\le N/16$. Keep collars $s+2j<\operatorname{dist}_\infty(0,\text{base})\le s+2j+2$ for even $j\ge0$ in $P$, odd in $Q$. Each conditional expectation refreshes everything else under $H$. These are the rectangular versions of the [#1793:51–86,173–185](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L173) masks. Throughout, on the first range, set
$$
 C=PQP,\quad B=1-C,\quad
 d=\left\lfloor (N/4-s-2)/4\right\rfloor,\quad
 k_0=\left\lfloor d^2/(8\log N)\right\rfloor,\quad b_N=8\log N/k_0,\quad
 T_s=\mathbf1_{(0,b_N)}(B)C^{k_0}.
$$
Here $d\ge N/24$ and $k_0>8\log N$ already at the stated base and thereafter by monotonicity of $N/\log N$. Let $\Pi$ first condition on $x,y$, then multiply by $L/\sqrt H$, project in real Hilbert–Schmidt space onto the closed span of the positive spectral projectors of $K$, then undo the multiplication. This retains the scalar trace in each eigenspace, including degeneracies. In particular $\Pi Z=Z$ by (1). The target is exactly
$$
 J_N=\lceil(8/5)\log N\rceil,\quad
 U_N=\Pi T_s S_s^{<},\qquad
 \mathcal R_N=-\langle Z,U_N\rangle_H,                       \tag{3}
$$
with the marked response through $j=J_N-1$ defined below. $K$, $C$ and the character index act in different ways. No commutation of $T_s$ with $\Pi$ is used.

## 2. Removing the self term before any radial update

At a bond $e$ let $X_{ea}$ differentiate $U_e\mapsto\exp(\epsilon\,\mathbf i_a)U_e$ in the three unit imaginary quaternion directions. Use the induced gradient and Haar divergence. The signed Ward insertion for a smooth field $v$ is
$$
 W(v)=\sum_{e,a}\left(X_{ea}v_{ea}+t\,v_{ea} X_{ea}\mathcal S\right).
$$
Thus $\langle f,W(v)\rangle_H=-\mathbb E_H\nabla f\cdot v$. Haar invariance proves this without gauge fixing. If all active bonds are hidden by a conditional expectation, the conditional mean of $W(v)$ is zero, even for fields depending on the exposed links. This last statement follows by integrating in the active variables with all other variables fixed.

Orient each face $p$ meeting $e$ to start with positive $e$ by cyclic permutation and, if necessary, inversion. Denote the resulting holonomy by $U_{p,e}$ and put $x_p=\chi(U_{p,e})$. All vectors compared in the next formula are based at the **same** vertex in the original field. Quaternion multiplication gives
$$
 \Delta_e x_p=-3x_p,\qquad |\nabla_e x_p|^2=4-x_p^2,\qquad
 \nabla_e x_p\cdot\nabla_e x_q
 =2\chi(U_{p,e}U_{q,e}^{-1})-x_p x_q .                       \tag{4}
$$
In particular the scalar product retains the sign of the two imaginary parts. There is no absolute value on the joined loop.

Let $b(t)=\int e^{t\chi}\,dg$, $\mu(t)=b'(t)/b(t)$, $w_t(x)=e^{tx}/b(t)$ and $R_j(t)=\int w_t(\chi)\chi_j\,dg/(j+1)$ using the spin-$j/2$ character as a polynomial in $x$. In the following choose either
$$
 f(x)=x-\mu(t),\qquad\text{or}\qquad
 f(x)=f^{<}(x)=\frac{\sum_{1\le j<J_N}(j+1)R'_j(t)\chi_j(x)}{w_t(x)} .
$$
The latter is exactly R (20) with the indicated truncation. Both have zero integral against $e^{tx}\sqrt{4-x^2}\,dx$ on $[-2,2]$. Define
$$
 a_f(x)=\frac{-\int_{-2}^x f(z)e^{tz}\sqrt{4-z^2}\,dz}
                    {e^{tx}(4-x^2)^{3/2}} .
$$
At both ends the numerator vanishes to order at least $3/2$. Factoring the corresponding power by the substitution $z=-2+(x+2)v$ or its upper-end version gives a smooth extension. For $x-\mu$ the coefficient is positive in the interior. For $f^{<}$ one can equivalently take
$$
 a_f(x)=\frac{1}{w_t(x)}
       \sum_{1\le j<J_N}\frac{(j+1)R'_j(t)}{j(j+2)}\,\chi'_j(x).
$$
Indeed $(4-x^2)\chi''_j-3x\chi'_j=-j(j+2)\chi_j$ follows by differentiating $\sin((j+1)\theta)/\sin\theta$ at $x=2\cos\theta$. The derivative on $\chi_j$ is in $x$.

**Proposition 1.** Put $h_f=\sum_{p\in\mathcal C} f(x_p)/48$. The following identity holds with the same exterior and centering on both sides for every $s\ge1$.
$$
 \boxed{\displaystyle
 S_s(h_f)=S_s\left(\frac{t}{192}
 \sum_{p\in\mathcal C}\sum_{e\in p}\sum_{\substack{q\ni e\\q\ne p}}
 a_f(x_p)\,[2\chi(U_{p,e}U_{q,e}^{-1})-x_px_q]\right).}       \tag{5}
$$
In particular for $f^{<}$ it holds before $T_s$ in (3), even if some $q$ read outside the inner ball.

**Proof.** Put $v_e=-a_f(x_p)\nabla_e x_p$ on just one bond. Differentiating the integral for $a_f$ gives
$-(4-x^2)a'_f+(3x-t(4-x^2))a_f=f$.
Thus $W(v)=f(x_p)-t a_f(x_p)\sum_{q\ni e,q\ne p}\nabla_e x_p\cdot\nabla_e x_q$. Each active bond of $p$ is based at radius at most one. Condition, center and average the four identities for each face. This proves (5) with exactly five remaining neighbors per bond. In particular repeated integration limited to these invisible divergences does not reduce the conditional answer by itself.

## 3. An exact angular response from complete bond stars

For each positive link $e$ represent the six incident traces as $2 U_e\cdot u_{ep}$ in real quaternion coordinates. Here $u_{ep}$ is the inverse of the oriented three-link return path. It transforms at the two ends exactly as $U_e$ does. Write
$$
 r_e=\left|\sum_{p\ni e}u_{ep}\right|,\quad
 d_e=36-r_e^2=\sum_{p<q\ni e}|u_{ep}-u_{eq}|^2,\quad
 D_t(r)=6\mu(6t)-r\mu(tr),\quad
 Y_z=\frac14\sum_{e:\,\text{base}=z}D_t(r_e).
$$
Each squared difference is $2-\chi(u_{ep}u_{eq}^{-1})$ for a closed six-link path. No choice of relative frame is implicit. In these formulas $D_t$ denotes an angular deficit, distinct from the likelihood $D$ in (1).

**Theorem 2.** At every coupling in the strip,
$$
 \boxed{\displaystyle
 g(t)=\frac{\mathbb E_F Y_0-\mathbb E_H Y_0}{12\sigma}
     =\frac{\langle Z,S_m(Y_0)\rangle_H}{12}
 \quad (1\le m<N/4).}                                      \tag{6}
$$
The coefficient $D_t(r)/(36-r^2)$ lies between $1/12$ and $2/(6+r)$, with the limiting value at $6$. These pointwise bounds are not used to replace a signed difference by a positive one.

**Proof.** Let $h_*=\sum_{e:\,\text{base}=0}\sum_{p\ni e}x_p/48$, counting incidences. Each plane occurs four times, including the negative-side faces. Translation invariance in each law gives $\mathbb E h_*=\mathbb E h$. In fact $\Pi h_*=\Pi h$. In the Hilbert–Schmidt formula of R §2, moving an individual insertion in time within the slab moves powers of $K$ around $\operatorname{Tr}E_\lambda(\cdot)$, leaving the trace unchanged. A spatial translation commutes with $K$ and $E_\lambda$. A spatial face on a slice is a multiplication insertion and a temporal face occupies one transition. All translated insertions here stay strictly inside the cuts.

Integrate each central bond in its own summand. Given the other links its density is $\exp(2tr_e U_e\cdot u)/b(tr_e)$, with $u$ the normalized staple sum if $r_e>0$. At zero the law is Haar. The conditional expectation of its entire star is $r_e\mu(tr_e)$. Each of these conditional integrations remains valid after conditioning on the exterior of any radius $m\ge1$. Hence
$$
 S_m(h_*)=-S_m(Y_0)/12,\qquad
 \mathbb E h=\mu(6t)/2-\mathbb E Y_0/12 .
 \tag{7}
$$
The first equality uses separate single-link integrations, with no claim of independence of adjacent central links. Subtraction proves (6). In particular the entire universal term, including its order $1/t$ part, cancels before any estimate. Generally $S_m(h_*)$ and $S_m(h)$ need only agree after time projection.

Here are details on the coefficient, also needed for the variance argument. For $z>0$ the random variable $z(2-\chi)$ in the single-link tilt has density proportional to
$v^{1/2}e^{-v}(4-v/z)_+^{1/2}$. The last factor is decreasing in $v$, so its first two moments are bounded by $3/2,15/4$ respectively, by the opposite monotonicity covariance inequality against the gamma density (integrate the product of the two differences on independent copies). The mean increases in $z$ since the ratio of the two factors for larger to smaller $z$ increases on the smaller support and the added support lies to the right. Thus
$$
 \mu(z)\ge 2-3/(2z),\qquad 0\le (z\mu(z))'\le2,\qquad
 z^2\operatorname{Var}_z\chi\le15/4.                         \tag{8}
$$
The lower derivative bound follows from $\mu\ge0$ and $\mu'=\operatorname{Var}_z\chi$. Integrating the upper derivative gives $D_t(r)\le2(6-r)$.

For concavity put $F_0(q)=\sqrt q\,\mu(\sqrt q)$. Integrating $\Delta\chi=-3\chi$ against the tilt gives $\mu'=4-3\mu/z-\mu^2$, hence
$$
 2qF_0'=4q-2F_0-F_0^2,\qquad
 2qF_0'''=-(6+2F_0)F_0''-2(F_0')^2.
$$
The power series at zero from the first equation is $q-q^2/6+O(q^3)$. Since $F_0'>0$, a first zero of $F_0''$ from below would have negative derivative, impossible. Thus $f_t(q)=F_0(t^2q)/t=\sqrt q\,\mu(t\sqrt q)$ is increasing and concave. On $[0,36]$ its derivative is at least $\mu(6t)/12>1/12$ for $t\ge.32957$ by (8). This proves the lower bound on the divided difference.

## 4. A variance floor after the central links have been integrated

The next obstruction concerns precisely what is lost by going from the signed diagonal to bulk fluctuations. It is independent of any first-failure assumption.

**Theorem 3.** Let $\bar Y=V^{-1}\sum_z Y_z$ in $H$, with all sides divisible by four and at least eight. For $t\ge.32957$ set $t_0=60000$, let $\eta$ be the Haar mass of the chordal ball of radius $1/50$ about one in SU(2), and put
$$
 P_0(t)=
 \begin{cases}
  1/2 & t\ge t_0,\\
  \eta^{2500}\exp(-24\cdot2500\,t_0) & t<t_0.
 \end{cases}
$$
Then
$$
 \boxed{\displaystyle
 \operatorname{Var}_H\bar Y
 \ \ge\ \frac{P_0(t)}{4096 V}\frac{9}{5000\cdot144(1+t)^2}.}
 \tag{9}
$$
On any $[l,u]\subset[.32957,\infty)$ one also has
$$
 \int_l^u\operatorname{Var}_H\bar Y\,dt
 \le \frac{81}{e\,lV}+\frac{285}{8V}\int_l^u t^{-2}\,dt .     \tag{10}
$$
The same statements hold separately for $F$ with its volume $2V$. In particular the integrated bulk variance has exactly the volume power $V^{-1}$ on fixed nondegenerate intervals. The small constant in (9) at moderate coupling is immaterial for that assertion.

### Lower bound

Choose one direction and select its positive links $f$ at all bases with coordinates divisible by four. There are $V/256$. Given all other links they are independent. A star function $D_t(r_e)$ involves only bases within one of the base of $e$, so no such function involves two selected links. A fixed selected $f$ occurs in the staples of exactly 18 stars, from the six squares incident on $f$ and the other three links of each. Two distinct positive links cannot share two different elementary squares at these sizes. Its own star deficit does not involve $U_f$.

Set $v=U_f$. For each of the 18 stars only one staple varies. As a function of $v$ that staple is orthogonal linear in four real coordinates (two fixed multiplications and possibly conjugation). Consequently
$$
 r_e^2=A_e+2w_e\cdot v
$$
with $w_e$ the sum of the other five staples pulled back by that orthogonal map. Let $u$ be the direction of the six-staple sum at $f$. Call the exterior good at $f$ if $r_f\ge5$ and $w_e\cdot u\ge4$ for every affected star. These are tests of the held links only.

It suffices that all plaquette holonomies in the 18 stars be within chordal distance $1/10$ of one in the original draw. Indeed $|v-u_{fp}|\le1/10$ on the six faces, so $r_f\ge5.4$ and $|v-u|\le1/5$ by normalization. The six staples in any affected star are within $1/10$ of its bond. Replacing $v$ by $u$ in the varying staple puts it within $4/10$ of each other staple, giving dot products at least $.92$. This verifies the exterior test. For $t\ge60000$ the probability of failing the sufficient condition is at most
$108\cdot100\cdot27/(4e t)<1/2$
by [#678:3100–3105](../LEAN/aperanton/Aperanton/ReflectionPlaneGaussianDominationAndBianchi4D.lean#L3100) at moment one, since $|1-U_p|^2=2-\chi(U_p)$. For smaller $t$ put every link with base within radius two of $f$ in the $1/50$ cap. The triangle inequality for products suffices. There are at most $2500$ links and at most six affected plaquettes per link. The conditional density relative to Haar is bounded below by $\exp(-24\cdot2500\,t_0)$ since the oscillation per plaquette is four. This proves the probability bound $P_0(t)$ without imposing a cut on the measured law.

On a good exterior write $v=zu+\sqrt{1-z^2}\,\xi$ with $\xi$ uniform on the orthogonal unit sphere given $z$. For $0\le z\le1$ the conditional angular mean of $f_t(r_e^2)$ increases with slope at least $2(w_e\cdot u)/12\ge2/3$ in the sense of differences. To verify this, first shrink the symmetric noise $2\sqrt{1-z^2}\,w_e\cdot\xi$ at the old center, which increases the mean by concavity. Then shift the center, using $f'_t\ge1/12$. Both operations stay in $[0,36]$ by convexity of the interval and the actual endpoint supports. Hence the mean of the **sum** of the 18 deficits decreases by at least $12\,\Delta z$.

For $q=1+2tr_f>4$, $x=q(1-z)$ has density proportional to
$\sqrt{x(2-x/q)}\exp(-(1-1/q)x)$ on $[0,2q]$. Its normalizer is at most $\sqrt2\,\Gamma(3/2)(4/3)^{3/2}<3$. The intervals $[1/8,1/4]$ and $[1/2,1]$ have probability at least $1/200$ and $1/25$, respectively, by the lower integrand $\sqrt{x}/e$ there. They have $z\ge0$ and separation at least $1/(4q)$ in $z$. The independent-copy formula for variance, keeping both orders of these two intervals, gives conditional variance at least $9/(5000 q^2)$ for the sum. Use $q\le12(1+t)$. Sum the conditional variances over the selected links, take expectations and divide by $(4V)^2$. This proves (9).

### Upper bound

Let $n_e=\sum_{p\ni e}x_p-r_e\mu(tr_e)$. It is centered given all other links with conditional variance at most $15/(4t^2)$ by (8). In its covariance with $n_{e'}$, integration in $e$ kills every term except $e'=e$ or one of the 18 neighbors. Thus
$$
 \bar Y=6\mu(6t)-\mathcal S/V+(4V)^{-1}\sum_e n_e,\qquad
 \operatorname{Var}_H((4V)^{-1}\sum_e n_e)\le285/(16Vt^2).
$$
Also $\int_l^u\operatorname{Var}_H\mathcal S\,dt=(\log H)'(u)-(\log H)'(l)\le6V\cdot27/(4e l)$ by the same moment bound. Applying the two-term square inequality proves (10). No covariance sign is asserted between the noise and the action.

At fixed width on the schedule the square root of (9) is at least a constant times $N^{-2}/(1+t)$, even at $t$ of order $\log N$. A bound by this unprojected norm cannot produce the required $N^{-4}$ estimate. The projection used in R §2 can be much smaller. In particular (9) is **not** a floor on $\|\Pi S_m(Y_0)\|$, on $\|U_N\|$ or on the signed response.

### An obstruction for arbitrary fixed-range Ward corrections

There is a qualitative strengthening on bounded positive coupling intervals. Fix a local rule $L_z$ supported on link bases of radius $R$ about $z$, translated identically at each site. Allow dependence on $N,t$ in its coefficients. Suppose the rule is the marked cube plus any finite sum of local Wilson divergences or translated differences, and possibly a scalar. Include the action staples in the radius. Require the same local formula to be well defined on both smaller tori of periods $n,2n$ with spatial side $2n$, $4\mid n$, $n>4R+4$. These local operations then have zero mean shift apart from the common scalar on each smaller torus. Put $\Delta_n=\mathbb E_{H_n}h-\mathbb E_{F_n}h$, $V_n=8n^4$, $m_R=4(4R+1)^4$. For a power of two $q_R>2R+1$ dividing $N$ with $N>4R+4$,
$$
 \operatorname{Var}_{H_N}\left(V^{-1}\sum_z L_z\right)
 \ge\frac{V_n}{16q_R^4 V}
       e^{-24t(m_R+1)-48t V_n}\,\Delta_n(t)^2 .              \tag{11}
$$

To prove it let $d_a$ be the Haar mean square change of the **sum** under independent Haar replacement of one direction-$a$ link. It uses at most $m_R$ old links and one new draw. The local experiment is identical at all these sizes. On a smaller torus of volume $v$ the product-Haar variance of the average is at most $\sum_a d_a/(2v)$. Indeed expand in the orthogonal decomposition obtained by multiplying the commuting single-coordinate averaging projections or their complements. Each nonconstant component is counted at least once by the sum of conditional variances. Its Wilson density relative to Haar is at most $e^{24tv}$. The common Haar mean cancels between the two boxes. Cauchy–Schwarz and the two-term square inequality give $\Delta_n^2\le 2e^{48t V_n}\sum_a d_a/V_n$.

Take a maximizing direction on the big torus and select that direction on the $q_R$ grid. Conditional on the rest the summands separate by selected link. The conditional variance for each is half the expected squared change using two draws of that link. After integrating the first draw, the local joint density for all the old links and one new draw dominates product Haar by $e^{-24t(m_R+1)}$ by the action oscillation bound. Summing gives (11).

For completeness $\Delta_n$ cannot vanish identically on any interval. The finite-volume totals are real analytic and positive, $A_n'=192n^4\Delta_n$, $A_n(0)=0$ and $A_n(t)>0$ for $t>0$. For strict positivity the transfer has rank at least two. Before multiplication by the strictly positive spatial half weights, the temporal convolution has the constant and the spatial fundamental plaquette character as independent eigenvectors with eigenvalues $b(t)^{3(2n)^3}$ and that value times $R_1(t)^4>0$. Integrate each of the four distinct links to see this, using $R_1=\mu/2$. Both vectors survive the slice gauge projection. Invertible spatial multiplication preserves rank. Two positive eigenvalues give $(\operatorname{Tr}K^n)^2>\operatorname{Tr}K^{2n}$. This proves the assertion by analyticity. Integrating (11) therefore gives a strictly positive multiple of $1/V$ on every fixed nondegenerate positive coupling interval, uniformly over these local corrections. The constant deteriorates with range and coupling. This argument makes no uniform assertion on an arbitrarily short moving interval or for growing supports.

## 5. What a Ward current can change on the signed component

The following calculation concerns the signed test itself. It does not assume decorrelation of angular deficits.

**Theorem 4.** Let $\bar v_x,\bar v_y$ be the two spatial endpoint components of a smooth field $v$, conditionally averaged given both endpoint slices in $H$. In left quaternion coordinates set
$$
 v^\times=(\bar v_x-\mathbb E_H[\bar v_x\mid x],
            \bar v_y-\mathbb E_H[\bar v_y\mid y]),\qquad
 \mathcal E=\mathbb E_H|\nabla Z|^2 .
$$
Then, with the full $H$ inner product even for nonlocal insertions,
$$
 \boxed{\displaystyle
 -\langle Z,W(v)\rangle_H=\mathbb E_H\,v^\times\cdot\nabla Z,\qquad
 0<\mathcal E\le
 16t^2\,6(2N)^3\,\frac{e^{A/2}}{e^{A/2}-1}.}               \tag{12}
$$
For any prescribed real change $b$ the minimum of $\|v^\times\|_H^2$ subject to $-\langle Z,W(v)\rangle_H=b$ is exactly $b^2/\mathcal E$. For a prescribed integrated change $b_I$ the corresponding integrated minimum is $b_I^2/\int_I\mathcal E\,dt$. These minima concern the scalar pairing only. In particular they do not solve a prescribed pointwise divergence equation.

**Proof.** After disintegration the endpoint mean of the divergence is $p_H^{-1}\operatorname{div}_{x,y}(p_H\bar v)$ by testing against smooth endpoint functions. The derivative in $x$ of (1), integrated over $y$ with weight $p_H$, is
$$
 \int p_H(x,y)\nabla_x Z(x,y)\,dy
 =\frac1{F\sigma}\int(L\nabla_x J-J\nabla_x L)(x,y)\,dy=0.
 \tag{13}
$$
The two terms are the first-slot derivatives of $JL$ and $LJ$ evaluated at the diagonal **after** differentiation. These operators commute. The same proof holds at $y$. This is a signed transfer cancellation at the exact two periods. It gives (12) by Haar integration by parts. Gauge tangents at the endpoints also vanish pointwise against the gradient by independent gauge invariance of the two kernels.

For the upper bound, $\nabla Z=(D/\sigma)(\nabla\log J-\nabla\log L)$. Each spatial link of an end slice enters the same spatial half factor in the two kernels. It cancels. Exactly one incident temporal face in the adjoining transition contributes to each remaining conditional logarithmic derivative, of norm at most $2t$ by (4). Sum the squares of the differences over the two ends and use (1). If $\mathcal E=0$, positivity and connectedness force $J/L$ constant, impossible since $K$ has simple top and another positive eigenvalue. Simplicity follows from the strictly positive kernel by the absolute-value Rayleigh argument. The sharp minima follow by Cauchy–Schwarz, attained by the smooth endpoint field proportional to $\nabla Z$ with a single constant multiplier in the integrated problem. Identity (13) makes this field its own joint part.

In fact the own-slice cancellation holds through **every scalar time diagonal**. Under multiplication by $L/\sqrt H$, the conditional divergence for endpoint means $(v_x(x),v_y(y))$ becomes
$$
 \frac2{\sqrt H}\big(A_{v_x}L-L A_{v_y}\big),\qquad
 A_v=v\cdot\nabla+\tfrac12\operatorname{div}v .
$$
The second operator product is read as a kernel by integration by parts. The real skew operators $A_v$ have zero diagonal on a real smooth eigenbasis for each positive eigenspace (smoothness follows from the kernel). Hence $\Pi W(v)=0$ in this case. A field acting on **no** endpoint link already has zero full endpoint conditional mean. This holds for arbitrary coefficients. Conversely the closed span of such interior divergences is the kernel of that conditional expectation. Indeed a vector orthogonal to all of them is invariant along every hidden link in the weak Haar sense by testing fields multiplied by $e^{-t\mathcal S}$. To see invariance, translate a smooth test by each one-parameter subgroup and differentiate its integral against that vector. The derivative vanishes, so averaging over the group fixes the vector. Iterating leaves only endpoint variables. The same proof with just the inner ball hidden identifies exactly the part removable there, $f-\mathbb E_H[f\mid\text{exterior}]$.

### Several cuts on the same short torus

Translate the two cuts together, taking the pairs $(-j,N/2-j)$ for $j=m+1,\ldots,N/2-m-1$. Their spatial endpoints are disjoint. Each retained slab contains the marked cube and its two endpoint slices are exterior to radius $m$. Thus each $Z_j$ reads the same $g$ from $S_m(h)$ by (2), even without a common choice of extension to the full torus of that collar function. In particular a representation $S_m(h)=W(v)+r$ with integrated residual $-\int_I\langle Z_j,r\rangle_H\,dt\le b$ at **every** such cut must satisfy
$$
 \int_I \|v\|_H^2\,dt
 \ge \frac{(N/2-2m-1)(\int_I g\,dt-b)_+^2}
          {\int_I\mathcal E\,dt}.                            \tag{14}
$$
Indeed the joint conditional norms at the distinct pairs sum to at most the total field norm squared, by contraction and disjoint components. There is no assumption of independence of different $Z_j$. A proof involving only the original central pair gets the single-pair price in (12).

### Boundary convention and the part left by the exterior calculation

In [the exterior exchange paper §§1–3](../III_WilsonCube_SignedPoissonHistoriesAndInteriorExchange_20261227_23797073A7F5.md) and [harmonic alignment §§6–7](../III_WilsonCube_HarmonicAlignmentAndSignedPathEnergy_20261227_23797073A7F5.md#L162), the boundary is fixed by the positive link **base**, including the low endpoint reached by an incoming exterior bond. Reversing that bond in a path uses its fixed inverse. The relative frame is aligned at $(m+1,\ldots,m+1)$ by a constant left multiplication of the primed frame. Free site changes do not move the held data. In (4)–(8) one can stay in the original frames throughout. Any field-dependent change used in a Ward insertion must include the derivative of its coefficients and any boundary contribution from a nonsmooth selection. No differentiability of a chosen minimizing frame is used here.

The common conditional-pair experiment has just one exterior marginal. Its tilt costs one factor $D$ on the common exposed slab, never two independent factors. In $H$,
$$
 \Pi(S_s-S_m)=0,\qquad
 \mathfrak g(S_m)=g,\qquad
 \langle Z,S_m(Y_0)\rangle_H=12g .                           \tag{15}
$$
For the displayed $\Pi$ use the central pair. The first identity follows by nesting for both exteriors, even if one does not compare the two laws. In the exterior normalization $X=t s^4 S_s$, $X_m=t s^4 S_m$, so division by $t s^4$ belongs **inside** the coupling integral. The reported bound of order $t^{-5/3}$ on the unscaled predictor at sufficiently large coupling, sides divisible by four and at least $t$, radius at least order $t^{1/6}$, leaves the entire signed component on the surviving collar. The comparison of predictors by a one-sided density estimate cannot supply the low radial modes. Equation (16) below controls the effect of this move after filtering without assuming that changing collars commutes with $C$.

## 6. Quantitative obstruction after the actual low radial projection

Let $m\ge s$, $m-s$ divisible by four and $m\le s+N/64$. Keep the **original** $P,Q,d,k_0,b_N$ throughout. Set $d_m=d-(m-s)/4$. For any centered vector $v$ in the first range supported on the prefix of retained collars through radius $m+2$,
$$
 \boxed{\displaystyle
 \|\Pi T_s v-\Pi v\|_H
   \le \left(4e^{-d_m^2/k_0}+N^{-8}\right)\|v\|_H
   \le
   \begin{cases}
    5N^{-8}\|v\|_H & m=s,\\
    5N^{-6}\|v\|_H & m\le s+N/64 .
   \end{cases}}                                               \tag{16}
$$
In particular the error on $S_s-S_m$ is at most $5N^{-6}$ since nested conditional projections give norm at most one for the difference. This is an estimate for the projected response. It need not hold for the norm of $T_s v-v$.

**Proof.** Each plaquette has link bases within one of each other. Given the retained parity, refreshed components separated by retained collars are independent, by factorizing the normalized conditional density. The innermost refreshed region includes the inner ball. For an input on the stated prefix, one effective update extends the prefix by at most one two-link collar. Before each update omit the refreshed components disjoint from the incoming prefix. This uses a smaller conditional expectation with the same value on the input. It fixes all endpoint tests while the incoming refreshed region stays short of the cuts. For $j\le d_m$ the last incoming prefix ends at most at $m+2+2(2j-1)<N/4$. Thus $\Pi C^jv=\Pi v$ by self-adjointness of each reduced update. This also applies to any degree-$d_m$ polynomial in $C$ taking value one at one.

Expand $C^{k_0}=\mathbb E\,T_{|X|}^{\rm Ch}(2C-1)$ where $T^{\rm Ch}$ denotes first-kind Chebyshev and $X=\operatorname{Bin}(2k_0,1/2)-k_0$. This follows by expanding $\cos^{2k_0}(\theta/2)$. The contractions beyond degree $d_m$ cost at most $2\Pr(|X|>d_m)\le4e^{-d_m^2/k_0}$ by $\cosh(v/2)^{2k_0}\le e^{k_0v^2/4}$. The zero mode of $B$ is constant since the two retained sets are disjoint and the probability is equivalent to product Haar. It is absent by centering. The high interval costs at most $(1-b_N)^{k_0}\le N^{-8}$. Finally $d_m/d\ge7/8$ as $d\ge N/24$, so $8(d_m/d)^2\ge49/8>6$.

A centered correction $v$ of this type with $\langle Z,v\rangle_H=0$ changes the filtered scalar by at most the right side of (16). This covers invisible Ward terms **after** conditioning, provided they satisfy the prefix support. A divergence inside the original ball vanishes there identically. More generally for an unfiltered divergence whose centered predictor is used, its signed pairing is unchanged by the predictor if the cuts are exterior. One must verify the support of that predictor separately. Equation (12) concerns the pairing against $Z$, not differentiation of the radial spectral projector.

### The finite cutoff budget on the whole schedule

For (3) the following explicit version of R (24) suffices. Put
$$
 E_{\rm mark}(t,N)=
 \frac{6\cdot10^{12}(1+t)^8\exp(19.34t-5J_N)}{(J_N+1)^3},
 \qquad \epsilon(t,N)=5N^{-8}+E_{\rm mark}(t,N).
$$
Then
$$
 \|\Pi h^\circ-U_N\|_H\le\epsilon(t,N),\qquad
 \boxed{\sup_{i,t,s} N^4\epsilon(t,N)<2\cdot10^{-6}}
 \quad\text{for every dyadic }M\ge2^{22}.                    \tag{17}
$$

Here is the accounting. Use (16) on $S_s(h)$, whose norm is at most one, and contraction on $S_s(h)-S_s^{<}$. For clarity, R [§5 (20)–(23)](WILSON_RECTANGULAR_CROSSING_AND_TERMINAL_HISTORY_20261227_B5E59E_6F42.md#L300) gives the following bound **before** dropping inverse dimensions. At one marked plaquette delete only its normalized weight $w_t$. Conditional on the other links the four bonds now draw independently with translates of tilts $\kappa_i\le5t$. Write $z_p$ for the mean of the deleted weight in this conditional law. In the actual numerator $w_t$ cancels exactly. Each index $j$ costs at most
$$
 z_p^{-1}(j+1)|R'_j(t)|\, (j+1)\prod_{i=1}^4 R_j(\kappa_i).
$$
Use $(j+1)R_j(z)\le32(1+z)^{3/2}\exp(2z(\cosh a-1)-aj)$ at $a=3/4$ on the four levels, and the analogous bound with 320 at $a=2$ on $(j+1)|R'_j|$. The underlying estimates are the positive Laurent coefficient bound and the character product rule in R. This leaves $(j+1)^{-3}$. The exponential cost is at most $17.34t-5j$ and $320\cdot32^4\cdot5^6/(1-e^{-5})<6\cdot10^{12}$. Keep $(J_N+1)^{-3}$ in the geometric tail. The actual exterior marginal contains $z_p$ once. As in R (23), $z_p\ge e^{-4t}$ and $\mathbb E z_p^{-1}=Z_{\rm del}/Z_{\rm all}\le1$ by the positive temporal character insertion in an axis of this face, including spatial half weights and endpoint gauge averaging. Thus $\|z_p^{-1}\|_2\le e^{2t}$. The additional exponent is two. Conditioning again, centering and summing $24/48$ costs at most one. This proves the marked bound with all normalizers intact.

To verify uniformity put $x=i\log2$, $y=2+x$. Then
$1+t\le(1/2+c+pc/e)y<(3/4)y$, $19.34c<3.6$ and $19.34cp<2$. Also $J_N+1\ge26$ since $\log2>.69$. Therefore
$$
 N^4 E_{\rm mark}\le
 \frac{6\cdot10^{12}(3/4)^8 e^8 y^{10}e^{-.4y}}{26^3 M^4}
 \le \frac{6\cdot10^{12}(3/4)^8\,25^{10}}{7\cdot26^3 M^4}
 <1.51\cdot10^{-6}.
$$
The maximum in $y$ is at 25 and $e^2>7$. Adding $5/N^4$ proves (17). No late-rung threshold has been substituted for the bound at $i=0$.

### The actual signed obstruction

Together (2), (6) and (17) give the **same single error**, in either representation,
$$
 \left|\int_I\mathcal R_N\,dt-\frac{G(A(u))-G(A(l))}{192N^4}\right|
 =
 \left|\int_I\mathcal R_N\,dt
 -\frac1{12}\int_I\frac{\mathbb E_F Y_0-\mathbb E_H Y_0}{\sigma}\,dt\right|
 \le\frac{2\cdot10^{-6}w}{N^4}.                            \tag{18}
$$
No additional history or band costs occur in this route. Formula (5) has zero cost. If instead comparing $U_N$ with $-\Pi T_s S_m(Y_0)/12$, use (7), (15) and (16) on $S_m(h_*)$ of norm at most one, adding $5N^{-6}$ pointwise ($5N^{-8}$ for $m=s$) to (17). This comparison keeps the original masks. R's longer lag $n_*/16$ and its weighted bands have not been used in (18).

For explicit endpoints one has
$$
 .36232<G(.10)-G(.035)<.36234,\qquad
 .31696<G(.09)-G(.035)<.31699 .
$$
For example bound $\exp z$ by the degree-eight sum and that sum plus $z^9/(9!(1-z/10))$, take square-root brackets by integer squaring at mesh $10^{-10}$, then the alternating arctangent series through powers 11 and 13. Since $w<1/6$, (18) bounds the absolute **signed integral** by $.001888/N^4$ throughout the strip, and by $1/(600N^4)$ if the upper defect never exceeds $.09$. On a complete crossing
$$
 \boxed{\displaystyle N^4\int_I\mathcal R_N\,dt>.001886,
 \qquad
 N^4\int_I\frac{\mathbb E_F Y_0-\mathbb E_H Y_0}{\sigma}\,dt
      =\frac{G(.10)-G(.035)}{16}>.022645 .}                  \tag{19}
$$
To bound (3) by the requested ceiling it suffices to bound the second normalized integral on the left by $.019996$ since $12\cdot2\cdot10^{-6}w<.000004$. This is a signed **difference of angular alignments** of the same local rule under two physical periods. The endpoint calculation yields the power $N^{-4}$ on a strip by itself. It cannot give the strict coefficient on a complete crossing.

The gap above the requested ceiling on such a crossing is greater than $.000219/N^4$. In particular consider adding to the input of (3) any centered first-range correction $v(t)$ supported through $s+2$ and invisible to $Z$ before filtering. To lower that integral to the ceiling, (16) forces
$$
 \int_I\|v(t)\|_H\,dt > .0000438\,N^4 .                      \tag{20}
$$
For support through $m+2$ as in (16) the same lower bound holds with $N^2$ in place of $N^4$. This applies to sums with the norm taken **after** cancellation. For example the entire exchanged difference in (15) has integral of its norm at most $w$. A current added after the radial operation and before $\Pi$ must instead pay at least $(.000219/N^4)^2/\int_I\mathcal E\,dt$ in joint endpoint norm squared by (12) if it is to change the integral by this much. If modifying a predictor before the filter by a visible Ward insertion, first subtract its error in (16) from the required scalar change, take the positive part and then use (12). These are obstructions to specified proof strategies conditional on the change they would need. They do not assert that a first failure exists.

There is an exact optimum for this last filtered scalar problem as well. Let $\mathcal L_m$ be the closed space of centered retained-prefix functions in (16) orthogonal to $Z$, and let $P_{\mathcal L_m}$ be its orthogonal projection. Put $\Gamma_m=P_{\mathcal L_m}T_s P Z$. A prescribed nonzero integrated change $b$ by additions from $\mathcal L_m$ has least integrated squared norm $b^2/\int_I\|\Gamma_m\|_H^2\,dt$, impossible if the denominator vanishes. Indeed the functional is $-\int_I\langle\Gamma_m,v\rangle_H\,dt$, attained at a constant multiple of $\Gamma_m$. The projection is measurable by conditioning on the prefix, removing constants and the centered projection of $Z$ there if nonzero. By (16) the denominator is at most $25wN^{-16}$ for $m=s$ and $25wN^{-12}$ in the wider range. This sharp variational statement allows arbitrary invisible prefix corrections, so restricting to actual Ward insertions cannot lower its cost.

### Comparison with the new exterior estimate

The exterior session's [two-generator paper (1), §§3 and 5](../III_WilsonCube_TwoGeneratorsAndTheSignedReturn_20261227_23797073A7F5.md#L86) at `d3de21a510` reports the improved variance $V_m\lesssim t^{-34/9}$ once $m\gtrsim t^{2/9}$. Its two side tuples use $N_*=2N$, all sides divisible by four, $t$ sufficiently large, $t$ at most the shortest side and $t\le j_*+1$ with $j_*=\lfloor\log_2(2N)\rfloor\ge30$. These hold on sufficiently late steps of the present schedule. This is an additional paper input. Equations (5)–(20) do not depend on it.

To compare its actual spectral window take $s=\lfloor t^{1/8}\rfloor$, $X=t s^4 S_s$ and heat time $\tau=2/b_N=k_0/(4\log N)$ in its $B=1-PQP$ convention. This time is of order $N^2/(\log N)^2$ and exceeds $2\exp(t^{5/6})$ eventually since $t=O(\log N)$. Its reported bottom mass $F_B(2/\tau)\lesssim t^{-7/9}$ bounds the squared norm on $(0,b_N)$ for $X$. By contraction and (17) this gives
$$
 \|U_N\|_H\ \lesssim\ t^{-7/18}/(t s^4)+ E_{\rm mark}(t,N)
 = O(t^{-17/9}) + O(E_{\rm mark}(t,N)).
$$
No Poissonized lag was equated with $k_0$. Only a spectral interval for the same $B$ was used. Its signed second difference does not by itself give the bottom mass. The $t^{-17/9}$ improves the previous $t^{-5/3}$ but does not pay $N^4$. In contrast, for the **projected** change on moving the collar the error in (16) is already below that scale. This is consistent with the entire missing signal remaining on $S_m$.

## 7. What would reach the physical spectrum

A proof of the requested ceiling for candidate crossings on every step of **one** such base suffices. Uniformity over all larger dyadic bases is stronger. At the first step the left coupling is $.32957$. The common-size argument in [the signed paper §5.1](WILSON_SIGNED_WINDOWS_AND_TRANSFER_PURITY_20261227_615C4A_6F42.md#L270) uses the centered bound $804/10000$ inside [#2882:1514–1546](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1514) to get $A(t,2)\le1549/10000$ there, followed by fixed-coupling doublings. It gives $A(t,M)\le49/6250$ for dyadic $M\ge512$ in that initial interval. The existential conclusion of #2882 alone does not specify this common size.

If all previous right endpoints have $A<.10$, then the next left value at its doubled size is at most $.035$ by [#2850:872–905,922–934](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L872). A first right endpoint at or above $.10$ forces a complete crossing by continuity (first arrival at $.10$, last preceding visit to $.035$). Equation (19) would contradict the requested ceiling. This step is still conditional, including for failures at bounded $i$ as the base grows.

Under that ceiling we would have, at each **fixed** $t_i$,
$$
 A(t_i,2N_i)\le.035,\quad A(t_i,4N_i)\le49/6250<1/80 .
$$
This is [#1501:122–141 ColdSchedule](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L122) with base $4M$, intercept $2c$, errors zero. Its positive signed windows follow by continuity of the raw balance at each of those centers ([#1501:79–120](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L79)), choosing widths at most $1/(i+1)$. There is no averaging of a normalized defect with the wrong tilt. To keep $a_i$ unchanged use reference length $4\ell$ with base $4M$.

### A conditional dyadic transfer rate with the actual spare margin

For clarity, the smaller numerical defect above gives an explicit paper rate directly. Put $L_j=2^j(2N_i)$ and use the time transfer $K_j$ at $t_i$ on spatial side $2L_j$. By #2850,
$$
 A(t_i,L_j)\le (5/32)(28/125)^{2^j}.
$$
Normalize $T_j=K_j/\lambda_{0,j}$ by its own simple top, and $Q_j=1-|\Omega_j\rangle\langle\Omega_j|$ by its unit positive eigenvector. In the positive gauge-invariant sector let $x_j=\operatorname{Tr}(Q_j T_j^{L_j})$. Since $\operatorname{Tr}T_j^{2L_j}\le1+x_j$, the defect is at least $\log(1+x_j)$. Thus $x_j\le2A(t_i,L_j)$ and for every integer $n\ge0$,
$$
 \|T_j^n Q_j\|\le(28/125)^{n/(2N_i)}
     =\exp[-a_i n\log(125/28)/(2\ell)] .                     \tag{21}
$$
Zero modes can be included with no change. The same bound follows on both sides of a vacuum matrix element by Cauchy–Schwarz with the vector norms. This argument permits the spatial slice to change with $j$ and uses only fixed-coupling doublings. It does not infer all-time spectral support from a single periodic correlation.

For an iterated passage first let the temporal period tend to infinity for fixed $i,j$ and fixed word separations (trace tail from the simple top), then take a compatible thermodynamic limit $j\to\infty$ at fixed $i$, then $a_i\to0$. For a simultaneous passage one needs the errors of those replacements to vanish for each normalized word sum. In either case suppose Gram matrices, overlaps with the unit vacuum and the matrix elements at $\lfloor\tau/a_i\rfloor$ converge for a common family of gauge-invariant positive-time words and finite linear combinations, to a strongly continuous positive self-adjoint contraction semigroup $e^{-\tau H_{\rm phys}}$ in an independently reconstructed space, with the same invariant vacuum. Require the projected words to span a dense subspace of its vacuum complement. Then (21) passes on that span to the diagonal quadratic-form bound $e^{-m\tau}\|v\|^2$ with $m=\log(125/28)/(2\ell)$. By boundedness and positivity it holds in norm on the complement. Spectral projection below $m$ there is zero, so there is no second vacuum there. A nonzero positive-norm centered limiting state is needed to exclude collapse. Full Euclidean covariance, OS positivity and regularity, operator normalization, contact and field identities, and identification with the desired continuum theory are additional requirements. See [the transfer paper §§5–9](WILSON_TRANSFER_FROM_PERIODIC_TRACES_TO_PHYSICAL_ENERGY_2026-12-27_C51D01_6F42.md#L285).

Separately the **source** conclusion [#781:122–170](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean#L122) is $\log(20/17)/(4\ell)$ at the enlarged base and reference length, conditional on its specified OS data, signs, strict subsequence and convergence of one continuous gauge-invariant family with cell reflection, time shifts, shrinking physical localization and subexponential bounds for all orders, labels and off-diagonal tests. It uses $K(i)\ge i$, $K(i)\to\infty$ for the number of infrared doublings ([spacing and sides:152–153,437–440](../LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean#L437)). Equation (21) has its own matrix-element hypotheses for passage to the limit. [#2908:1326–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1326) still asks for annular bounds, row and normalization inputs, pair steps, joint variance, reflection, rotation, Ward, charge and expansion hypotheses. The conditional spectrum calculation does not supply them.

## 8. Verification and next test

I checked the cited sources against the direct imports through `74fbb78568651fed0e948cd3e9a4370672309069`. The added [#2914:15–35](../LEAN/aperanton/Aperanton/KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D.lean#L15) concerns a repaired block kernel. The second-interval prefix calculation reported in the body of `74fbb78568` explicitly retains a conditional mirror estimate. Neither provides (19)'s missing signed upper bound. I also checked the [physical cuts paper §4](III-WILSON-PHYSICAL-CUTS-AND-CONDITIONAL-NOISE-01A2B687.md#L120). Its two-plane norm and the conditional variance paid on a redraw are distinct from the scalar signed test here.

I verified the numerical brackets in §6 by integer rational arithmetic with the indicated series remainders, and separately checked the character prefactor and the two probability lower bounds in §4. The difference of the two endpoint angles in (19) lies strictly between $.362326186028$ and $.362326188070$ by those rational enclosures. The change from `74fbb78568` through `d3de21a510` left the direct import list and its modules unchanged.

The prior pair of papers at `fb1f1b4a35` and R at `ea9f0a7d60` are unchanged. Their file guards concern paths and text. The earlier shared-slot request timed out after 540 seconds before Lean started. This paper is a manual proof with arithmetic and source checks. No new Lean compilation or axiom audit is claimed.

The immediate test is the signed integral of $Y_0$ in (18) with the $0.019996$ budget. A calculation using neighboring loops must keep the common bond frame and the variable weight $D_t(r_e)/(36-r_e^2)$ inside the expectation. A transport proof must act on the joint endpoint term in (12), or directly on the differences of the scalar transfer diagonals, and retain the residual after any correction. The self terms, independent endpoint motions and the exchanged interior have been accounted for. The paired response of the retained angular field at the two periods remains open.
