# Testing both signed ends of the Wilson strip by smooth near-wall functions

27 December 2026, III. Source cut b25fb5cf57f56d1918dbdc6b5bde393e201d726e. Paper proofs. A test of the original unsmoothed prediction can be moved inside the strip at a squared gradient cost at most $144\beta/(2r-3)^2$. A second, positive construction pays a relative entropy cost at most $80\beta/(r-1)$ and works on small events. The estimates do not require a lower bound on the first positive eigenvalue. The small-current estimates on the signed force are still open.

## 1. Which divergence

For a fixed deterministic finite graph incidence $D$, with $D^*$ its adjoint in fixed weighted Euclidean spaces, suppose $F=D^*G$ with $G$ square integrable. At any one probability law and for one common observation $\mathcal H$, set $B^\circ=E[B\mid\mathcal H]-E B$. Then $F^\circ=D^*G^\circ$. Write $\Pi$ for the $(0,\alpha]$ projection of $D^*D$. By duality, pointwise almost surely,
$$
 \|\Pi F^\circ\|^2\le\alpha\|G^\circ\|^2,\qquad
 E\|\Pi F^\circ\|^2\le\alpha E\|G-EG\|^2 .
$$
Indeed $\|D\Pi v\|^2\le\alpha\|v\|^2$. The last step uses conditional Jensen. Fixed boundary vertices that can take flux change the adjoint and kernel. If different coordinates use different records, an edge appearing with opposite signs can have different conditional means at its two ends. A stopped record is permissible as a *single* observation. A random incidence would require, at least, a new argument for the unconditional center.

There are two problems with identifying that calculation with the heads.

* The physical charge is the **sum**, precisely the pairing with the spatial constant vector. A periodic spatial divergence, or the divergence of interior edges with no boundary flux, has zero such pairing. The actual force fails this identity. In the notation below, freeze every link except $q=U_1(x)$ and $z=U_l(x+\hat0+\hat k)$ at one core site. Only the upper magnetic term based at $x$ reads both. Electric uses of $q$ have bases $x,x-\hat0$, and a magnetic use of $q$ and $z$ in the same face is impossible by their different times. For F112, $q$ can occur elsewhere also as a magnetic factor. Those are one-variable terms in this test. With the frozen links equal to one, the mixed term of the total is $-8\epsilon_i\lambda_i\,\mathrm{Im}\,q\cdot\mathrm{Im}\,z$. Its rectangular difference on $q,z=\pm\mathbf i$ is $-32\epsilon_i\lambda_i$. The crossing, other origins and deterministic centering terms have zero difference. By continuity the failure holds on open sets of positive normalized weight at every finite tilt. For arbitrary fixed complements the two imaginary parts in the bilinear form have orthogonal changes of quaternion coordinates, as [shown for the pair](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L740). The test varies internal links, never a prescribed exterior. Even a putative boundary flux supported in a fixed-width outer band fails this test deep in the core. Allowing nonlocal flux leaves the entire net charge to be paid. This argument concerns the latent field. It does not give a lower bound on a wall projection.
* The relevant operator is $K=d_\mu^*d$ on **functions of the joint strip configuration**. Here $d$ is differentiation on a product of round three-spheres. It is not a spatial incidence on an array of site labels. It has the global constants as its kernel. For centered $h=d_\mu^*j$ weakly, the analogous configuration-space estimate $\|\Pi_{(0,\alpha]}(K)h\|^2\le\alpha\|j\|^2$ follows by the same dual argument in the form domain. Global centering removes the zero coefficient, with no control on the positive ones. For a full-density divergence, testing against strip functions gives the marginal divergence of the conditional retained components of the current, by integration by parts on the full closed product. This is at a fixed tilt before selecting a record. No conditioning on a chosen branch, truncating the sphere, or discarding the derivative of a density is involved.

## 2. The law on which we test

Use the [two experiments](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L5) at df0ea6e405bd43d2cd5175c3a74df9ef4d5a0840. The conventions come from [raw_eq](Aperanton/ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D.lean#L59), [boxTilt](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L704) and [the outside predicate](Aperanton/UVCompositeOperatorLocalization4D.lean#L371). For F112 use $(k,l)=(1,2)$ and for F123 use $(2,3)$. In a translated core $V=[0,\lfloor R/2\rfloor]^4$, let
$$
 E=8\,\mathrm{Im}\,U_{01}(x)\cdot\mathrm{Im}
 (U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)),\quad
 S_i=\epsilon_i\lambda_i\sum_{x\in V}(E(x)-\mathsf W E(x)),\quad
 \lambda_i=32R/c_{h_i}.
$$
All signs are free. $\mathsf W$ is the periodic Haar probability tilted by $2\beta\sum_p\mathrm{Re}\,U_p$ with its one partition divisor. Use $dP_u=e^{uT}dP_0/P_0(e^{uT})$, $X=T-P_uT$, $0\le u\le1$. On the torus $P_0=\mathsf W$ and $T=\sum_i S_i$. In the mixed comparison take the product of ordinary normalized fillings at prescribed $y_i$ outside radius $\lfloor4R/5\rfloor$, $\Delta_i$ the crossing exponent at $y_i$ minus that at the sign's maximizing $y_{*i}$, and $T=\sum_i(S_i-\Delta_i)$. Relative to ordinary fillings at the maximizers this uses $\sum_i[u S_i+(1-u)\Delta_i]$ with a fresh denominator. It is the original path read backwards. The data and pins are fixed throughout that interpolation.

Take the constants and positive $c_h$ before an arbitrary fixed nonempty finite ordered tuple of length $n$ and $0<\delta\le r_{\rm UV}$. Take the common sufficiently late cutoff for those data, $R=\lfloor\delta/(16a_m)\rfloor$, $4\mid N$, $N>8R+8$, $a_m d_\infty(z_i,z_j)\ge\delta/3$ for distinct indices, and $\beta=(11/(6\pi^2))(\log R+(51/121)\log\log R)+O_\delta(1)$. Uniformity is in placements, signs, parameter and allowed pins. Repeated labels cause no change.

Set $a=\lfloor3R/5\rfloor$, $i_0=\lceil R/14\rceil$, $i_1=\lfloor R/12\rfloor$, $w=i_1-i_0\ge R/100$ eventually. Vertex depth is $\min_i|d_\infty(x,z_i)-a|$. Keep all links with **both** depths in $[i_0,i_1]$. A link has index its lower depth minus $i_0$. The wall $Y_j$ consists of all tangents at depth $i_0+j$, both sides of every collar together. Let $\mu=p\,dU$ be the normalized strip marginal of $P_u$, $dU$ product Haar. Denote conditional expectation given $Y_0$ by $P$. For $A$ supported in the far regions, in particular $X$ and $X^2-P_u X^2$, write $h=E_u[A\mid\text{strip}]=E_u[A\mid Y_w]$.

Here the whole vertex set of a face has coordinate values among two consecutive residues in each coordinate. Its sup diameter and thus its depth span are at most one even at a periodic join. An omitted link with lower depth below $i_0$ can touch only retained tangents at $i_0$ and omitted links of the same low type. An omitted link with upper depth above $i_1$ has the corresponding high property. No path of omitted links via faces changes type. The source and crossing factors touch only the high region since $a-i_1>\lfloor R/2\rfloor+3$ and $a+i_1<\lfloor4R/5\rfloor-2$ eventually, and separation exceeds $5R$. Thus the integral over each omitted component contributes a factor on just one end. The periodic high component may touch all outer origins at once, and the central region can couple both sides. This proves the assertion about $h$ and gives a density factoring over single indices and consecutive pairs. See [the attachment argument](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L153). No factorization over origins or within one depth is required.

## 3. Two conditional resolvents

Divide the indices by parity, $d_i$ the partial gradient and $K_i=d_i^*d_i$ for parity $i=0,1$ with the actual adjoint. At a fixed opposite parity the fiber law has density $p(z_i,z_{1-i})/\int p(t,z_{1-i})\,dt$. Even the two end potentials are included. For $b>0$ set $R_i=b(b+K_i)^{-1}$, $J=(R_0+R_1)/2$. These preserve constants and the law, are Markov and are positive self-adjoint contractions on $L^2(\mu)$. Indeed use the fiber heat flow for one exponential time of rate $b$, then average. Smooth positive densities on compact products give the closed weighted gradient form. For smooth data the resolvent solution is smooth also in the frozen variables. For example on the active Sobolev spaces $H^{s+2}\to H^s$, $b+K_i$ is elliptic and invertible by positivity and elliptic regularity. Its coefficients vary smoothly with the frozen parameters, and smooth inversion locally follows from the norm-convergent inverse series near each parameter. Increase $s$ for the derivatives in question. This uses no uniform-in-volume elliptic constant.

For every word $W$ in the two resolvents of length at most $w$, and any near test $v=v(Y_0)$,
$$
             \langle h,Wv\rangle_\mu=\langle Ph,v\rangle_\mu.            \tag{1}
$$
At fixed heat time the active indices have independent evolutions conditional on the opposite parity. A step on a function supported up to index $j$ extends that support at most to $j+1$. For $j<w$, pair one such step with $h$. If $w$ is frozen use invariance at the active indices. If $w$ is active, the input omits it, and its evolution is independent of the other active evolutions given opposite parity and time. The integral over the remaining active coordinates is stationary while $h$ stays fixed at the starting $w$ coordinate. Hence the step does not change the pairing. Iterate, using the **same time** across each step's active indices. The statement extends in $L^2$ by contraction.

For $i\ne j$ the mixed block $C_{ij}=d_i d_j\log p$ has pointwise operator norm at most $36\beta$. End factors give zero. Each retained-only face costs at most $2\beta$ per pair of distinct differentiated links in unit tangent directions by quaternion multiplication. Each link sees at most six faces of three other links each. Apply the row and column sum bound to the matrix of block norms.

Here the strip first allows $18\beta$, as follows. All retained-only faces touching a given link admit one common integer lift centered at the same origin. They stay on one side of radius $a$ and their radii are much smaller than $N/2-1$ and larger than two. This uses the disjointness through $a+i_1+2$, and is unchanged for a periodic seam. The index of an edge is the smaller of its endpoint depths minus $i_0$. Count incidences with links of **different** index on its six faces, including multiplicities.

* For a tangent at radius $t$, let $k$ be the number of transverse axes at absolute coordinate $t$. The two endpoints share all transverse coordinates. A direction with absolute coordinate less than $t$ cannot change the radius by a transverse step, since a different coordinate still attains $t$. For each tied transverse axis, one shift takes both endpoints to radius $t+1$. The other shift leaves both at radius $t$ if $k\ge2$. Thus there are at most $3k\le9$ incidences in this case. For $k=1$ even allowing all three neighbors in each of the two faces gives at most six. For $k=0$ there would be none.
* For a normal with radii $t,t+1$, the coordinate along the link has absolute values $t,t+1$ and every transverse coordinate has magnitude at most $t$. The larger-radius endpoint stays at $t+1$ in every transverse shift. The smaller one rises to $t+1$ in at most three shifts, one per tied axis. On the outer strip where depth increases with radius, the edge at the shifted larger endpoint (joining it to its pre-shift value) has the higher index. The opposite parallel edge has that index only on a rise, and the other neighbor contains the original smaller endpoint. The count is at most $6+3$. On the inner strip the depth ordering reverses. Only the transverse neighbor at the smaller endpoint can have higher index, giving at most six.

Every block at a single incidence has norm at most $2\beta$ as above. The same bound holds on transposed incidences. Block Schur therefore gives $18\beta$ on the whole mixed matrix, including coincident contributions added before taking norms. The derivative estimate uses the product of unit round metrics, with unit imaginary quaternions generating unit tangent vectors. It is the full trace that gives the two. This count requires the displayed geometry and retained-only face weights. It makes no claim on an arbitrarily punctured band, pinned internal links or additional likelihoods on its depths.

In fact a *weighted* Schur argument gives $c=12\beta$ without changing the metric. Give each edge a positive test number $s_e$ and bound the sum of $s_f$ over the incidences just counted by $6s_e$.

* On the outer side give tangents 30 and normals 45. For a tangent with one tied transverse axis the outward shift has both new vertices higher. Only the parallel edge has higher index. The inward shift costs at most three incidences. With more ties only the outward shift in each tied direction contributes, one incidence each. Thus at most four neighbors of weight at most 45 cost at most 180. For a normal all different-index neighbors are higher tangents, at most nine of weight 30.
* On the inner side give a tangent with at most one tied transverse axis 18 and the other tangents 30. Give a normal $30-5j$ where $j$ is the number of transverse coordinates attaining the smaller radius at that endpoint. Just $6-j$ transverse shifts keep the smaller endpoint's radius unchanged. Only those shifts can yield a higher tangent, one per shift. Thus its row is at most $30(6-j)$. For a tangent with a single transverse tie, the radially outward shift gives two normals of weight at most 30 and a parallel tangent of weight 18, since the shifted axis alone attains the new maximum. The inward shift can give just one higher parallel tangent, of weight at most 30. This totals at most $108$. For $k=2,3$ ties only the $k$ outward shifts contribute. The new parallel tangent still has weight 18. Both transverse normals have at least $k-1$ transverse ties at their smaller-radius endpoints. The row is at most $k(18+2(30-5(k-1)))$, respectively 136 and 174, both below 180.

Trimming off faces at the ends only removes incidences. For a check independent of the estimates above, use the symmetric matrix counting different-index incidences and the inequality $2|x_e x_f|\le(s_f/s_e)x_e^2+(s_e/s_f)x_f^2$. The resulting norm bound is six. Apply it to the symmetric dilation of the mixed block on the two parities, bounding the form by $2\beta$ times this incidence form on tangent vector lengths. This proves the claimed pointwise norm. Neither the number of origins nor the number of configurations is a multiplier.

Differentiating the resolvent in a frozen direction gives
$$
 d_i R_j v=R_j d_i v + b^{-1} R_j(C_{ij}\,d_j R_j v).                  \tag{2}
$$
Use a global orthonormal rotation frame on each frozen sphere. Its derivatives commute with the active frame. In $(b+K_j)R_jv=bv$ the derivative of $K_j$ is the negative of the mixed block times the active gradient. A frozen derivative of the log of the fiber normalizer drops only after the active derivative. $R_j$ on frozen components acts coordinatewise. Formula (2) retains the mixed Hessian.

## 4. A test with small gradient and the exact original pairing

Fix $2\le r\le w$, $\beta>0$, $m=r-2$, $b=2c/3$. Let $U_j$ be the Chebyshev polynomial of the second kind, $U_j(\cos t)=\sin((j+1)t)/\sin t$. Define
$$
 f_m(x)=\frac{U_{2m}(\sqrt x)}{2m+1},\qquad
 g=f_m(J)v,\qquad Zv=(R_1R_0+R_0R_1)g/2.
$$
This is a polynomial of degree $m$ in $x$ with value one at one. On $[0,1]$ its modulus is at most one by the sum of $2m+1$ unit phases, and $\sqrt{1-x}|f_m(x)|\le1/(2m+1)$. Thus $Zv$ is supported on indices through $r$, $\|Zv\|_2\le\|v\|_2$ and $\langle h,Zv\rangle=\langle Ph,v\rangle$ by (1), including the constant term. The polynomial need not preserve positivity.

For $a_i=\|(1-R_i)^{1/2}g\|_2$,
$$
 a_0^2+a_1^2\le 2\|v\|_2^2/(2m+1)^2,\qquad
 \|d_iR_i g\|_2\le\sqrt b\,a_i .
$$
The second bound uses $\lambda b^2/(b+\lambda)^2\le b\lambda/(b+\lambda)$. Since $\|(I-R_i)g\|\le a_i$, we get $\|d_jR_jR_i g\|\le\sqrt b(a_j+a_i)$ for $i\ne j$. By (2),
$$
 \|d_iR_jR_i g\|\le\sqrt b\, a_i+(c/\sqrt b)(a_i+a_j).
$$
Consequently the two derivative norms of $Zv$ are componentwise bounded by $\sqrt b/2$ times the matrix with diagonal $2+c/b$ and off-diagonal $1+c/b$ applied to $(a_0,a_1)$. Its operator norm before the scalar multiplier is $3+2c/b$. We have proved
$$
       \|dZv\|_2^2\le\frac{144\beta}{(2r-3)^2}\|v\|_2^2 .               \tag{3}
$$
Start with smooth near tests, then use density and closure. In (1) no comparison of transfer and configuration Laplacian projectors, shared eigenvectors or zero-mode subtraction in a different law is used.

For any centered far $h$, suppose a square-integrable field $j$ and scalar $\rho$ satisfy just
$$
   E_\mu[h z]=E_\mu[\langle j,dz\rangle+\rho z]                       \tag{4}
$$
for smooth tests through index $r$. Only components through $r$ contribute. Conditional expectations onto those indices suffice on the right, in the retained rotation frame. With $d$ the full strip gradient, (4) does not demand the equation at more distant indices. Then
$$
 \|Ph\|_2\le\frac{\sqrt{144\beta}}{2r-3}\|j\|_2+\|\rho\|_2 .           \tag{5}
$$
Indeed test (4) by $Zv$ and take the supremum. Alternatively, without (4), if $\Pi$ is the positive spectral projection through $\alpha$ of **this strip's** $K$, splitting $Zv$ at that cutoff gives
$$
 \|Ph\|_2\le\|\Pi h\|_2+
 \frac{\sqrt{144\beta}}{(2r-3)\sqrt\alpha}\|(I-\Pi)h\|_2 .
$$
The zero mode in the second term pairs to zero. This last bound alone has no gain for a large unknown low coefficient. Under (4) one can also bound that coefficient of the **shorter marginal** with its own $K_{\le r}$ by $\sqrt\alpha\|j\|+\|\rho\|$, testing (4) directly in its form domain. It is not legitimate to use the shorter equation on a general eigenfunction of the longer strip.

## 5. A positive test for exponentially small events

Here use $b=4c/3=16\beta$. Start from $v_0=v(Y_0)$, $0\le v\le1$, $q=E_\mu v$. Let $v_k=R_{i(k)}v_{k-1}$ with indices $0,1,0,1,\ldots$ in that order. Set
$$
 Z_+v=\frac1{r-1}\sum_{k=2}^r v_k.
$$
This test preserves $q$, takes values in $[0,1]$ and has (1)'s exact pairing. For smooth $v$ bounded below by a positive constant write
$$
 A_k^2=E_\mu[|d_{i(k)}v_k|^2/v_k],\qquad B_k^2=E_\mu[|d_{1-i(k)}v_k|^2/v_k] .
$$
The resolvent equation tested against $\log v_k$ gives
$$
 A_k^2=bE_\mu[(v_{k-1}-v_k)\log v_k]
 \le bE_\mu[v_{k-1}\log v_{k-1}-v_k\log v_k].
$$
Indeed the mass is fixed. Summing gives $\sum A_k^2\le bq\log(1/q)$.

There is a denominator trap in applying conditional Cauchy directly to (2). In the second term the gradient acts on $R_jv$ inside the average, so the corresponding denominator outside would be $R_j^2v$, not $R_jv$. Instead take $k\ge2$, $j=i(k)$, $i=1-j$, $f=v_{k-1}$, $z=v_k$, $a=d_i z$, $l=a/z$. Differentiate the resolvent equation and test against $l$. Componentwise integration by parts in the active variables gives
$$
 \begin{aligned}
 \langle (b+K_j)a,l\rangle
 &= b\int z|l|^2+\int z|d_j l|^2+\tfrac12\langle K_j z,|l|^2\rangle\\
 &=\tfrac b2\int (f+z)|l|^2+\int z|d_j l|^2\\
 &= b\langle d_i f,l\rangle+\langle C_{ij}d_j z,l\rangle .
 \end{aligned}
$$
All integrals are under $\mu$. The first term on the last line is at most $b(A_{k-1}^2+\int f|l|^2)/2$ and the second at most $c A_k B_k$. Cancel the integral weighted by $f$ exactly. Thus
$$
 B_k^2\le A_{k-1}^2+(2c/b) A_k B_k .
$$
Let $A^2=\sum_{1\le k\le r}A_k^2$, $B^2=\sum_{2\le k\le r}B_k^2$. Then $B^2\le A^2+\tfrac32 AB$, so $B\le2A$. Convexity of $|x|^2/y$ proves
$$
 \int\frac{|d Z_+v|^2}{Z_+v}\,d\mu
       \le \frac{80\beta}{r-1}q\log(1/q).                              \tag{6}
$$
For measurable tests approximate by smooth tests on the near spheres in $[0,1]$ bounded below by a decreasing positive constant, converging in $L^2$. The outputs converge in $L^2$ by contraction. They are bounded in the gradient form domain by (6) since they are at most one. The weighted functional is lower semicontinuous by its supremum representation against smooth vector fields $W$ of $\int(2W\cdot dz-|W|^2 z)d\mu$ (truncate $dz/z$ and approximate in the weighted space). The gradient vanishes almost everywhere on a zero level. Take $0\log(1/0)=0$. This also justifies (4) on the new tests by closure, since the approximants use only coordinates through $r$.

## 6. What it would cost on the actual records

In the original [six layers](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L66) the prefixes are generated inside the central annuli, including the detours, with independent exogenous coins. A next visit is chosen without replacement before seeing the fresh link, and may stop predictably, separately at each $u$. No time derivative of the stop is used. Write $E_-$ for the true posterior at that prefix,
$$
 k_e(q)=\frac{\exp(2\beta q\cdot v_e)}{\int\exp(2\beta z\cdot v_e)\,dz},\quad
 p_e(q)=E_- k_e(q),\quad
 L_e(q)=\frac{E_-[X1_{G_e} k_e(q)]}{p_e(q)}-E_-[X1_{G_e}],
 \quad G_e=\{|v_e|>s_0\}
$$
where $v_e$ is the latent oriented sum of six detours, $s_0=1/10$ or $1/4$. These are free conditionals since the current field at $e$ has no likelihood from the prefix or the two far forces. A realized selection on unseen links is excluded. The full density $p_e$ remains in both pieces when $1_{G_e}=1-1_{G_e^c}$ is used. Given the near wall the score in both numerators may be replaced by $Ph$, $h=E_u[X\mid Y_w]$, by the component separation above. This identity is after averaging over the missing field at the appropriate law. The unflagged energy is exactly the stopped martingale projection difference between terminal and initial sigma fields. For initial independent coins or fixed data in the already normalized law, the initial score is zero. For pre-existing random observations subtract the initial projection in the isometry, and check separation afresh.

For a visit list $j$ let $D_j^2=E_u\sum_{\rm visited}\int p_e L_e^2$. The unflagged squared cost is at most $\|Ph\|^2$. For the complementary part each conditional increment is a difference of predictions of $(Ph)1_{G_e^c}$, so its squared cost is at most the second moment of that variable on the visit event. Predictability and no repetitions let us drop the visit event once per candidate. Write $\eta_j=\sum_e\|P_u(G_e^c\mid Y_0)\|_\infty$ on this candidate set. Then $D_j\le(1+\sqrt{\eta_j})\|Ph\|$. The [separate buffered estimate](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L260) uses
$$
 \eta_j\le640 n R^3 C_{.01} e^{-\beta(1089/50-2s_0-26s_0^2/25-.01)}.
$$
This tends to zero at fixed tuple and is different from taking a single rough threshold in the fixed-ball filling lemma below. Independently of that estimate one can retain the exact $\eta_j$.

Putting $r=w$ or any common $r\asymp R$ in (5), whenever $\eta_j\le1$ we obtain
$$
 \left(\int_0^1\sum_{j=0}^5 D_j^2\,du\right)^{1/2}
 \le\sqrt{24}\left[
 \frac{\sqrt{144\beta}}{2r-3}\left(\int_0^1\|j_u\|_2^2\,du\right)^{1/2}
 +\left(\int_0^1\|\rho_u\|_2^2\,du\right)^{1/2}\right].                 \tag{7}
$$
Here $j_u$ denotes a current in (4), unrelated to the list index. Use measurable choices or measurable upper bounds on the pointwise right side. There is just one joint near wall. In particular squaring the actual mixed current $j_I-j_O$ keeps $-2\langle j_I,j_O\rangle$ and the products of all slot contributions, with no support truncation. The same holds for the residual. There is no second subtraction of hidden variance, and no additional sum of overlapping radial bands. For a complete central contact the prediction norm itself costs at most (5) by screening. A contact angle argument needs the single-filling integrated norm strictly below $\pi$ or a separate endpoint estimate.

A sufficient integrated squared current cost in (7) is $O(nR^2/\beta)$ with integrated squared residual $O(n)$. The test does not give this price. Indeed on the shorter strip a constant current in configuration space cannot in general replace the derivative of the log marginal. Taking $j=0$ and $\rho=E_u[X\mid\text{indices through }r]$ merely asks for an intermediate prediction estimate. A global inverse or a bound on a single selected term does not pay (7).

## 7. Positive tests for both common-event prices

For a centered far input $h$ satisfying (4), $p>1$, $0<q\le1$, use (6) with $v=1_E$ on a near event of mass $q$. Weighted Cauchy and Hölder give
$$
 \frac{|\int_E Ph\,d\mu|}{q}\le
 \sqrt{\frac{80\beta\log(1/q)}{r-1}}\ q^{-1/(2p)}\|j\|_{2p}
                 +q^{-1/p}\|\rho\|_p .                                \tag{8}
$$
Indeed $\int Z_+v\,|j|^2\le q^{1-1/p}\|j\|_{2p}^2$ and similarly for $|\rho|$. This uses the entire original pairing. No small error on a typical record is used as an error on a rare record. In particular take $p=R$ and $q\ge e^{-\gamma R}$. If
$$
 e^{\gamma/2}\sqrt{\frac{80\beta\gamma R}{r-1}}\ \|j\|_{2R}
             +e^\gamma\|\rho\|_R\le l,                                \tag{9}
$$
then each one-sided tail of $Ph$ beyond $l$ has mass at most $e^{-\gamma R}$. Use the tail itself as $E$. Only a one-sided pairing is needed for a one-sided result.

Here is one way to keep the signed variance subtraction. Write $h_1=E_u[X\mid Y_w]$, $h_2=E_u[X^2-P_uX^2\mid Y_w]$, $M=Ph_1$ and $d_0=M^2-Ph_2$. Use $H=(1024/\min c_h+10^6)nR^5$, so $|X|\le H$ eventually by counting the $16$-bounded heads and the crossing faces. Take $b_v=nC_v/2>0$. For each real $t$,
$$
        P(2t h_1-h_2)-t^2=d_0-(M-t)^2.                                \tag{10}
$$
Test (9) on the **combined** centered input $2t h_1-h_2$ with $l=t^2+b_v/2$ at a deterministic net of $[-H,H]$ of covering radius $\sqrt{b_v/2}$ containing at most $2+\lceil 2H/\sqrt{b_v/2}\rceil$ points. If $d_0>b_v$ some such test exceeds $l$. This preserves the signed cross term at each fixed $t$ and makes no claim about differentiating the choice $t=M$. Currents at different net points need not be the same. A uniform bound for all these tests, all $u$ and signs, gives
$$
 \max_\epsilon\int_0^1 P_u[(d_0-b_v)_+]\,du
 \le H^2 (2+\lceil 2H/\sqrt{b_v/2}\rceil)e^{-\gamma R}.
$$
Indeed $d_0=P_u X^2-\mathrm{Var}_u(T\mid Y_0)\le H^2$. A separate use of (9) under $\mathsf W$ on $E_{\mathsf W}[O_\epsilon\mid Y_w]$ with $l=nc_o/2$ gives a positive part at most $H e^{-\gamma R}$. Here $O_\epsilon=\sum_i\epsilon_i\lambda_i(|V|\psi_i(z_i)-\sum_{v\in V}\psi_i(z_i+v))$, with $\psi_i$ the ordinarily centered head. It is a different far observable, with zero ordinary mean by translation.

These are exactly the two unsmoothed inputs of [the radius comparison (19)–(22)](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L309). With $K_0,K_o$ the respective positive-part bounds, $\chi=\min(1/2,1/H,b_v/(4H^3))$, the ordinary probability of any loss is at most
$$
  \frac{2^n\sqrt2 e^{b_v+1}}{\chi\sqrt{b_v}}\sqrt{K_0}
        +\frac{2^{n+1}}{nc_o}K_o .
$$
The comparison works with the exterior of the union of link-base balls at radii $R+j$, $0\le j<R$. It uses the normalized exterior density $E_{\mathsf W}(e^{uT}\mid\mathcal O_j)/\mathsf W(e^{uT})$, both opposing signs in the first-loss test and a single nested exterior filtration for the radius maximum. In particular (9) at a common $\gamma>0$ before the tuple would yield every rate below $\gamma/2$ at fixed-tuple onset. No radius count is attached to the six lists in (7). The two positive parts are additional requirements, not consequences of the first-score second moment.

## 8. What the free-patch step pays

The count of changed straight references [at a fixed threshold](ManyChangesOfTheStraightReferenceInAnActualSignedWilsonAnnulus4D.md) needs a different estimate. Its one-face input is the **held** theorem [su2_rough_chance_le](Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L419), not a periodic marginal. The geometric input [exists_filling_inner](Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L399) identifies the two energies and calls [the graded mesh filling](Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean#L2782), with its small case at line 2602. The larger box reaches $2^{k+3}$ at inner scale $2^k$. The construction holds outside the inner links and pays a constant times the smaller of the shell energy and its four-fifths power. [The saving step](Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L283) uses the growth lemma with 1944 and 4096. [The transfer to all held outsides](Aperanton/AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D.lean#L809) uses the fixed gain and Haar neighborhood, losing a factor two in the exponent. For a fixed chord $\delta_*>0$, use the rough threshold $\delta_*^2$, gain $\delta_*^2/2$ and final exponent $\delta_*^2/4$. Choose the resulting ball radius $l$ and constant $C$ before volume, exterior and coupling. These constants are not asserted uniform as $\delta_*$ decreases.

For free links $T_f$ containing every required ball about the bases of the faces $I$, periods $>2l$, the actual mean at exterior $V'$ is
$$
 \frac{\int F(U) W(U)\,dU_{T_f}}{\int W(U)\,dU_{T_f}},
 \qquad W=e^{2\beta\sum_p\mathrm{Re}\,U_p}h_{\rm ext}(U).
$$
Use [the zero-sharpness conditional](Aperanton/AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D.lean#L370). For positive continuous extra weight with log variation at most $b'$ on each ball separately the probability of all chords less than $\delta_*$ is at least $1-|I|C e^{b'-\beta\delta_*^2/4}$ by the union bound. For an exterior-only multiplier, periods also at least two, a free link with all six faces in $I$, and $|I|C e^{-\beta\delta_*^2/4}\le1/2$, left translation at that link by $g$ maps the clean set to an event of probability at least
$$
 \tfrac12\exp[-6\beta(\|g-1\|+\delta_*)^2] .
$$
The free Haar product is invariant, the denominator is unchanged, and the new chords of the six faces cost at most $\|g-1\|+\delta_*$ each. A pin at that link invalidates the translation. This is for a fixed face set at each placement. For a growing count use disjoint local events measurable without reading another block and the posterior comparison of the cited count proof. This fixed-threshold estimate alone does not imply the sharp exponent in §6, a lower bound after conditioning on an arbitrary disclosed link, or failure of the signed current.

## 9. Remaining construction

The strongest conclusions here independent of a force estimate are (1), the mixed block bound and the two exact test constructions (3), (6). The deterministic lifts apply even to tests of all wall links simultaneously. For the projected force, (7) needs a quantitative current or another bound on its pairing. The current cost, before the net in (10), would have to see the actual conditional response, including the exterior scalar invariant under redraws that act only inside its held complement. The pressure change in a hidden pair, a positive count of altered paths and the transfer spectrum on a different space do not provide that scalar. Equations (8)–(10) give independently checkable sufficient budgets, still unproved for the two physical inputs. No uniform signed annulus estimate or continuum gap is claimed.
