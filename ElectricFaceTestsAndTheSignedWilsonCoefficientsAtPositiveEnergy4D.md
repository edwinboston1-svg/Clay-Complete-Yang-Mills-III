# Electric face tests and the signed Wilson coefficients at positive energy

27 December 2026. Manual paper calculation. Source cut 0c4807aa9895c1264069a864482baed0c6cb1d7a. The integrated lower bound below tests **extra observations in the core**. The separating walls have no such observation. I obtain a quantitative obstruction to estimating their coefficients by the norm left after conditioning on a magnetic parity. The actual low positive projection is open.

## 1. Two normalized experiments

Use [the walls and stopped experiment](IntegratedWilsonWallDensitiesAndTheLossOfSignedScalarsInDisjointChambers4D.md#L7) at b97fe71c22. Write $M=\lfloor R/2\rfloor+1$, $d=M^4$, $\Lambda=[0,M]^4$, $V=[0,M-1]^4$ in translated coordinates. At each origin $i$, with $(k,l)=(1,2)$ or $(2,3)$ and $\epsilon_i=\pm1$, put
$$
 A=U_{01}(v),\quad B=U_{kl}(v),\quad C=U_0(v)U_{kl}(v+\hat0)U_0(v)^{-1},\qquad
 E=8\,{\rm Im} A\cdot{\rm Im}(C-B),\qquad
 Y_i=\epsilon_i\sum_{v\in V} E(v).
$$
The force uses $\lambda_i=32R/c_{h_i}$, $S_i=\lambda_i(Y_i-\mathsf W Y_i)$. Compare [raw_eq](Aperanton/ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D.lean#L59), [transporter](Aperanton/IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean#L162), [core](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L477) and [boxTilt](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L704). All links have probability Haar reference. $\mathsf W$ is the ordinary periodic probability with exponent $2\beta\sum_p{\rm Re}\,U_p$.

Use $4\mid N$, $N>8R+8$, $R=\lfloor\delta/(16a_m)\rfloor$, $a_m d_\infty(z_i,z_j)\ge\delta/3$ for distinct indices. Take $\beta=(11/(6\pi^2))(\log R+(51/121)\log\log R)+O_\delta(1)$ as in the cited wall experiment. Constants and positive $c_h$ precede the fixed nonempty finite ordered tuple, repeated labels allowed, and $0<\delta\le r_{\rm UV}$. Take a common sufficiently late cutoff for those data, uniform in placements and all signs. The lifted cubes share no incident face. All integrations and projections are at finite cutoff.

For convenience run **both** paths in the direction of increasing core tilt $u\in[0,1]$.
$$
 dP_u= e^{uT}dP_0/P_0(e^{uT}),\qquad X_u=T-P_u T .
 \tag{1}
$$
Here and below $P_u f$ denotes expectation. On the torus $P_0=\mathsf W$ and $T=\sum S_i$. For prescribed outsides $y_i$ beyond $b=\lfloor4R/5\rfloor$, choose the sign's own maximizing $y_{*i}$ as in the wall paper. Let $\Delta_i$ be the crossing exponent at $y_i$ minus that at $y_{*i}$. Take $P_0$ the product of ordinary fillings at $y_i$, $T=\sum(S_i-\Delta_i)$. Relative to ordinary fillings at $y_{*i}$ this is exactly the normalized tilt by $\sum[uS_i+(1-u)\Delta_i]$. Thus $u=1-t$ and the score has opposite sign from the original mixed path. Both collar ends are included. No maximization property is used in the estimates. The exterior data in the mixed experiment are arbitrary, fixed in $u$. All $P_u$ are normalized before any expectation is taken. Put $H=(1024/\min c_h+10^6)nR^5$. The range of $T$ is at most $H$ eventually, since each crossing oscillation is at most $10^6\beta R^3$ by counting faces at the boundary. In particular $|X_u|\le H$ and $\int_0^1 P_u X_u^2\,du\le H$.

## 2. Endpoint control that survives all exterior weights

Condition on every link except the edges with both endpoints in one $\Lambda$. Then only the local $wY$ with $w=u\lambda_i$ changes the core, along with the fixed Wilson interactions. Write $Q=\sum_{p\subset\Lambda}|1-U_p|^2$. There are at most $6M^2(M+1)^2\le24d$ internal faces. Every mixed face has a boundary vertex, so there are at most $24\cdot8(M+1)^3\le1536M^3$ such faces. Their crossing log weight has oscillation at most $6144\beta M^3$. Drop it for comparison of **ratios**, paying that amount once. All bounds hold for the explicit normalized kernels at every outside. Mixtures use the actual exterior marginal of (1).

We have $|Y|\le8Q$. Indeed $8|{\rm Im}A\cdot{\rm Im}(C-B)|\le4(2|{\rm Im}A|^2+|{\rm Im}B|^2+|{\rm Im}C|^2)$ and the shifted magnetic face is counted at most twice. For $0\le w\le\beta/16$,
$$
 \log P_u[\exp(\beta Q/4)\mid{\rm outside}]\le1024d,\quad
 P_u[Q\mid{\rm outside}]\le4096 d/\beta.                         \tag{2}
$$
Here is the comparison including the normalization. After the crossing comparison, use time gauge along each column by rotating spatial links conditional on temporal ones. This is a Haar isometry and leaves the internal integrand unchanged. There are $m_s=3M(M+1)^3$ spatial edges. In the denominator restrict them to chord $\beta^{-1/2}$ about one. At radius $0<r\le1$ a unit quaternion cap has mass at least $b_0r^3$, $b_0=8/(3\pi^3)$, by integrating $(2/\pi)\sin^2\theta$ on $[0,r]$. Each internal chord is at most $4/\sqrt\beta$. Hence the denominator is at least $e^{-576d}(b_0\beta^{-3/2})^{m_s}$. In the numerator retain only the temporal faces in $e^{-\beta Q/4}$. There are $m_a=3M^2(M+1)^2$ independent Haar increments by successive changes along each spatial-link column. The one-link integral is at most $10\beta^{-3/2}$ by $2\sin(\theta/2)\ge2\theta/\pi$ and the Gaussian integral. Thus the log ratio is at most
$$
 6144\beta M^3+576d+m_s\log(1/b_0)+m_a\log10+\tfrac32(m_s-m_a)\log\beta.
$$
Use $m_s\le24d$, $m_a\le12d$, $m_s-m_a=3M(M+1)^2$, $\beta/M\to0$. Jensen gives the second inequality.

At $w\ge1024\beta$,
$$
 P_u[16d-Y\mid{\rm outside}]\le3d/8.                              \tag{3}
$$
A single feasible configuration suffices. In a fixed quaternion circle set the time links to one and the direction 1 angle at time $j$ to $-a_j/2$, $a_j=(-1)^j\pi/2$. Set the direction $l$ angle to $-\epsilon x_k a_j$ and all other angles to zero. The 01 angle is $a_j$, the $kl$ angle is $-\epsilon a_j$ (the direction 1 angle has no spatial difference even for $k=1$), and the upper magnetic angle is its negative. Thus $\epsilon E=16$ identically for both signs of both heads. These are actual edge assignments on the open cube, with no periodic extension or constraints on the held exterior. For a cap of chord $1/1024$ about each edge the variation of $E$ is at most $8(2\cdot4+4+6)/1024<1/4$ by telescoping unit factors. There are at most $32d$ edges, with combined Haar cost at most $768d$ in negative log. Since $Q\le96d$, the ordinary normalized probability of the caps is at least $\exp(-128\beta d)$ eventually, including the mixed faces. For this same ordinary conditional law write $p(w)=-\log E\exp[-w(16d-Y)]$. Concavity gives $p'(w)\le p(w)/w\le d/4+128\beta d/w$, as required. This bounds a mean at the endpoint. It gives no pointwise local susceptibility estimate.

## 3. A test of any retained scalar that still sees electric faces

For nonempty deterministic $J\subset V$ put $D_J=|J|^{-1}\sum_{v\in J}({\rm Re}\,A_v)^2$. No tangent derivative is taken in this definition. Use
$$
 1-({\rm Re}\,A_v)^2\le|1-A_v|^2,\qquad
 16-\epsilon E(v)\ge16(1-|{\rm Im}\,A_v|)\ge8({\rm Re}\,A_v)^2.
$$
At $u_-= \beta/(16\lambda_i)$ and $u_+=1024\beta/\lambda_i$ the change for $J=V$ satisfies
$$
 P_{u_-}D_V-P_{u_+}D_V \ge 1-4096/\beta-3/64\ge7/8.            \tag{4}
$$
Take $\beta\ge65536$ and $u_+<1$, eventual conditions only. The same endpoints give a drop at least $3/4$ for **every** $|J|\ge d/2$. At least $d/2$ individual sites have a drop at least $3/4$ by averaging, with that set possibly depending on both endpoint laws. No prescribed individual site is inferred from the average.

Let $\mathcal H_u$ be any jointly measurable family of records, possibly with independent coins, and $M_u=E_u[X_u\mid\mathcal H_u]$. Suppose the **same** $D_J$ is readable in $\mathcal H_u$ for almost every $u$ of this interval. Then
$$
 (P_uD_J)'=P_u[(D_J-P_uD_J)X_u]=P_u[(D_J-P_uD_J)M_u],\qquad
 \int_{u_-}^{u_+}P_u M_u^2\,du\ge {9\over4(u_+-u_-)}
   >{9\lambda_i\over4096\beta}.                                \tag{5}
$$
The first equality differentiates numerator and denominator in (1), justified by boundedness. The second uses measurability. Integrate, use $\operatorname{Var}_u D_J\le1/4$, then Cauchy in $u$. This proves an integrated cost and at least one parameter with cost at least $9/[4(u_+-u_-)^2]$. It proves no lower bound at every parameter or at every prefix. If the actual statistic changes with $u$, its derivative or its jumps must be charged separately. There is no differentiation of a moving stop. More generally, if $\delta_u^2=P_u\operatorname{Var}_u(D_J\mid\mathcal H_u)$, the same argument gives
$$
 3/4\le\tfrac12\sqrt{(u_+-u_-)\int_{u_-}^{u_+} P_u M_u^2\,du}
  +\sqrt{\int_{u_-}^{u_+}\delta_u^2du\ \int_{u_-}^{u_+}P_u(X_u-M_u)^2du} .
 \tag{6}
$$
For the product fillings, if all slots retain such tests, apply Bessel to their centered versions at each $u$ using independence under the full product. Sum only over the slots whose intervals contain $u$. This adds the lower bounds in (5), even when intervals overlap. The torus proof uses one slot at a time. Already at $n=1$ this grows as $R/\log R$.

In contrast every wall or stopped row record in §6 misses each core. Conditional densities on its internal edges are strictly positive everywhere. $D_J$ varies on open sets there, for instance by the two edge assignments in §2, and is not measurable from that record. On any one **fixed** exterior of the cube the very same change in (4) occurs by the conditional covariance with $\lambda_i Y_i$ inside that cube. Thus an order-one change can be generated inside the omitted region. Neither (5) nor a declaration that the force is centered gives the wall covariance.

## 4. Exact elimination on a magnetic parity

Take the direction $l$ edges of a chosen base parity incident to the source magnetic faces, independently in each cube. The parity uses all four coordinates. Call this set $L$, and denote all other links by $Z$. Each magnetic face in either time slice reads exactly one such link. No electric face or time transporter uses direction $l$. No Wilson face meets two chosen links. Consequently there are **exact** vector coefficients $b_e(Z)$ with
$$
 Y_i=\sum_{e\in L_i}b_e(Z)\cdot q_e,\qquad |b_e|\le32.
$$
Each incident signed summand is a real linear function of the unit quaternion or its conjugate, bounded by eight. There are at most two adjacent magnetic faces, each used at most twice. The real vector includes the sign. Let $v_e$ be oriented so $q_e\cdot v_e$ is the sum of the six real plaquette parts and put
$$
 a_e=2\beta v_e+u\lambda_i b_e,\qquad
 J(a)=\int e^{a\cdot q}dq,\qquad m(a)=\nabla\log J(a).
$$
At fixed $Z$, the $q_e$ have independent normalized densities $e^{a_e\cdot q}/J(a_e)$. The marginal on $Z$ contains every $J(a_e)$, the untouched Wilson weights, and for the mixed path the interpolated exterior interactions, all divided by their one total integral. The exact centered scalar is
$$
 M_u=E_u[X_u\mid Z]=G_u-P_u G_u,\qquad
 G_u=\sum_i\lambda_i\sum_{e\in L_i} b_e\cdot m(a_e)-\sum_i\Delta_i .         \tag{7}
$$
Use $\Delta_i=0$ on the torus. This identity includes the normalization derivative. It holds with auxiliary coins adjoined. A surviving stopped prefix has likelihood depending only on $Z$ and the coins. It cancels inside each conditional row and changes the distribution on $Z$ if that prefix is fixed. No distribution of selected prefixes is used in the following estimates. For each radius, either wall, every flag and every actual predictive kernel in §6, $X_u-M_u$ has zero pairing including multiplication by the flag and kernel. This follows by conditioning on $Z$ and the coins. The electric statistic is retained. The same endpoint obstruction applies even on integrating **all** direction $l$ links, though their joint conditional law need not factor.

## 5. How expensive is the remaining scalar in (7)?

There is an absolute $\eta>0$ such that, with $\lambda_*=\max_i\lambda_i$, for $0\le u\le\eta\beta/\lambda_*$ and all sufficiently late cutoffs,
$$
 P_u M_u^2\ \ge\ c\,d\sum_i\lambda_i^2/\beta^2,\qquad
 c=\frac{4e^{-24000}}{16\cdot2\cdot64^4}.                               \tag{8}
$$
This lower cost at every parameter in a **short** interval concerns the full retained scalar, unlike the integrated proof of (5). It uses the original probability before any selection by values of the observations. Here are the local derivative and probability checks.

**Derivative at a flat patch.** Choose a site $x$ at least 12 steps from the cube boundary, and let $D_j$ denote the unit left rotation of its direction $j$ link about a fixed unit imaginary quaternion. Consider $D_1D_k G_u$, the same directional derivative twice when $k=1$. Only terms within a sup cube of radius 6 matter. Indeed any changed row reads a Wilson detour or an electric and magnetic pair of unit faces on a unit cube. The other factors in that row read only unit cubes incident to the same edge.

At flat links and in the limit $\beta\to\infty$, $u\lambda_i/\beta\to0$, replace $m(a_e)$ by $v_e/|v_e|$ through two derivatives. To verify the limit, set $s=|a|$, $m(a)=a\,p(s)/s$. The axial Haar density is $(2/\pi)\sqrt{1-z^2}\,dz$ for $-1<z<1$. For the density tilted by $e^{sz}$, $E(1-z)^j=O_j(s^{-j})$ for $j=1,2,3$ by putting $r=1-z$ and restricting the denominator to $0<r<1/s$ for $s\ge1$. Thus $p(s)=1+O(1/s)$, $p'(s)=\operatorname{Var}(z)=O(s^{-2})$, $p''(s)=E(z-Ez)^3=O(s^{-3})$. This proves the claimed uniform $C^2$ limit on compact families of scaled vectors $a/\beta$ away from zero. No differentiation of a trace coordinate as a unit Lie tangent is used.

In an identity frame write $\partial_j^+ f(v)=f(v+\hat j)-f(v)$, and use scalar infinitesimal link angles in the common rotation axis. The variations of the electric and magnetic imaginary parts are $\partial_0^+ t_1$ and $D+\partial_k^+ t_l$, with $D(v)=t_k(v)-t_k(v+\hat l)$. Transporting the zero imaginary part adds no term. The linearized maximizing value of a selected $l$ link at $y$ from changing the direction $k$ angle is
$$
       t_l(y)=(D(y)-D(y-\hat k))/6.
$$
Indeed the adjacent $kl$ face variations have coefficients $-1,+1$ in that link, and the six squared face variations give diagonal six. Other selected links never enter that diagonal row. For a unit change at $x$ this gives $D=\mathbf1_x-\mathbf1_{x-\hat l}$. At the face based at $x$, precisely one of $x,x+\hat k$ is selected. Either choice gives magnetic response $1-1/6=5/6$, with no change on the adjacent time slices. The change of the direction 1 link gives electric values $-1,+1$ at $x,x-\hat0$, respectively. The two resulting products with the time difference of the magnetic response have the same sign. The mixed Hessian of (7), divided by $\lambda_i$, tends to $\epsilon_i\,40/3$ for 123 and to $\epsilon_i\,80/3$ for 112. In the latter case the two polarizations coincide. For 123 the possible magnetic response to direction 1 has zero pairing with the electric response to direction 2. All other second variations multiply a vanishing factor at the flat field.

The limit is the same at any flat patch. Gauge it to identity on the open cube by path transport, valid since elementary squares generate the path changes there. The law and scalar are covariant under the gauge change and both tangent axes are conjugated by the **same** rotation at $x$. This is a fixed change of frame for the derivative calculation. It is not a sample-dependent transformation of a pinned measure. By compactness of the finite patch, the two parities, heads and signs, choose $\rho>0$, $0<\eta\le1/16$, and $\beta_0$ so that if all patch chords are at most $2\rho$ and $0\le u\lambda_i/\beta\le\eta$, then
$$
             \epsilon_i D_1D_k G_u\ \ge 2\lambda_i
$$
for $\beta\ge\beta_0$. Otherwise a sequence tending to flat plaquettes and zero scaled tilt with $\beta\to\infty$ contradicts the computed limits. These are existence constants, independent of the tuple and of volume.

**From a derivative to a probability bound.** Choose one residue class of sites modulo 32 in each coordinate, within the above interior. It contains at least $d/64^4$ sites per cube eventually. Their radius-6 patches are disjoint. Write $L_u$ for the full smooth log density before marginalization. For either test direction,
$$
 |D_j^2 L_u|\le 10^4\beta,\qquad P_u|D_j L_u|^2=-P_u D_j^2 L_u\le10^4\beta.
$$
For the first inequality each link has six Wilson faces and at most 32 incident head bases (each is in a unit cube containing the edge). A head is a sum of two bilinear expressions of magnitude at most eight each with at most ten unit factors per expression. Differentiating twice costs at most $16\cdot10^2$ per base using the product rule, then $u\lambda_i\le\beta/16$. The second equality is Haar integration by parts. The same first bound holds for derivative along a path changing both links at speed at most one each, by the same count with twice as many faces and bases, using $24+64\cdot1600/16<10^4$.

Start where every patch chord is at most $\rho$ and both derivatives of $L_u$ have absolute value at most $1000\sqrt\beta$. For the latter requirement the union price is at most $.02$ per site. The sum of failure probabilities for the former over chosen sites of one cube is at most $4096d/(\rho^2\beta)$ by (2) and disjointness. Thus the sum of starting probabilities is at least half the number chosen eventually. These are events of the full law, with no claim about arbitrary pinned histories.

Take step $h=1/\sqrt\beta$. For 123 use the four corners with increments $0,h$ in each link. For 112 use $0,h,h,2h$ on the one link. All intermediate fields have patch chords at most $2\rho$ eventually. The signed rectangular difference of $G_u$ has magnitude at least $2\lambda_i h^2$ by integrating the mixed derivative, including the repeated-link case. Haar is preserved by each fixed translation. The log density drops by at most $24000$ at any translated endpoint from an allowed start, by Taylor with the preceding bounds (for $2h$ use the single-link path). This is a pointwise lower ratio, so the change of variables applies also to functions of $Z$ only.

After marginalization over $L$, condition on all the retained links except the one or two test links at each chosen site. The conditional kernel on these groups factors, since no remaining face or factor $J(a_e)$ meets two groups. The function $G_u$ is additive in the groups at this conditioning by the same support check. For a chosen site let $R_x$ be its group contribution minus its conditional mean. Subtracting that mean and all other groups leaves the rectangular difference unchanged. Cauchy bounds its square by four times the sum of the four translated $R_x^2$. Integrating over the starting event therefore gives
$$
      4\lambda_i^2 h^4 P_u({\rm start}_x)\le16 e^{24000}P_u R_x^2.
$$
The residuals are mutually orthogonal **under this one conditional product**, so their squared norms sum to at most $P_u M_u^2$. This proves (8), with room. In particular the loss in the retained norm on integrating over the short interval is at least
$$
            c\eta\, d\,\frac{\sum_i\lambda_i^2}{\beta\lambda_*}.
$$
There is a matching order upper bound there. By differentiating $P_uT$ and (2),
$$
 \int_0^{\eta\beta/\lambda_*} P_u M_u^2\,du
 \le\int_0^{\eta\beta/\lambda_*} P_u X_u^2\,du
 \le 65536d\sum_i\lambda_i/\beta+\sum_i\operatorname{osc}\Delta_i.       \tag{9}
$$
Thus the retained norm costs order $nR^5/\beta$ on this interval alone at fixed head normalizations. In contrast **every $R_x$ just used has zero coupling to a band test**, since all its test links lie strictly inside and the band test is measurable in the conditioning. For stopped tests the independent coins can also be held. This is a quantitative reason to remove these innovations, and a reason **against** reading their large variance as a lower bound on the spectral coefficients.

This obstruction to a norm estimate persists after subtracting the first grid. Use a second grid shifted by 16 in the first coordinate, with the same interior buffer. All combined radius-6 patches are still disjoint. Form both grids' residuals by conditioning outside **all** test groups in the marginal. Their conditional means are local, because the conditional density of a group consists only of factors meeting that group divided by the integral of exactly those factors. This is the same mean whether distant test groups were held or integrated. Each residual of the second grid is consequently measurable after dropping the first grid. Its pairing with $X_u$ equals its own squared norm, since it is centered given the other retained coordinates. Thus (8) also lower bounds the variance after the first grid is dropped, by Bessel on the second. More generally, for any record revealing the retained neighborhoods needed for a deterministic disjoint collection of these residuals one can charge their squared norms. The estimate by counting clean starts requires a positive density of such sites, or an independent lower bound on those particular starting probabilities. It does not justify selecting a grid in hindsight and pricing it as a deterministic one.

## 6. A single strip for the actual spectral coefficient

This alternative to a sum of narrow bands uses positivity of the weighted Laplacian on **all one-forms**, including nonexact forms. It gives a quantitative estimate of what can be dropped from a signed coefficient. No positive spectral gap uniform in the cutoff is used.

Let $a=\lfloor3R/5\rfloor$, $i_0=\lceil R/14\rceil$, $i_1=\lfloor R/12\rfloor$, $w=i_1-i_0\ge R/100$ eventually. At each $i$ use both tangential walls at sup radii $a\pm i$ for every origin together, denoted by $Y(i)$. Tangent means both endpoints on that level. Let $Y_0,Y_w$ be these joint observations at $i_0,i_1$. Keep the closed strips between those levels, including the connecting normal edges. Give tangents at $i_0+r$ index $r$ and normals between indices $r,r+1$ index $r$. Use the marginal $\mu$ of (1) on this entire product of unit spheres, integrating out all other variables.

The sup radii of the vertices of one face differ by at most one. A face abutting an end from outside reads the strip only through that end's tangents. The integrated components therefore give factors on index zero and index $w$, with no requirement of independence between the two radii at the **same** index, or between origins. Indeed the central annuli at $|{\rm radius}-a|<i_0$ do not touch the regions beyond the two far walls. Those latter regions contain all terms in $T$, including both crossing terms in the mixed case. The separating geometry is valid since $a-i_1>M+2$ and $a+i_1<b-2$ eventually. It follows that, for any bounded force $A$ supported beyond the far end, with $|A|\le U$,

### Attachments of every eliminated component

The source metric is [torusCoordDist and torusInfDist](Aperanton/RescaledOffDiagShellBound4D.lean#L278). Explicitly
$$
 \rho_i(v)=\max_{\mu=0}^3\min\{[v_\mu-z_{i\mu}]_N,[z_{i\mu}-v_\mu]_N\},
 \qquad [x]_N\in\{0,\ldots,N-1\}.
$$
Use [the triangle inequality](Aperanton/UVCompositeOperatorLocalization4D.lean#L245). By [Plaquette4D](Aperanton/LatticeGaugeModel4D.lean#L502), [shiftSite4D](Aperanton/LatticeGaugeModel4D.lean#L556) and [plaqReads](Aperanton/RegionConditionalExpectation4D.lean#L104), the endpoints of the four read links are $x+s e_\mu+t e_\nu$ modulo $N$ with $s,t\in\{0,1\}$ and $\mu<\nu$. At each coordinate the values on this **whole** set are contained in $\{x_j,x_j+1\}$. Each shorter cyclic distance is therefore at most one, even on a diagonal crossing two seams. This is why adding two edge bounds, which could give two, is unnecessary. For the minimum below, bound at the first vertex using the minimizer at the second and then interchange. Ties and changes of minimizer cost nothing. The minimum and the offset by $a$ are our strip labels built from the source metric.

For a vertex $v$ let $\rho_i(v)$ be torus sup distance from the $i$th origin and define
$$
        b(v)=\min_i|\rho_i(v)-a|,\qquad
        L(e)=\min_{v\in e} b(v),\qquad U(e)=\max_{v\in e} b(v).
$$
Here $b(v)$ is depth before subtracting $i_0$, distinct from the constant outer radius $b$ of §1. All vertices of any plaquette lie at torus sup distance at most one from one another (each coordinate changes by zero or one modulo the period). Each $\rho_i$, its absolute difference from $a$, and the minimum over $i$ are 1-Lipschitz. In particular $U(e)\le L(f)+1$ for **any** two links on the same face.

The closed strip retains **all** links with $L(e)\ge i_0$ and $U(e)\le i_1$. On this schedule this is exactly the joint strip already specified. Balls through $a+i_1+2$ about distinct origins have disjoint vertex sets since separation is at least $16R/3$. A retained edge cannot switch origins or jump the central interval of width $2i_0$. Its assigned index is $L(e)-i_0$. Even without this disjointness, the following path argument works for the closed strip of the minimum-depth function. It would require a fresh support check for changed interactions in any different geometry.

After the retained variables are fixed, join two omitted links if they occur together in an interaction. Connectivity is through **omitted links only**. Every omitted link has exactly one of the following two types.

* The central type has $L<i_0$. It lies in a single open central annulus, possibly ending on the boundary. Its face neighbors have $U\le i_0$. Every retained face neighbor must therefore have $L=U=i_0$. These are tangents at $a-i_0$ or $a+i_0$, all of weight one.
* The far type has $U>i_1$. Its face neighbors have $L\ge i_1$. Every retained face neighbor has $L=U=i_1$. These are tangents at $a-i_1$ or $a+i_1$, all of weight $e^{-\xi w}$. A deep interior component can meet only the inner tangents of its own origin. The periodic remainder can meet the outer tangents of **every** origin. No factorization over these outer tangents is used. In the held filling the exterior links are pins, leaving just the free part of this region.

A single link cannot have both types by its endpoint span. A face step between omitted links preserves the type by the neighbor inequalities. The transported head and both ordinary head terms have all vertices within $M$ of their own origin, hence all depths $>i_1$ eventually. Changes of the exterior crossing exponent have vertices at radii at least $b-1>a+i_1$ and also have depth $>i_1$ relative to the other origins. Constants in the centers and normalizers introduce no interaction edges. Consequently **every step** of any path through omitted links preserves type, including the steps from nonplaquette terms. This proves the attachment assertion by induction, even for winding paths. It is the retention of the entire intervening interval that rules out a chain stepping through consecutive depths.

More explicitly the integrated density is proportional to the product of the weights of all retained-only faces and, for each connected component, its integral of all factors meeting that component against product Haar on its omitted links. The preceding classification identifies the possible arguments of each integral, including the case of no arguments. Taking the log adds these terms. End terms have no mixed derivative across different depths, and their possibly nonzero **same-depth** blocks cost zero in the conjugation difference. Faces with only retained links have index span at most one and are paid below. Multiplication by independent coins changes nothing. We do not condition this marginal on a realized stopping event or multiply separate overlapping collar marginals. The two collars at one origin can communicate through the central component, and all repeated appearances of a layer are the same variables. The comparison on a subinterval uses a fresh closed strip with the same classification. A hole, a separated collection of retained depths with missing intermediate levels, or a joint likelihood coupling the central and far sets is outside this argument.
$$
 h=E_u[A\mid Y_w]=E_u[A\mid{\rm strip}],\qquad
 E_u[A\mid Y_0]=P h,\qquad P=E_\mu[\,\cdot\mid Y_0].
 \tag{10}
$$
Here $A$ denotes a test force, distinct from the electric plaquette notation in §§1–5. A smooth positive version of the marginal density $p$ exists by compact integration at finite cutoff. For either end the number of tangent coordinates is at most $L=10^6 nR^3$ (four directions on each of two shells per origin). Write $D=24\beta\sqrt L$. A unit tangent derivative of the log of a full Wilson row has norm at most $12\beta$ by six incidences. Differentiating an integrated density takes a conditional mean of that derivative. Differentiating a normalized expectation gives a covariance with that derivative. Hence $\|\nabla h\|_2\le DU$ and, for any smooth $v$,
$$
 \|\nabla P v\|_2\le\|\nabla_{0} v\|_2+D\|v\|_\infty,              \tag{11}
$$
where the subscript zero here refers only to $Y_0$. All these inequalities use the true density, including its end factors.

Put $K=d^*d$ on scalar functions with the round product metric and $L^2(\mu)$ adjoint, and $J_s=e^{-sK}$ in this section only (subscript $s$ denotes heat time, not the tilt). Explicitly $Kf=-p^{-1}\operatorname{div}(p\nabla f)$, and the evolution generator is $-K$. Since $\langle v,Kf\rangle_\mu=\int\langle\nabla v,\nabla f\rangle\,d\mu$, $J_s$ is self-adjoint and preserves $\mu$. There is no geometric boundary of the sphere product. The two spatial boundaries enter $p$ **before** the derivatives, including any correlations between the two strips. All operators below are formed separately at the given $u$, without commuting a derivative in $u$ past the heat operator. The semigroup preserves constants and positivity and contracts the sup norm by the maximum principle. For clarity the probability in (1) will still be indexed by $u$. For $0<\xi\le1$ put $s=w/(72\beta\xi)$. I obtain
$$
 \|P(h-J_s h)\|_2\le 2D U\sqrt s\, e^{-\xi w/4}.                 \tag{12}
$$

**Proof.** For one-forms use $\mathcal L=d^*d+dd^*$. Its quadratic form is $\|d\alpha\|^2+\|d^*\alpha\|^2\ge0$. We have $\mathcal L d=d K$, by $d^2=0$. In the decomposition by link cotangent factors, off-diagonal blocks are multiplication by the mixed Hessian of $-\log p$. For distinct coordinates, expand $dd^*$ with $d^*\alpha=-\operatorname{div}\alpha-\langle d\log p,\alpha\rangle$. The terms differentiating a different coefficient cancel those in $d^*d$ by commuting the two different coordinates. Differentiating the drift leaves precisely the mixed Hessian. The connection preserves each product factor. This also verifies that the diagonal differential operators commute with scalar weights constant on each link component.

Conjugate by the component multiplier $W_e=e^{-\xi r(e)}$. In the symmetric part of $W\mathcal L W^{-1}-\mathcal L$ each off-diagonal block is multiplied by $\cosh(\xi(r(e)-r(f)))-1$. Nonlocal end Hessians have **zero multiplier**, regardless of their magnitude. All remaining different-index blocks come from internal faces with index difference at most one. One mixed face Hessian has operator norm at most $2\beta$, since either oriented link occurs once and multiplication by unit factors is isometric. Each link has at most $6\cdot3$ other incidences counting repeats. The symmetric row and column bound is $36\beta(\cosh\xi-1)\le36\beta\xi^2$. Integration of the energy inequality for $WdJ_v h$ gives
$$
 \|\nabla_0 J_v h\|_2\le e^{36\beta\xi^2v-\xi w}\|\nabla h\|_2
       \le e^{-\xi w/2}\|\nabla h\|_2,\qquad 0\le v\le s.        \tag{13}
$$
This estimate uses positivity on $WdJ_v h$, which need not be exact. All operations follow on the smooth compact product by the heat equation, or by first starting at a positive heat time and taking it to zero.

**Check on the subtraction.** Put $\alpha=WdJ_v h$ and $A_{ef}=\langle\alpha_e,\mathcal L_{ef}\alpha_f\rangle_\mu$. This real matrix is symmetric by adjointness on smooth forms. The full calculation is
$$
 \begin{split}
 \tfrac12\frac{d}{dv}\|\alpha\|^2
 &=-\sum_{e,f}\frac{W_e}{W_f}A_{ef}\\
 &=-\|d\alpha\|^2-\|d^*\alpha\|^2
   -\sum_{e,f}\frac{(W_e-W_f)^2}{2W_eW_f}\,A_{ef}.
 \end{split}
$$
Indeed average the first sum with its transpose and use $(x/y+y/x)/2=1+(x-y)^2/(2xy)$. The second line includes **every** end Hessian through the first two squares. Only in the final sum are equal-weight entries zero. The nonpositive term is discarded as a whole, never by dropping individual mixed entries. For $r(e)\ne r(f)$, let $N_{ef}$ count common internal faces. The absolute error of that ordered pair is bounded by
$$
  2\beta N_{ef}(\cosh\xi-1)
  \frac{\|\alpha_e\|^2+\|\alpha_f\|^2}{2}.
$$
Summing uses $\sum_{f\ne e}N_{ef}\le18$ and symmetry, giving the displayed factor 36. This is precisely where the Wilson end geometry matters. An extra factor joining **different** depths would need its mixed derivatives here. Neither independent stopping coins nor pre-visit decisions appear in the unconditional strip density.

For a check with equal weights one, an Ornstein–Uhlenbeck generator with precision matrix $\left(\begin{smallmatrix}1&a\\a&1\end{smallmatrix}\right)$ sends the linear function $x+y$ to $-(1+a)(x+y)$. The gradient squared integrates to $2e^{-2(1+a)v}$. The first two squares above sum to $2(1+a)e^{-2(1+a)v}$ and the extra sum vanishes. The half derivative still depends on $a$. This distinguishes the subtraction from deleting mixed entries of the original form.

Now take $g=P(h-J_s h)$. By (11), $\|\nabla g\|_2\le4DU$, using spectral contraction of the scalar Dirichlet form and sup norm contraction. In particular no regularity of an arbitrary stopped test is required. By (13),
$$
 \|g\|^2=\langle g,h-J_s h\rangle
 =\int_0^s\langle dg,dJ_v h\rangle\,dv
 \le4sD^2U^2 e^{-\xi w/2}.
$$
This proves (12).

### Which coefficients are left

If $P_u A=0$, the constant projection of $h$ is zero. At fixed cutoff the band product is connected and its density is strictly positive. Use an orthonormal eigenbasis $\phi_\nu$ of $K$ in positive energy, writing $\nu$ with multiplicities. For cutoff $\kappa>0$ put
$$
 h_*=\sum_{0<\nu\le\kappa}e^{-s\nu} \phi_\nu\,
                      \operatorname{Cov}_{P_u}(A,\phi_\nu),
 \qquad e_* = 2D\sqrt s\,e^{-\xi w/4}+e^{-s\kappa}.
$$
Each coefficient uses the exterior conditional mean in (10), with no extra density change. From (12),
$$
 \|P h-P h_*\|_2\le U e_* .                                     \tag{14}
$$
Use spectral calculus rather than a choice of eigenvectors in integrating over $u$. After identifying the weighted spaces by multiplication by $\sqrt p$, the operators are the fixed round Laplacian plus a smooth potential depending continuously on $u$ at finite volume. Resolvents are norm continuous by their identity. Bounded interval projections are strongly measurable by continuous approximation, including the endpoints.

For the actual $A=X_u$, there is a useful exact coefficient formula after the parity integration and the disjoint innovations of §5. With $\mathcal D'$ the retained links except the test groups there, let $M'_u=E_u[X_u\mid\mathcal D']=M_u-\sum_x R_x$. Then
$$
 \operatorname{Cov}_{P_u}(X_u,\phi_\nu)=P_u[M'_u\phi_\nu],
 \qquad
 \|M'_u\|^2=\|X_u\|^2-P_u\operatorname{Var}_u(X_u\mid Z)-\sum_x P_u R_x^2 .
 \tag{15}
$$
The residuals have zero mixed pairing with the band since it is $\mathcal D'$-measurable. The middle term uses the conditional product in §4. One may instead condition all the way to the complement of the internal source edges. Its variance subtraction already includes both costs in (15). There is no additional subtraction of (8) from that result.

Use the original visit set of [the predictive experiment](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L66), at $a\pm jD_0$, $j=0,\ldots,5$, for its fixed buffer $D_0$. All visits and their detours are in the central annuli. An order without replacement and stopping must be predictable from the disclosed links and independent coins, possibly depending measurably on $u$. At each prefix $E_-$ use the two full rows
$$
 k_e(q)=\frac{e^{2\beta q\cdot v_e}}{\int e^{2\beta z\cdot v_e}dz},\quad
 p_e=E_- k_e,\qquad
 L_e(q)=\frac{E_-[X_u1_{G_e}k_e(q)]}{p_e(q)}-E_-[X_u1_{G_e}],
 \qquad G_e=\{|v_e|>s_0\}.
$$
Here $v_e$ is the sum of six unit detours and $s_0=1/10$ or $1/4$. At any visited prefix the next edge is still absent from all revealed data. Its full conditional kernel is $k_e$ since the terms in (1) miss its star. Decisions to visit are determined before the value is seen. By conditioning on $Y_0$ the score can be replaced everywhere in these linear signed numerators by $P h$. The unflagged predictive increments are a stopped martingale difference sequence, costing at most $\|P h\|_2^2$. For the complement flags conditional Jensen charges each link once with $P_u[(P h)^2 1_{G_e^c}]$. Use [the buffered star bound](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L47) at $Y_0$, with each star separated by the required fixed buffer. The total is bounded by
$n\,640R^3 C_{.01}\exp[-\beta(1089/50-2s_0-26s_0^2/25-.01)]\|P h\|_2^2$,
at most $\|P h\|_2^2$ eventually at fixed $n$. The ordinary pre-visit law has not been substituted for the tilt. This use is for the original averaged stopped probability, not for every realized prefix. By the triangle inequality, (14) gives
$$
 \left(\int_0^1 D_j^2\,du\right)^{1/2}
 \le 2\left(\int_0^1\sum_{0<\nu\le\kappa} e^{-2s\nu}
               |P_u[M'_u\phi_\nu]|^2du\right)^{1/2}+2He_*,
 \quad D_j^2=P_u\sum_{\rm visited}\int p_e L_e^2 .             \tag{16}
$$
Take $\xi=96\log R/w$, $\kappa=16\log R/s=110592\beta\log^2R/w^2$. Then $e_*\le2D\sqrt s R^{-24}+R^{-16}$ and $He_*=O(nR^{-11})$ at fixed-tuple onset. The six values of $j$ cost a factor at most six in squared energy. The proof has a single strip, so there is no sum of overlapping band costs or extra charge for the two end losses of [the chamber approach](IntegratedWilsonWallDensitiesAndTheLossOfSignedScalarsInDisjointChambers4D.md#L530). It bypasses the signed magnitude and ordering test there. It does not prove that test.

Even for the original smaller-band projections one can apply (14) **before** testing a coefficient if there is remaining width toward the sources. Specifically keep the farther wall of that band as $Y_0$ for the unused strip, with width $w'$ in place of $w$. By screening, any test on the earlier band sees the score only through the prediction at this separator. Bessel gives the same $U e_*$ error in the vector of all orthonormal coefficients together. For widths $w'\ge cR$ this works at the displayed scale. There is no such replacement at $w'=0$. Equation (16) avoids that endpoint case entirely.

### Overlap and one accounting of loss

In the mixed path set $A_I=\sum S_i$, $A_O=\sum\Delta_i$ and form the two far predictions $h_I,h_O$ after centering each under (1). Write $c_{I,\nu}$ and $c_{O,\nu}$ for their coefficients. The square used in (16) is exactly $c_{I,\nu}^2-2c_{I,\nu}c_{O,\nu}+c_{O,\nu}^2$. This includes all products across origins. No spectral vector is assumed to have a bounded number of nontrivial coordinates. Write $h=h_I-h_O$. The identity
$$
 \|P h_*\|^2=\|h\|^2
 -2\int_0^s\|\nabla J_v h\|^2\,dv
 -\sum_{\nu>\kappa}e^{-2s\nu}|c_{I,\nu}-c_{O,\nu}|^2
 -\|h_*-P h_*\|^2
$$
follows by spectral calculus and orthogonal projection. The error from using this for $\|P h\|^2$ is at most $2H^2e_*$. The first norm already omits $P_u\operatorname{Var}_u(X_u\mid Y_w)$, which contains the subtractions in (15). The heat loss, tail truncation and projection loss occur once apiece. The heat loss in this identity and the carré du champ term in §7 are two uses of the same calculation for different tests. They cannot be stacked to improve a bound on the same quantity.

For one filling let $\mu_c$ be the ordinary contact law at the maximizing exterior, and $\tau,f_y$ the contact densities of the tilted anchor and ordinary $y$ relative to $\mu_c$, respectively. The contact is the complete middle layer, **not** a stopped subset. Conditional on it, the core tilt and outer crossing exponential factor under the ordinary anchor. Thus the partition ratio is exactly $\nu_y(e^S)/\nu_{y_*}(e^S)=\mu_c(\tau f_y)$. The contact overlap is the distinct $\mu_c\min(\tau,f_y)$. For a fixed contact, the square-root density path has speed one half the norm of the conditional score. Screening and (14) give an upper bound $\mathcal L/2$ for its length, with $\mathcal L$ the square root of the integral on the right of (16), plus $H e_*$ (without the factors two). If $\mathcal L<\pi$, the affinity is at least $\cos(\mathcal L/2)$ by spherical distance. Cauchy gives partition ratio at least its square, and overlap at least half its square by comparing the minimum and maximum densities. A uniform positive margin below $\pi$ or another endpoint argument is needed. An arbitrary finite $O(1)$ energy constant does not supply that angle margin.

What remains in (16) is a low positive scalar with the two signed forces of (1). The direct bound from (15) and (9) is of order $nR^5/\beta$ on the short interval and $H$ on the full interval. The order in (9) really occurs for the intermediate norm by (8). Even the field $\mathcal D'$ still retains at least half the electric faces by the spacing of its test groups, so (5) applies to it as well. These facts do not determine $P_u[M'_u\phi_\nu]$ at the required scale.

## 7. Exponential precision for the common ordinary event

Now take the torus experiment. Signs of all slots change at once under $u\mapsto -u$. Let $V_u=P_u X_u^2$, $h_1=E_u[X_u\mid Y_w]$, $h_2=E_u[X_u^2-V_u\mid Y_w]$, $d_0=V_u-\operatorname{Var}_u(T\mid Y_0)$. The subscript on $d_0$ means near wall. Use the heat estimate with $\xi=1$, $s=w/(72\beta)$, $\kappa=18\beta$. Write $a_1,a_2$ for the two smoothed, spectrally truncated functions of (14), with the **same** strip operator. Now $e_*=(1+2D\sqrt s)e^{-w/4}$. We have
$$
 d_0=(P h_1)^2-P h_2,\quad
 \|d_0-[(P a_1)^2-P a_2]\|_1\le3 H^2 e_* .                        \tag{17}
$$
Indeed both first moment norms are at most $H$. For $b_v=nC_v/2>0$,
$$
 K_0:=\max_\epsilon\int_0^1 P_u[(d_0-b_v)_+]\,du
 \le3H^2 e_*+\max_\epsilon\int_0^1
  P_u\!\left[\left(P(a_1^2-a_2)-\operatorname{Var}_\mu(a_1\mid Y_0)-b_v\right)_+\right]du .
 \tag{18}
$$
This involves the signed **second** score as well as the first. Before the spectral truncation, the combination satisfies
$$
 (J_s h_1)^2-J_s h_2=J_s(h_1^2-h_2)
 -2\int_0^s J_{s-v}|\nabla J_v h_1|^2dv.
$$
This follows by differentiating $J_{s-v}(J_v h_1)^2$. Here $J_s$ denotes the heat semigroup. The negative term is an actual dissipation under this law. The cut spectral sum need not be Markov, which is why (17) used a norm error. It is valid to omit the nonnegative conditional variance in (18) for an upper estimate, then use Jensen to test $P_u[(a_1^2-a_2-b_v)_+]$. The lower frequency window of (16) would give only polynomial accuracy and cannot be used here without a new tail argument.

Let $\mathcal O_j$ be the outside of the union of the balls of **link bases** of radii $R+j$, $0\le j<R$, as in [ballLinkPred](Aperanton/UVCompositeOperatorLocalization4D.lean#L371). For $T=T_\epsilon$ define
$$
 g_j(u)=\frac{E_{\mathsf W}(e^{uT}\mid\mathcal O_j)}{\mathsf W e^{uT}},\qquad
 d_j(u)=-\partial_u^2\log g_j(u)
       =E_u[d_0\mid\mathcal O_j]-\operatorname{Var}_u(E_u[T\mid Y_0]\mid\mathcal O_j).
 \tag{19}
$$
Here $d_j(u)$ uses the **outer** radius. Conditional independence given the inner separating wall and total variance give the identity. Each core filling separates from the other fillings by the stated placement. Thus $-d_j(u)$ is exactly [jointExcessVar](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L134), with $a_i=\epsilon_i\lambda_i$ and the same single signed torus denominator. Subtracting deterministic centers changes neither likelihood nor variance. All these kernels are continuous in $u$ on the compact interval, with positive normalization. Conditional identities needed simultaneously can also be taken first at rational parameters and then extended by continuity.

Here is the price of transferring (18). Let $U_j=\sum_\epsilon\int_0^1g_j(d_j-b_v)_+\,du$, $A_j=\sum_\epsilon\int_0^1g_j\,du$. Define $U_Y,A_Y$ by the same formula on $Y_0$ with the near defect and density. By (19), conditional Jensen and change of measure,
$$
 U_j\le E_{\mathsf W}(U_Y\mid\mathcal O_j),\qquad
 A_j=E_{\mathsf W}(A_Y\mid\mathcal O_j).
$$
If some $d_j>2b_v$ at this radius, take a closest parameter to zero with $d_j\ge2b_v$ on the affected ray and its opposite. At $r=0$ both prices are one. Otherwise integrate the second derivative of $\log g_j$ on both segments to $\pm r$. The initial slopes cancel, giving $g_j(r)g_j(-r)\ge e^{-2b_v r^2}$. This is a pointwise first loss calculation. It does not say that the expectation of a density at a configuration-dependent parameter is one.

We have $|\partial_u d_j|\le2H^3$ by the two third centered moments, and $|\partial_u\log g_j|\le H$. Put $\chi=\min(1/2,1/H,b_v/(4H^3))$. On the sign of loss there is a one-sided interval of length $\chi$ in $[0,1]$ at the absolute parameter with $d_j-b_v\ge b_v/2$. Use the opposite price in $A_j$ over the matching interval, to get $U_j A_j\ge b_v\chi^2 e^{-2b_v-2}/2$. The square root of the product of the two conditional majorants is a nonnegative supermartingale when reading the nested exteriors from $j=R-1$ down to $0$, by conditional Cauchy. Its initial expectation is at most $2^n\sqrt{K_0}$. The maximal inequality gives
$$
 \mathsf W(\exists j,\epsilon,u:\ d_j(u)>n C_v)
 \le\frac{2^n\sqrt2 e^{b_v+1}}{\chi\sqrt{b_v}}\sqrt{K_0}.          \tag{20}
$$
There is no multiplication of the $R$ correlated radius probabilities.

Finally, with $\psi_i$ the ordinary centered raw head, write $H_i=\sum_{v\in V}\psi_i(z_i+v)$ and
$$
 O_\epsilon=\sum_i\epsilon_i\lambda_i(d\psi_i(z_i)-H_i).
 \tag{21}
$$
It is centered by periodic translation and bounded by $H$. Use the *ordinary* strip in (14) at exponential precision with $a_O$ the resulting approximation for $O_\epsilon$. For fixed $c_o>0$,
$$
 \max_\epsilon\mathsf W[(E_{\mathsf W}[O_\epsilon\mid Y_0]-nc_o/2)_+]
 \le H e_*+\max_\epsilon\mathsf W[(P a_O-nc_o/2)_+]=:K_o.          \tag{22}
$$
By the same nesting and screening, the probability of exceeding $nc_o$ anywhere on the exterior sequence in any signed prediction is at most $2^{n+1}K_o/(nc_o)$. On its complement choose signs for the final absolute values, using the same signs throughout the average. Conditional filling of the separated boxes and the exact $1/R$ average in [coreOsc](Aperanton/MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean#L349) give $\sum_i\lambda_i|\mathrm{coreOsc}_i|\le nc_o$ and hence the required restricted moment with $D_{\rm osc}=e^{c_o}$.

Intersect this event with the complement of (20). If the **remaining expectations** in (18) and (22) were at most $C_{n,\delta,\mathrm{labels}} e^{-\gamma R}$ with a common positive exponent before the tuple, then every $\gamma_{\rm lf}<\min(\gamma,1/400)/2$ works after increasing the prefactor. The explicit errors are polynomial times $e^{-w/4}$ and $w\ge R/100$. The resulting event would serve all the required radii, signs and parameters for the two heads. This is the order of quantifiers in [JointExcessVarianceHyp](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L766) restricted to these labels. The general [jointMomentClause_of_jointExcessVariance](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L807) needs the other labels and its structural hypotheses too. The actual annulus uses [the radius average](Aperanton/UVCompositeOperatorLocalization4D.lean#L925).

## 8. What a divergence current would have to do

Use the product differential $d$ on the actual free links with the $L^2$ adjoint for their normalized marginal. In this section write $d_V$ for the earlier integer $d=|V|$ to avoid confusion. At fixed $u$ let that marginal have smooth strictly positive density $p$ on the compact sphere product. The domain of $d_p^*$ on square integrable currents consists of those $J$ for which $\varphi\mapsto\int\langle d\varphi,J\rangle p$ is represented by an $L^2(p)$ function on all smooth tests. For smooth fields this is $-p^{-1}\operatorname{div}(pJ)$. In particular the integrated end factors are differentiated. The original law is normalized, and any such divergence has mean zero.

For centered $f=d_p^*J+r$ and $P_{<q}$ the spectral projection of $d_p^*d$ in $[0,q)$,
$$
       \|P_{<q}f\|\le \sqrt q\,\|J\|+\|r\| .                     \tag{23}
$$
Test against $P_{<q}f$ and use its Dirichlet bound. This is an estimate on the projection for **that same differential and probability**. For (16) take $p$ the strip marginal, $f=h_1$. The bound works also for the closed upper endpoint. With $q=\kappa$ a sufficient current budget is $\int(q\|J\|^2+\|r\|^2)\,du=O(n)$. For a full-law current whose divergence is $X_u$, only the strip-coordinate components survive against a strip test. Their conditional expectation given the strip has marginal divergence $h_1$, by the very definition of the adjoint. There is no need to estimate the full norm if one can control those components independently.

### A lower cost for a full-field current

The statistic $D_V$ of §3 satisfies the deterministic bound $\|dD_V\|^2\le8/d_V$ even pointwise. Indeed the derivative norm of the squared real coordinate on $S^3$ is $2|z|\sqrt{1-z^2}\le1$, and every link appears at most twice in the $4d_V$ occurrences. Use Cauchy at each link. This remains true under the inherited product metric on retained links containing all the electric faces, with their true density. In particular it holds after the magnetic parity integration. For a deterministic subcollection use $8/|J|$ for $D_J$.

Take $I_i=[u_-,u_+]$ in (4) and $\ell_i=|I_i|$. Suppose $X_u$ on the full law, or its conditional prediction on the above fixed retained links, equals $d_p^*J_u+r_u$. Apply (5) with the smooth test $D_V$ and integrate. The tilt derivative reads the full conditional **centered** force, including the boundary change. It gives
$$
 7/8\le\sqrt{8\ell_i/d_V}\left(\int_{I_i}\|J_u\|^2du\right)^{1/2}
    +\tfrac12\sqrt{\ell_i}\left(\int_{I_i}\|r_u\|^2du\right)^{1/2}.
 \tag{24}
$$
No common version of a conditional law at an arbitrary externally pinned history is needed. On a stopped product space the same test works with the full field and independent coins, integrating the latter without differentiating them. In particular if $r=0$,
$$
 \int_{I_i}\|J_u\|^2du\ \ge\ \frac{49d_V}{512\ell_i}
 >\frac{49d_V\lambda_i}{524288\beta}.
$$
Even with residuals,
$$
 \int_{I_i}(q\|J_u\|^2+\|r_u\|^2)du\ \ge\
  \frac{49}{64\ell_i(8/(qd_V)+1/4)} .                        \tag{25}
$$
At the polynomial threshold of (16) the exact-current price times $q$ is at least of order $R^3\log^2 R$ and (25) grows at least as $R/\beta$ at $n=1$. These are obstructions to the **norm certificate**, including any construction via an inverse. Neither is a lower bound on the actual low projection. In particular the full field and the strip have different adjoints. Equation (24) does not apply to the strip because $D_V$ is unavailable there. A current confined to the omitted core has identically zero projection of its divergence on strip tests.

### What can be eliminated exactly

There is an explicit Hilbert space construction for the part removed in (7). Apply it on each selected sphere at fixed other links. With conditional density $e^{a\cdot q}/J(a)$ use the mean-zero functional
$$
    \varphi\mapsto E_a[\varphi\, \lambda_i b_e\cdot(q-m(a))].
$$
It is continuous in the gradient norm with norm at most $\lambda_i |b_e|/\sqrt2$. Here is a check of the uniform constant. Rotate the axis to the first coordinate and write $z=\cos\theta$, $V=-2\log\sin\theta-|a|\cos\theta$. The angular part uses the eigenvalue two on the unit $S^2$ and the factor $\sin^{-2}\theta\ge1$. For a smooth centered radial function $g$, put $h=e^V\int_0^\theta g e^{-V}$, $v=he^{-V/2}$. Then $h$ vanishes linearly at the ends. Expanding the square of $h'-V'h$ and integrating by parts gives
$$
 \int g^2e^{-V}=\int\{(v')^2+[1+(|a|\sin\theta/2-\cot\theta/2)^2
                          +7\cot^2\theta/4]v^2\}\ge2\int h^2e^{-V}.
$$
The last step uses the Dirichlet inequality on $(0,\pi)$. Integrating $g(h'-V'h)$ by parts gives the radial constant $1/2$. Jensen on the derivative of the angular mean and variance decomposition give the same constant on the whole sphere. This is the one-link argument of [Three walls §4](LowEnergyOnThreeWallsOfASignedWilsonTrial4D.md#L96) with arbitrary finite field and includes $a=0$.

Riesz on the closure of gradients gives a representing current in this coordinate. Versions may be obtained by Gram projection on the first $m$ gradients of a fixed smooth countable dense system modulo constants, chosen independent in every finite initial segment. Positivity makes each finite matrix invertible. Coefficients are measurable by integration, and the projections converge in the fiber norm and in the integrated norm by the uniform bound. The disjoint-coordinate vector field represents exactly $X_u-M_u$ on the full normalized law by Fubini. Its squared norm is bounded by $\sum_e \lambda_{i(e)}^2 |b_e|^2/2$. Its strip component is zero. The scalar (7) left after this construction still obeys (24).

Gauge rotations alone give no further estimate of the desired coefficient. Vertex rotations at strip vertices extend by identity elsewhere, leaving the full raw law and both forces invariant. These vertices are clear of all exterior pins, so the strip marginal is invariant and the scalar Laplacian there commutes with the action by isometries. The spectral projection of $h_1$ is invariant. Any gauge-tangent current, even with field-dependent coefficients, pairs to zero against its differential. This argument uses no gauge rotation of an actual prefix.

If one instead works under a record likelihood $L$ on a free domain, the smooth positive case gives $d_{pL}^*J=d_p^*J-J\cdot\nabla\log L$. Differentiation in the tilt then also centers the force conditionally and includes $\partial_u\log L$ when applicable. A sharp cut needs a weak boundary flux calculation. An exact observed link must be pinned or disintegrated out. None of these corrections can be suppressed by global centering. Equations (10)–(16) avoid such a change of law by testing all visited rows under the original averaged experiment.

### A finite-time current in the correct strip law

For $h=h_1$ take $\mathcal J_\tau=\int_0^\tau dJ_v h\,dv$. Here $J_v$ is heat evolution, not a density. Then
$$
 d_p^*\mathcal J_\tau=h-J_\tau h,\qquad
 \|\mathcal J_\tau\|^2=\sum_{\nu>0}(1-e^{-\tau\nu})^2
                |\langle h,\phi_\nu\rangle|^2/\nu .
$$
At the explicit time (12), (13) gives an exponentially attenuated near component with norm at most $s\,e^{-\xi w/2}DH$. More importantly (12) bounds its **divergence tested on the unsmoothed near wall**. The price for omitting this divergence is already in (14). Sending $\tau$ to infinity would cost the inverse-weighted spectrum. No such bound follows from (13). The surviving heat prediction and the signed tail tests in §7 still have to be estimated. Neither a current cost on just $h_1$ nor global centering controls the positive parts involving $h_2$ and the oscillation.

## 9. Projecting a full current and testing an explicit strip construction

### Projection with both spatial boundaries integrated

Write the normalized field law in coordinates $z$ on the joint strip and $b'$ off it as $p_F(z,b')\,dz\,db'$ with probability Haar references. Fixed exterior values in the mixed path are parameters. Neither they nor a repeated appearance of an edge in an observation add an integration variable. The strip density is $p(z)=\int p_F(z,b')\,db'$. For a full current $J$ in the weak domain of §8 with $d_F^*J=f$, set
$$
       j_e(z)=\frac{\int J_e(z,b')p_F(z,b')\,db'}{p(z)}
       \quad(e\ {\rm in\ strip}).
$$
For every smooth strip test $\varphi$ the full integral of $f\varphi$ equals $\sum_e\int\langle J_e,d_e\varphi\rangle p_F$, because the missing derivatives are zero. This is $\int\langle j,d\varphi\rangle p$. Jensen gives $j\in L^2(p)$ and the left side represents $E[f\mid z]\in L^2(p)$, hence $j$ is in the adjoint domain with precisely that divergence. Equivalently, integrating the differentiated density $p_F J_e$ differentiates $p j_e$, including both end normalizers. The torus seam contributes no boundary flux. With $f=X_u$ this gives exactly $h_1$ by (10). The full score uses the original denominator in (1). Stopping is handled by testing the resulting prediction in (16) under the original observation law. If selecting first with a joint likelihood, both densities and the adjoint change as in §8. This proof does not transfer an unselected current to such a posterior.

### A current with no endpoint inverse

Here $\mu$ is the strip marginal, $h=h_1$ is centered, and $x,y$ are independent with law $\mu$. Order links by increasing index $0,\ldots,w$, with a fixed order within an index. Replace $x$ by $y$ one link at a time. At link $e$ let $z^-,z^+$ be the two hybrids just before and after replacement. Only the $e$ coordinate moves, along $x_e(x_e^{-1}y_e)^s$, $0\le s\le1$, on a shortest geodesic. Use any measurable choice at the null antipodal pairs. Define
$$
 \langle j_e,B\rangle_\mu=
   \tfrac12 E_{x,y}\!\left[(h(x)-h(y))
                 \int_0^1\langle-\dot z_e(s),B(z(s))\rangle\,ds\right]. \tag{26}
$$
The right side is bounded on square integrable tangent tests. In fact, for $L=10^6 nR^3$,
$$
       \|j_e\|^2\le \tfrac{\pi^2}2 e^{144\beta L+48\beta}\|h\|^2.          \tag{27}
$$
To check this bound, swap all earlier coordinates in the pair and keep the complementary hybrid too. The reference pair Haar is preserved. A crossing internal face changes the sum of log weights by at most $8\beta$. Every such face has a link of the current index, of which there are at most $L$ by the shell count including normals. There are at most $6L$ such faces. Each of the two end log integrals has oscillation at most $24\beta L$ by varying its tangent arguments one by one under the integral. No new source factor reads a strip coordinate. This gives the pair ratio at most $\exp(144\beta L)$. Next keep the relative quaternion fixed and multiply **both** current coordinates on the right by its $s$th power. In coordinates $(x_e,x_e^{-1}y_e)$ this preserves Haar at fixed second coordinate, with first output $z_e(s)$. The two density changes cost at most $48\beta$ together. Integrating out the complementary hybrid and using Cauchy with speed at most $\pi$ proves (27). By Riesz (26) therefore defines a current. Testing against $d_e\varphi$ gives
$$
 \langle j_e,d_e\varphi\rangle_\mu
       =\tfrac12 E[(h(x)-h(y))(\varphi(z^-)-\varphi(z^+))].
$$
Summing telescopes to $\langle h,\varphi\rangle_\mu$. This constructs $d_\mu^*j=h$ directly.

### A lower bound on the signed current itself

Choose $r=\lfloor w/2\rfloor$ and choose $e$ first at this index on a tangential elementary square $p_0$ all of whose links have index $r$. Use a flat part of the positive direction-0 side of the outer collar of the first origin, at coordinate $a+i_0+r$. The other three coordinates can be kept below $R/4$ in absolute value. Use directions 1 and 2 for $p_0$ near transverse zero.

Use [su2_rough_chance_le](Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L419) at deficit $1$, with fixed radius $\ell$ and constant $C_1$. On any such patch strictly inside the collar the normalized probability of $\operatorname{Re}U_p\le1/2$ is at most $q=C_1 e^{-\beta/4}$ given the other links outside the free patch. The conditioning here fixes the **complement of the patch**, not all but the four square links. Indeed use the ball itself as the set of free links, the multiplier one and $b_*=0$ in that theorem. The zero-sharpness row reduces to ordinary Wilson filling as in [the conditional law check](HeldExteriorAndTheSignedScalarOfThePinnedWilsonTrial4D.md#L9). Every source and altered boundary term misses the patch. The bound survives integration at fixed $Y_w$.

At each origin place a grid of direction-01 faces from adjacent levels of the outer collar at index $r-1$ to index $r$, on the positive direction-0 side. The phrase “from index $r-1$ to index $r$” refers to the two parallel tangential links. Both normal links have index $r-1$. For instance take each of the three transverse base coordinates in $[\lceil R/8\rceil,\lfloor R/5\rfloor]$, with integer spacing $b_1=4\ell+12$. For sufficiently large $R$ this gives $m\ge n(R/(32b_1))^3$ faces, all in disjoint buffered neighborhoods, away from $p_0$ and the strip ends. Let $A$ mean that at least $m/4$ of them have real part nonpositive. By successive conditioning on the patch complements and a union bound,
$$
      \mu(A\mid Y_w)\le 2^m q^{m/4}\le e^{-\beta m/32}              \tag{28}
$$
eventually. Fixing these complements is legitimate because none of the other tested faces reads a free patch link.

In either hybrid at step $e$, exactly the upper tangential link of every grid face comes from $x$ and the other three links come from $y$. Independently rotate the $y$ replica at one endpoint of each upper link. These are free gauge rotations preserving both $\mu$ and $h(y)$, since they extend to the full field and miss the force and pins. They insert a fresh Haar multiplier at just one end of the three-link path in that hybrid face. Thus the conditional average of its joint indicator $1_A$ over these rotations is a constant $p_m=\Pr({\rm Bin}(m,1/2)\ge m/4)\ge1/2$ for every starting pair. This step retains the signed weight $h(x)-h(y)$.

Test (26) with $\varphi(z)=h(z_{Y_w})\,1_A(z)\operatorname{Re}U_{p_0}(z)$, writing $h$ as its far-end function. Only its $e$ derivative is needed. The first two factors are fixed along the segment and the last has derivative norm at most one. Hence the endpoint formula holds by one-variable integration even for the indicator. The squared test-gradient norm is at most $e^{-\beta m/32}\|h\|^2$ by (28). At $z^-$ the whole square $p_0$ comes from $x$. At $z^+$ only $e$ in that square comes from $y$. A further gauge rotation of $y$ at one endpoint of $e$ kills the latter trace exactly, leaving the two scores, flags and far data in this test unchanged. Independence and centering now give
$$
 \langle j_e,d_e\varphi\rangle_\mu
   =\tfrac12 p_m\, E_\mu[h^2\operatorname{Re}U_{p_0}]
   \ge\tfrac1{16}\|h\|^2 .
$$
Indeed $E[\operatorname{Re}U_{p_0}\mid Y_w]\ge1/2-3q/2\ge1/4$. It follows, also trivially if $h=0$, that
$$
          \|j_e\|^2\ge 2^{-8} e^{\beta m/32}\|h\|^2 .              \tag{29}
$$
Thus the specified path has a surface exponential cost **relative to the actual signed input**, even after projection of its velocity to a function of the intermediate strip state. It is not enough to note that the hybrid densities can be large. The signed test is needed. This does not lower bound the minimum current, and it does not assert any nonzero size of the far score itself.

In particular, for this particular construction, paying $\kappa\int\|j\|^2du\le Cn$ in (23) would require $\int\|h\|^2du\le256 Cn e^{-\beta m/32}/\kappa$. This is already more precision on the farther wall than the desired energy asks of the nearer one. There is no analogous deduction about an arbitrary current.

### A stationary alternative without the hybrid interface

Let $P$ here denote conditional expectation onto the strip on the full law and $Q_e$ the full one-link conditional projection. On lifted strip functions take $R_e=P Q_e$. This is a positive self-adjoint contraction on the strip because $\langle g,R_e f\rangle=\langle Q_e g,Q_e f\rangle$. It corresponds to filling the omitted variables with their actual posterior, redrawing the link and observing the strip again. This transition preserves $\mu$.

For a deterministic list, start with $f_0=h$ and take $f_i=R_{e_i}f_{i-1}$. The full conditional residual $(I-Q_{e_i})f_{i-1}$ has a current in that link alone by the spherical proof in §8. The full conditional row is bare because the entire strip misses the force. Project the current as above. Its marginal divergence is $f_{i-1}-f_i$, and its squared norm is at most
$$
 \tfrac12\langle f_{i-1},(I-R_{e_i})f_{i-1}\rangle
 \le \tfrac12(\|f_{i-1}\|^2-\|f_i\|^2).
$$
If the maximum number of visits to a link in the list is $b'$, add the projected currents in each coordinate **before** squaring. The squared norm of the resulting current is at most $b'(\|h\|^2-\|f_{\rm last}\|^2)/2$ and its divergence is $h-f_{\rm last}$. This uses exactly one telescoping loss. A coarser law with its own normalizers would not give the argument.

There is a precise limitation. Sweep in increasing depth. If the current input depends only on indices at least $k>0$, all earlier updates do nothing. Updates at $k$ or later introduce dependencies only at indices at least $k-1$. At the far boundary the posterior of the omitted far component depends on $Y_w$ alone. Thus for the first $w$ sweeps every generated current has zero component on $Y_0$. In particular $E_\mu[f_{\rm last}\mid Y_0]=E_\mu[h\mid Y_0]$ for these sweeps by the weak divergence identity. Later sweeps keep the norm estimate but no quantitative bound for their remaining signed scalar follows from stationarity. This construction avoids (29) at finite times. It still requires control of the actual long returns to establish (16) or either tail.

## 10. Block currents without an assumed strip inverse

All statements here are on the uncut strip marginal of (1) at fixed $u$, with $h=h_1=E_u[X_u\mid Y_w]$ unless otherwise specified. The original stopped experiment is tested by §6. In particular a subset of a stopped record is not reinserted as a free Gibbs block. For a set of strip coordinates $B$, let $\mathcal E_B$ condition on every other strip link. The conditional density is $p(q_B,z_{-B})/\int p(v_B,z_{-B})\,dv_B$ with the full integrated end factors. If $\mathcal E_B h_B=0$ and the fiber Poincaré constant is at most $C_B$ uniformly, the Riesz argument of §8 gives $d_B^*j_B=h_B$ in weak form and $\|j_B\|^2\le C_B\|h_B\|^2$. One can work directly on the whole strip, since $\langle h_B,\varphi\rangle=\langle h_B,\varphi-\mathcal E_B\varphi\rangle$ is bounded by $\sqrt{C_B}\|h_B\|\|d_B\varphi\|$. For overlap at most $M_b$ and $h=\sum h_B+r$, sum currents in each link before squaring. With $\Pi_q=1_{[0,q]}(K)$ this gives
$$
    \|\Pi_q h\|\le\sqrt{q M_b\sum_B C_B\|h_B\|^2}+\|\Pi_q r\|.        \tag{30}
$$
No orthogonality of the block residuals is assumed. The bound applies to actual finite sums with the stated means, regardless of the number of other links on which the residuals depend.

### Fiber constants on the true strip

For an arbitrary nonempty set of $b'$ coordinates the log density oscillation is at most $24\beta b'$ by pointwise comparison before integration. Product Haar has constant $1/3$ by the round $S^3$ inequality and tensorization. Comparing a variance via its infimum over constants and then comparing the gradient integral gives $e^{24\beta b'}/3$. A set of interior links with no shared plaquette has a product of bare conditional rows and constant at most $1/2$ regardless of cardinality.

There is a better bound for a **single end tangent**, where a bare substitution would be unjustified. Let $m_e$ count its incident faces that are not entirely retained. We have $m_e\le3$. At a wall of radius $r$ both endpoints have radius $r$. In a transverse direction the parallel translate by one step can go outward only toward the signed extremal coordinate. A translated endpoint can go inward only by moving its unique extremal transverse coordinate toward zero. Both endpoints have the same coordinate along that transverse axis. Only one side of the end wall is omitted. Thus there is at most one missing incident face per transverse axis, including edges and corners. This argument is in the lifted flat torus box, with the same count across a periodic join.

Given every other strip link, further disintegrate over the omitted links. The conditional law at $e$ is a convex mixture of normalized spherical rows $p_b(q)\propto e^{b\cdot q}$. The mixing measure is the marginal of the omitted links and includes each row's partition factor. The retained staples are common and hence $|b-b'|\le A_e=4\beta m_e$ throughout this mixture. A valid Poincaré constant is
$$
                 C_e=\tfrac12+\tfrac14 A_e^2 e^{A_e/2}.              \tag{31}
$$
Indeed for $b_v=(1-v)b+vb'$ the derivative of $p_{b_v}f$ is a covariance with $(b'-b)\cdot q$. Its square is at most $A_e^2 p_{b_v}|\nabla f|^2/2$ by §8. The log partition is 1-Lipschitz. Its chord above its value at $b_v$ has height at most $2v(1-v)|b-b'|\le A_e/2$. Weighted AM-GM gives $p_{b_v}\le e^{A_e/2}[(1-v)p_b+v p_{b'}]$ as densities. Integrate in $v$, apply Cauchy and average half the squared difference over two independent draws of the mixing parameter. This bounds the between-row variance by the second term in (31) times the mixture gradient integral. The within-row variance gives the first. For the polynomial $\kappa$ of (16), $\kappa\max C_e\le R^{-2+11/\pi^2+o(1)}$. This coefficient decays, but multiplication by the available $H=O(nR^5)$ still costs a growing power.

### Exact decomposition and repeated visits

One choice of one-link step is $R_e=\mathcal E_{\{e\}}$. A second is $R_e$ from §9, the compression of the full conditional projection. For either operator use a fixed increasing-depth sweep $T_0=R_{e_m}\cdots R_{e_1}$ once per link. Write $U_i=R_{e_{i-1}}\cdots R_{e_1}$ with $U_1=I$. For $k$ sweeps put
$$
 Z_k=\sum_{j=0}^{k-1}T_0^j h,\qquad h_{e_i}=(I-R_{e_i})U_i Z_k,\qquad
 h=\sum_i h_{e_i}+T_0^k h .                                         \tag{32}
$$
The sum is $(I-T_0)Z_k$ exactly. Each residual is centered given the rest of the strip, as both steps are self-adjoint and fix every function missing the pivot. In the compressed case this is a projection of the full residual $(I-Q_{e_i})U_i Z_k$. All visits to one edge are grouped in the same row under the same law. The multiplicity is **one**. For marginal steps the sum of squared residuals is exactly
$$
 B_k=\|Z_k\|^2-\|T_0 Z_k\|^2
    =2\langle Z_k,h-T_0^k h\rangle-\|h-T_0^k h\|^2.                 \tag{33}
$$
The first equality with the squared sum uses orthogonal losses along one sweep, not commutation. With compressed steps the sum of squared **full** residuals is at most $B_k$, by the positive contraction calculation of §9 applied once to $Z_k$. Their conditional currents project to different strip coordinates. Thus (30) holds for these particular compressed residuals with $B_k/2$ as the total squared current budget, without paying (31). This does not assert a $1/2$ marginal Poincaré constant at the ends.

The same construction can use a color of mutually nonincident interior links as one block. For instance choose a direction and parity at one depth strictly inside the strip. No face contains two such links, and their fiber density factors given every other strip link. Replacing the individual interior rows in this color by their joint conditional expectation gives exactly their product by successive integration. The cost of that block uses $1/2$ and its single loss, not its cardinality. End links are kept separate in this use.

### What remains even after the short sweeps

For either choice, the index locality argument of §9 applies to a full sweep. A marginal conditional end row can depend on the entire **same** index and its adjacent index but no other. With $k\le w/4$, $r=T_0^k h$ is supported on indices $\ge w-k$, has sup norm at most $H$ for $h=h_1$ and has the same near prediction $g=P h=P r$. In fact
$$
                \|g\|\le\|\Pi_\kappa r\|+o(1)                       \tag{34}
$$
uniformly in that range at the physical onset. This is a restriction on proving a small *projected* remainder, even if all the first sweeps were free.

Here are the constants. In (13) reverse the gradient weight starting from index zero, using $\xi'=144\log R/w$ and $s'=w^2/(13824\beta\log R)$. Start the heat equation at $g$. By (11) and (10), $\|dg\|\le DH$ (differentiate the near conditional expectation of the original $X_u$ directly). The late gradient through $s'$ is bounded by $D H R^{-54}$ since $-\xi'(w-k)+36\beta(\xi')^2s'\le-54\log R$. Project $g-J_{s'}g$ on the entire late field, obtaining $v$. Differentiation as in (11), now on at most $(w+1)L$ links, gives $\|dv\|\le4D\sqrt{w+1}H$. Testing against $v$ as in (12) yields
$$
       \|v\|^2\le 4s'D^2\sqrt{w+1}\,H^2 R^{-54}.
$$
By self-adjointness,
$$
 \|g\|^2=\langle g,r\rangle
 \le\|g\|\left(\|\Pi_\kappa r\|+H R^{-8}\right)+H\|v\|,
$$
using $s'\kappa=8\log R$ and the late measurability of $r$. This proves (34) with error $H R^{-8}+\sqrt{H\|v\|}$, which tends to zero. This is an absolute error, not the exponential precision of §7.

For completeness the compressed construction in (32) converges at each fixed cutoff. Given all other full coordinates, every pivot density is at least $e^{-24\beta}$ relative to Haar. The compressed step first samples the omitted variables at the current posterior, so the same floor holds for the updated coordinate. A complete sweep with $m$ links minorizes product Haar by $e^{-24\beta m}$. Jensen and stationarity give $\|T_0\|$ on centered functions at most $\rho=\sqrt{1-e^{-24\beta m}}$ by using a split of the transition. The split into the common Haar draw and the residual kernel gives $\operatorname{Var}_\mu(T_0 f)\le(1-e^{-24\beta m})\operatorname{Var}_\mu(f)$ by total variance of the output conditioning on the draw flag. Therefore
$$
 B_\infty=\|h\|^2+2\sum_{j\ge1}\langle h,T_0^j h\rangle,\qquad
 0\le B_\infty\le\frac{1+\rho}{1-\rho}\|h\|^2 .                      \tag{35}
$$
Projection of the limiting full residual currents gives an exact strip current at finite cutoff. The displayed upper factor grows exponentially in $\beta m$. Replacing it by a usable bound requires a **signed** long-sweep estimate. In particular $\kappa\int B_\infty\,du=O(n)$ would suffice in (16) for the compressed construction. I have no such estimate. It would still leave the signed second score and the two exponential tests in (18) and (22).


## 11. Which currents actually have martingale cancellation?

Fix the data and $u$ of (1). I use two probability spaces, both with the same normalized strip marginal $\mu$. The path argument below is auxiliary to the original stopped prediction. Its times are redraws and never disclosures of the original record. In this section $P$ again means the near projection of (10).

### The moving state

Write $z_0,\ldots,z_l$ for a stationary sequence of strip states updated by the self-adjoint kernels $R_i$ of §10 in deterministic order, and $f_0=h$, $f_i=R_i f_{i-1}$. Here $R_i$ denotes the kernel at visit $i$, allowing repetitions. Put $\mathcal H_i=\sigma(z_i,\ldots,z_l)$. Detailed balance for each individual step and the Markov property give
$$
 E[h(z_0)\mid\mathcal H_i]=f_i(z_i),\quad
 d_i=f_{i-1}(z_{i-1})-f_i(z_i),\quad E[d_i\mid\mathcal H_i]=0 .
$$
Indeed the reverse path uses the same kernels in reversed order. This gives
$\sum E d_i^2=\|h\|^2-\|f_l\|^2$. But $E[\sum d_i\mid z_l]=0$. In a different calculation, conditioning the sum on $z_0$ gives $(I-F^*F)h$ with $F=R_l\cdots R_1$. Neither computation gives the divergence $h-Fh$ in (32).

To see the issue also for the currents themselves, embed every link tangent in its ambient $\mathbb R^4$. If $j_i$ represents $(I-R_i) f_{i-1}$ as in §9, $W_i=j_i(z_{i-1})$ is adapted on revealing the path backwards. Its predictable part is $b_i=(R_i j_i)(z_i)$ componentwise. The centered differences $D_i=W_i-b_i$ are reverse martingale differences and
$$
 E\Big|\sum W_i\Big|^2
 =\sum E|D_i|^2+\sum_{i,j}E[b_i\cdot b_j]
     +2\sum_{i>j} E[D_i\cdot b_j].                                   \tag{36}
$$
For $i\le j$, $b_j$ is $\mathcal H_i$-measurable, giving precisely the missing zeros. This is an ambient identity. It does not move the tangents to $z_l$. For $b_i$ the term predictable refers to the reversed filtration. In particular
$$
 E[W_i\mid z_l]=(R_l\cdots R_i j_i)(z_l).
$$
Pairing this vector with $d\varphi(z_l)$ pairs $j_i$ with $R_i\cdots R_l(d\varphi)$ componentwise, projecting on its own tangent if needed. The weak formula instead needs $d\varphi(z_{i-1})$. Even a redraw in a single coordinate integrates its old value. Equality of the tested gradients does not follow from stationarity. No estimate below uses that substitution. One valid moving-state formula, with $f_i^\varphi$ obtained by starting at $\varphi$, is
$$
 \langle (I-F^*F)h,\varphi\rangle
     =\sum_i E[d_i\{f_{i-1}^\varphi(z_{i-1})-f_i^\varphi(z_i)\}] .
$$
It follows by polarization and uses the evolving test, including the endpoint $F^*F$.

### A common final strip with the correct adjoint

Here is a construction that does project the sum to a single strip while retaining its divergence. It also prices the predictable correlations. Partition the strip links into $d_c=8$ classes by direction and parity of the sum of the coordinates of the base. Parity is well defined on this even torus. The two parallel edges on any face have opposite parity, so no two links of a class share a face. Use all classes including end tangents. For class $c$, $Q_c$ conditions on the complement of that class in the **full** field. At those fixed other links the class law is a product of normalized bare rows, since the forces miss the entire strip. Let $P_z$ condition on the whole strip. Define on strip functions
$$
             R_c=P_z Q_c,\qquad R_*=\tfrac1{d_c}\sum_c R_c .
$$
Every compression is a positive self-adjoint contraction fixing constants. It first samples all omitted links from $p_F(z,b')/p(z)$, then redraws the class by its product law and returns the new strip. There is no factorization of the class law after marginalization. No change of the physical cutoff $R$ is intended by $R_*$.

For a strip function $v$, let $J_c v$ be the **full** Riesz current supported on this class representing $(I-Q_c)v$, with the minimal gradient-space choice of §8. It is linear and
$$
 \|J_c v\|^2\le\tfrac12\|(I-Q_c)v\|^2
              =\tfrac12\langle v,(I-R_c)v\rangle
$$
by the product inequality. Sample $z$ from $\mu$ once. Given $z$, take independent auxiliary pairs $(C_j,b'_j)$ for $0\le j<k$ with uniform class and the above posterior, independently within the pair. Put $v_j=R_*^j h$. In the filtration that reveals $z$ first and then one pair at a time, the current
$$
 Z_j=(J_{C_j}v_j)(z,b'_j)
$$
is adapted. Its predictable part is $j(v_j)(z)$ with $j(v)=d_c^{-1}\sum_c P_z J_c v$. Here $Z_j$ is a path contribution, distinct from the deterministic potential of (32). For either filtration in this section the auxiliary variables are introduced only after the original law at $u$ is specified. This experiment can equally be made **given** the terminal state $z_l=z$ of a stationary path using fresh auxiliaries. All tangent vectors in the sum are already based at the same $z$. The innovations are orthogonal, with total squared norm at most
$$
 \tfrac12\sum_{j<k}(c_{2j}-c_{2j+1})\le c_0/2,\qquad
 c_i=\langle h,R_*^i h\rangle .
$$
Indeed $0\le R_*\le I$ and the second moments before subtracting the predictable parts obey the first bound. Conditioning the sum on $z$ removes the innovations completely.

Set $V_k=\sum_{j<k}v_j$. For every smooth strip test the projection proof in §9 give
$$
 E\Big\langle\sum_{j<k} Z_j,d\varphi(z)\Big\rangle
 =\langle j(V_k),d\varphi\rangle_\mu
 =\langle h-R_*^k h,\varphi\rangle_\mu .                               \tag{37}
$$
For the first equality condition on $z$. For the second, integrate each class against the full normalized law and telescope $(I-R_*)V_k$. The final residual is $R_*^k h$. The full tilted denominator, global center, both forces, all cross-origin terms and the original end marginals have thus survived. Projection onto the terminal state of a path without the fresh conditional draws would require the test transport in (36).

The full predictable price, **including cross times**, is
$$
 \begin{split}
 \Big\|\sum_{j<k} j(v_j)\Big\|^2
 &=d_c^{-2}\sum_c\sum_{i,j<k}\langle P_z J_c v_i,P_z J_c v_j\rangle\\
 &\le (2d_c)^{-1}\langle V_k,(I-R_*)V_k\rangle
 =\frac1{16}\sum_{j=0}^{k-1}(c_j-c_{j+k}) .                          \tag{38}
 \end{split}
$$
The class supports in the vector field are disjoint. Apply Jensen and the full row inequality to $V_k$ as a whole before expanding. The last equality telescopes in just one index. Only the orthogonal innovations admit the previous diagonal-only estimate. The integrated crude bound in (38) is $k H/16$ for $h=h_1$, since $\int c_0\le H$. In the band of (16) this alone would allow squared cost $\kappa kH/16$ before paying the residual, already too expensive as a guarantee at $k=1$. The lags are genuine nonnegative quadratic correlations. In the mixed experiment they involve $h_I-h_O$ in **both** slots. At fixed $u$ they can be evaluated with two conditionally independent full extensions of the initial and last states of a stationary $R_*$ path of the given length, using the product of their actual centered forces. For lag zero use two extensions of the same state.

## 12. Avoiding a bound on the whole current

For the wall alone one can cost the divergence (37) at a much later time with no lag input. The argument adapts the polynomial propagation of [Hidden variance §5](HiddenVarianceAndPropagationOfTheCleanWilsonContactScore4D.md#L175) at c25e824cb3 to the **compressed eight classes** on this joint strip. It uses none of that calculation's hypotheses about the size of a slow mode.

If a test uses only indices at least $r>0$, a step $R_c$ can introduce indices down to $r-1$ but no lower. Given the omitted links, class pivots unused by the test integrate to one independently. Used pivots see only their face neighbors. A needed omitted staple can only be at the far end, whose omitted law uses just $Y_w$ by the attachment proof. Moreover
$P R_c v=P v$ for this test. To see it, lift a bounded $Y_0$ test $b$ to the full field. Given the complement of class $c$, $v$ and $b$ use disjoint pivot subsets of a product law. Thus $Q_c(bv)=Q_c b\,Q_c v$ and $\langle b,v\rangle=\langle b,R_c v\rangle$. This is a **full conditional product** identity even if the normalized omitted law couples many origins. Hence for the actual far supports in (10)
$$
                P p(R_*)h=p(1)P h\qquad (\deg p\le w).                 \tag{39}
$$
The property is proved for those inputs before any spectral truncation.

Take integer $k\ge1$. With $T_m$ the Chebyshev polynomial of the first kind, $x^k$ on $[0,1]$ is the expectation of $T_{|S_k|}(2x-1)$ for the sum of $k$ independent steps having masses $1/4,1/2,1/4$ on $-1,0,1$. Substitute $2x-1=\cos\theta$ and multiply characteristic functions. On $|S_k|\le w$ the projected difference is zero by (39), elsewhere its norm costs at most $2\|h\|$. Since the step moment is $\cosh^2(t/2)\le e^{t^2/4}$, the exponential Markov bound optimized at $2w/k$ gives
$$
 \|P(h-R_*^k h)\|\le \delta_k\|h\|,\qquad
 \delta_k=4 e^{-w^2/k}                                                \tag{40}
$$
and one may put $\delta_k=0$ for $k\le w$. This costs the predictable current *as tested*, including every term in (38), without requiring a small global norm. It does not cost the endpoint $R_*^k h$. For example the crossed correlation of the actual $g=P h$ with that endpoint differs from $\|g\|^2$ by at most $\delta_k\|g\|\|h\|$.

### Endpoint tests with the original signs

For $h=h_1$ and $k=\lfloor w^2/(20\log R)\rfloor$ the averaged original stopped experiment at any of the six radii now satisfies
$$
 \left(\int_0^1 D_j^2\,du\right)^{1/2}
       \le 2\left(\int_0^1 c_{2k}\,du\right)^{1/2}
                    +8 R^{-20}\sqrt H .                               \tag{41}
$$
Indeed (40) gives a bound on the near unsmoothed prediction, followed by the same original transfer of (16), with no modified predictive denominator. The equality $\|R_*^k h\|^2=c_{2k}$ uses self-adjointness. The same argument implies $c_{2k}\ge(\|P h\|-\delta_k\|h\|)_+^2$. Thus proving $\int c_{2k}=O(n)$ would be enough and would be a strong statement even at this finite time. No integration over the tilt was replaced by a pointwise assertion. At the contact in §6 the length price uses the right side divided by two and still needs the angle margin.

For the exponential tests use $k=2w$ instead. Write $\widehat h_i=R_*^k h_i$, now at the torus law with the sign and parameter of (18), and $\widehat h_O=R_*^k E_{\mathsf W}[O_\epsilon\mid Y_w]$ at the ordinary law. Put $\widehat d=\widehat h_1^2-\widehat h_2$. In the actual stationary path experiment this is
$$
 \widehat d(z_k)=V_u-\operatorname{Var}(T_{\rm initial}\mid z_k)
$$
where the force is sampled from a full conditional extension of $z_0$ independent of the future given $z_0$. This follows by reversibility for the first two moments. In particular the second score is essential. Equivalently
$$
 \widehat d= R_*^k(h_1^2-h_2)
  -\sum_{i=0}^{k-1}R_*^{k-1-i}
       \big[R_*((R_*^i h_1)^2)-(R_*^{i+1}h_1)^2\big].
$$
The sum uses exactly one conditional variance per step. The original $K_0$ in (18) and the left side of (22), denoted $K_o^{\rm true}$, obey
$$
 \begin{split}
 K_0 &\le 12 H^2 e^{-w/2}+
 \max_\epsilon\int_0^1 P_u[(P\widehat d-\operatorname{Var}_\mu(\widehat h_1\mid Y_0)-b_v)_+]\,du,\\
 K_o^{\rm true} &\le 4 H e^{-w/2}+
 \max_\epsilon\mathsf W[(P\widehat h_O-nc_o/2)_+] .                      \tag{42}
 \end{split}
$$
Here (40) applies to **each** original far input, whose norms are at most $H,H^2,H$, respectively. The square difference costs at most $2\delta_k H^2$ in $L^1$. The near conditional subtraction uses $(P\widehat h_1)^2$ exactly. There is no further subtraction of (38), hidden core variance or heat loss. The estimates (41) and (42) are alternatives to (16) and (17)–(18), (22). The same maximal transfer (19)–(20) works on these prices. With a bound $C_{n,\delta,\mathrm{labels}}e^{-\gamma R}$ on both remaining positive-part terms in (42), a common exponent below $\min(\gamma,1/200)/2$ would suffice. This statement requires all signs and a common $\gamma>0$ before the tuple.

The survival calculation in (40) is also a limit on a proof by martingale orthogonality alone. At the polynomial time in (41) the transported endpoint still gives the original prediction up to the displayed small error. The general bounds $\int c_{2k}\le H$, $\widehat d\le H^2$, $|\widehat h_O|\le H$ do not pay these tests. Controlling the correlated endpoint and both positive parts remains open.

## 13. Two prices can be weakened

### The joint variance test pays the torus energy

On either path of (1), define $V_u,h_i,d_0$ as in §7, retaining the actual $T$ of that path. Put
$$
       \mathcal B_k=P\widehat d-\operatorname{Var}_\mu(\widehat h_1\mid Y_0)
            =(P\widehat h_1)^2-P\widehat h_2,
$$
where $k=2w$ in (42). Under **the same** $P_u$ one has
$$
 P_u d_0=\|P h_1\|^2,\qquad P_u \mathcal B_k=\|P\widehat h_1\|^2,\qquad
 |P_u(d_0-\mathcal B_k)|\le 8 e^{-w/2}\|h_1\|^2 .
$$
Both second scores integrate to zero by stationarity. For the last inequality apply (40) to the first score and use contractivity for both norms. Thus for every one of the six original stopped schedules and $b_v=n C_v/2$,
$$
 \int_0^1 D_j^2\,du\le 4b_v+
    4\int_0^1 P_u[(\mathcal B_k-b_v)_+]\,du+32H e^{-w/2}.                       \tag{43}
$$
In particular the remaining uniform **torus** variance test of (42) would itself pay the torus energy at most $2n C_v+o(1)$, with no added requirement on $c_{2k}$ at a different time. The term $P\widehat h_2$ must still be retained **inside the positive part** for the common-event conclusion. Equations (41) and (43) are alternative estimates.

For the prescribed mixed fillings, the global near prediction of the centered total force is the sum of the individual centered near predictions by product disintegration. Its squared norm is the sum of their squared norms. Thus (43) can use one-origin tests on the individual strips, summed before the single stopped transfer with its factor four. The rules of visiting and stopping need not factor. Even a uniform bounded integral per origin of the positive part in (43) would suffice for that energy. This statement needs the two crossing exponents in each actual mixed law for **every** prescribed exterior. A typical-exterior estimate under the torus does not imply it. The one-origin Fisher length still needs a strict margin below $\pi$ for the angle argument, using squared length at most the right side of (43) divided by four.

### Finite moments in place of a hard oscillation threshold

For the torus, [JointExcessVarianceHyp](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L766) asks for a **restricted expectation** for the oscillation. The pointwise threshold in (22) is sufficient. Here is an alternative that accommodates fluctuations of order one even when their tails at a fixed threshold do not decay with the cutoff.

In the ordinary law take $k=2w$ and $A_\epsilon=P\widehat h_O$ from (42), with $O_\epsilon$ as in (21). Let $s_R=\lceil\alpha R\rceil$ with $\alpha>0$ fixed before the tuple. Put
$$
      M_s(x)=\sum_{j=0}^s x^{2j}/(2j)! .
$$
Suppose for some common $C\ge1$, with the placement and onset of §1, that
$$
                   \max_\epsilon\mathsf W M_{s_R}(A_\epsilon)\le C^n .      \tag{44}
$$
These are specific finite signed replica integrals. Given the original ordinary $Y_0$, sample a strip from its conditional law, take $k$ steps of $R_*$ and draw a full extension of the terminal strip from the normalized ordinary posterior. The conditional expectation of $O_\epsilon$ is $A_\epsilon$. Repeat independently **given that same wall** $2j$ times. The expectation of the product of the $2j$ observables equals the moment in (44). There is no independence of sites in a replica, and the subtraction of the entire box in (21) occurs before multiplication. Finiteness at each cutoff alone gives no bound (44).

There is also a local version with **no joint redraw**. Use $O_i=\lambda_i(d\psi_i(z_i)-H_i)$ and apply the ordinary construction of (40) at each single origin separately, obtaining $A_i$ on its own $Y_{0i}$. In (44) use $A_\epsilon=\sum_i\epsilon_i A_i$ evaluated on the original common ordinary configuration. Indeed for each $i$, every $\mathcal O_j$ is screened from $O_i$ by the inner tangent wall of $Y_{0i}$. The paired wall gives the same conditional mean as the inner wall, by conditional independence. The $L^1$ error bounds add to $4H e^{-w/2}$ by (40) with the one-origin ranges. All the steps below therefore apply without factoring the joint distribution of the $A_i$.

For $s\ge1$, $|x|\le s$, we have $e^{|x|}\le5M_s(x)$. In fact the Taylor sum through $2s$ is at least $e^{|x|}/2$ by the first-moment bound on a Poisson variable of mean $|x|$. Each odd term is at most $\sqrt2$ times the geometric mean of its even neighbors. Thus the Taylor sum is at most $(1+\sqrt2)M_s(x)$. By monotonicity, $M_s(x)\ge e^s/5$ for $|x|\ge s$.

Use the nested $\mathcal O_j$ of (19). On the original ordinary space let
$$
  a_{\epsilon j}=E_{\mathsf W}[A_\epsilon\mid\mathcal O_j],\qquad
  e_{\epsilon j}=E_{\mathsf W}[O_\epsilon\mid\mathcal O_j]-a_{\epsilon j}.
$$
Screening at $Y_0$ expresses $e_{\epsilon j}$ as the conditional expectation of
$E_{\mathsf W}[O_\epsilon\mid Y_0]-A_\epsilon$, with ordinary $L^1$ norm of that input at most $4H e^{-w/2}$ by (40). For $\eta>0$ common, outside a single ordinary set of probability at most
$$
                2^n\left(5C^n e^{-s_R}+\frac{4H e^{-w/2}}{n\eta}\right)   \tag{45}
$$
all $|a_{\epsilon j}|\le s_R$ and $|e_{\epsilon j}|\le n\eta$. Apply the reverse-order maximal inequality to the conditional expectations of $M_{s_R}(A_\epsilon)$ and of the absolute error input, then use convexity and the union over signs. No independence of radii is used.

On this event choose signs once using the **averaged** oscillations. By the exact [coreOsc definition](Aperanton/MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean#L349), the sum of their weighted absolute values equals the maximum over signs of the average of $a_{\epsilon j}+e_{\epsilon j}$. Bound the exponential by the sum over signs. Convexity of $M_{s_R}$ at the average, then conditional Jensen and (44), give restricted expectation at most
$$
              5\cdot 2^n e^{n\eta} C^n\le (10e^\eta C)^n .              \tag{46}
$$
Intersect with the good event of (20). With the remaining variance test of (42) at rate $\gamma>0$, every common rate below $\min\{\alpha,\gamma/2,1/400\}$ works by (45) and (20), with an allowed tuple-dependent prefactor. This uses precisely the upper order $2\lceil\alpha R\rceil$ **at that cutoff**. Eventual estimates for each fixed order with unrestricted dependence of the onset on that order cannot be substituted.

The outstanding torus estimates in this version are the first positive part of (42) at exponential accuracy and (44) with constant base. The mixed one-origin price in (43) is separate. The paper does not prove those hypotheses.

## 14. A two-link hidden variance at every tilt and every complement

This is an estimate on the **original** force, before eliminating any link of §4. It gives a uniform subtraction and an exact zero for the proposed projection of the witness. Neither a clean-patch condition nor a comparison to flat links is used. Take the schedule and either path of §1, including both choices of the mixed exteriors. Write $w_i=u\lambda_i$ locally in this section, independently of the strip width. Set
$$
       K_i=1+12\beta+128w_i,\qquad
       L_i(u)=\frac{8d\,\lambda_i^2}{729 K_i^2}.                         \tag{47}
$$
Here $L_i(u)$ is a scalar variance floor, distinct from a row increment in §6. There is a fixed family of disjoint pairs of links in each core such that, given all links outside all pairs,
$$
       \operatorname{Var}_u(T\mid{\rm other\ links})\ \ge\ \sum_i L_i(u).    \tag{48}
$$
This holds for the explicit conditional kernels at **every** complement. For coarser conditioning it holds almost surely, or pointwise when mixing those kernels by the specified normalized finite-volume integrations.

### The unique mixed term

Use [orientedPlaqHolonomy4D](Aperanton/ClayCompleteJaffeWittenTarget4D.lean#L307), [icnrParTransSpatialPlaq](Aperanton/IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean#L162) and [raw_eq](Aperanton/ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D.lean#L59). At any translated core site $x$ fix all links except
$$
        q=U_1(x),\qquad r=U_l(x+\hat0+\hat k).
$$
Both links, including their terminal vertices, lie in $\Lambda$. On a given head the terms in the sum are the separate products with lower and transported upper magnetic faces. Link $r$ is magnetic only. For $q$ to occur as a magnetic link too, one would need $k=1$ and both links at the same time in the same magnetic face, which fails. As an electric link $q$ occurs at bases $x$ and $x-\hat0$. Only the upper face at $x$ can see time $x_0+1$, and it reads $r$ in its second step. No $1l$ Wilson face can contain both since its time is constant. This proves uniqueness on the torus including translated periodic joins. Overlapping roles of direction 1 in F112 can give terms nonlinear in $q$ alone. They do not give another mixed term. The other heads in a separated tuple do not read these links.

Consequently, after fixing the remaining field, the signed sum $Y_i$ equals
$$
       F(q)+G(r)+q^{\mathsf t}M r+\text{constant},\qquad
       M=8\epsilon_i U^{\mathsf t}\operatorname{diag}(0,1,1,1)V
$$
for orthogonal real four-dimensional maps $U,V$. Indeed $A_x=Uq$ has $q^{-1}$ in the fourth step and $C_x=Vr$ has $r$ in the upper face. Left and right multiplication by fixed unit quaternions and quaternion conjugation are orthogonal. The source factor is exactly $8$, including the full trace. The pair law relative to two probability Haars is
$$
 \frac{\exp L(q,r)}{\int\exp L(q',r')\,dq'\,dr'},\qquad
 L=2\beta\!\sum_{p\ {\rm hitting\ the\ pair}}\operatorname{Re} U_p
       +w_i Y_i(q,r).                                                    \tag{49}
$$
Constants in $Y_i$ may be dropped from both integrals. The global center of $X_u$ is unchanged. No outer $\Delta$ reads this pair. The mixed-path pins affect other factors and the law of the complement, not the displayed ratio at fixed complement.

### From the mixed Hessian to variance

Use the three orthonormal left rotation derivatives on each sphere, $D_a$ for $q$ and $E_b$ for $r$. They are skew-adjoint in the respective Haar references. Write $B_{ab}=D_a E_b Y_i$. At every pair
$$
                         \sum_{a,b}B_{ab}^2\ge64.                         \tag{50}
$$
In fact the three-dimensional image of $M$ meets $q^\perp$ in dimension at least two. More directly in $(\ker M)^\perp$ impose $v\perp r$ and $Mv\perp q$, leaving dimension at least one. A unit vector there has $|Mv|=8$ and the two tangent projections preserve this length. This is a mixed tangent calculation, not differentiation with respect to a trace endpoint.

In the conditional norm of (49) the adjoints are $D_a^*=-D_a-D_a L$ and $E_b^*=-E_b-E_b L$ where the last terms are multiplication. For $D$ any such derivative and smooth real $g$,
$$
                    \|D^*g\|^2=\|Dg\|^2-E[(D^2 L)g^2].
$$
This follows by expanding the square and integrating the cross term with $e^L$. It uses probability Haar on the sphere, hence already includes the Haar Jacobian without a coordinate chart boundary. The normalization in (49) is independent of $q,r$ after the two integrations. For the needed derivatives,
$$
 |D_a^2 L|,\ |E_b^2 L|\le K_i-1,\qquad |D_a E_b L|\le8 w_i .
$$
There are at most six bare faces per link. Across the signed sum a direction-1 link occurs at most four times in electric factors (two bases, two products per base) and at most four times in magnetic factors (two possible positions on each of the two levels). A direction-$l$ link occurs at most four times. With $s$ occurrences in a product the second derivative costs at most $8s^2$ by the product rule along a unit rotation, and $s\le2$. Thus $8\sum s^2\le128$. The mixed estimate uses the unique term. Each of $B_{ab}, D_a B_{ab}, E_b B_{ab}, D_a E_b B_{ab}$ is bounded by 8 by the orthogonal bilinear representation.

Set $\Xi=\sum_{a,b}D_a^* E_b^* B_{ab}$. It is centered in (49) and $E[Y_i\Xi]=\sum E B_{ab}^2\ge64$. For each summand, abbreviate $D_a,E_b,B_{ab}$ by $D,E',B$. Then
$$
 \begin{split}
 \|E'^*B\|,\ \|E'^* D B\|&\le8\sqrt{K_i},\\
 \|D E'^*B\|&\le8\sqrt{K_i}+64w_i,\\
 \|D^* E'^*B\|^2
 &\le64\{(\sqrt{K_i}+8w_i)^2+(K_i-1)K_i\}
       \le192 K_i^2 .
 \end{split}
$$
The second line retains the commutator $-(D E' L)B$. The last uses $8w_i\le K_i/16$. Applying the triangle inequality for all nine summands and conditional Cauchy gives
$$
       \operatorname{Var}_{(49)}(\lambda_iY_i)
       \ge\frac{64^2\lambda_i^2}{81\cdot192 K_i^2}
       =\frac{64\lambda_i^2}{243 K_i^2}.                                \tag{51}
$$
This includes $u=0,1$, both signs and non-flat fields. It also holds for the contribution of this pair to $T$ at fixed complement, since the other terms are constant there.

### Packing, fixed records and the zero projection

In lifted core coordinates partition the sites by time modulo 3 and the three spatial coordinates modulo 2. Use a largest class separately at each origin, with deterministic tie breaking. Its size is at least $d/24$. Distinct selected sites of different times differ by at least 3, and either pair uses only its own time and the next. If their times agree, two first links or two second links have base separation at least 2 in some spatial coordinate. A cross choice of a first and a second link at the two different sites cannot share a Wilson face. For a head product using both, the preceding time argument forces the second link into the upper magnetic face based above the first site $x$. Its two possible bases are $x+\hat0$ and $x+\hat0+\hat k$, so the other site would have to equal $x-\hat k$ or $x$. Both are excluded. These tests use the products in the exponent separately, as permitted by additivity. The box size and separation of §1 preclude an extra periodic identification or a cross-origin term.

Let $\mathcal C$ contain all links outside the selected pairs and independent coins. Given $\mathcal C$ the law is a product of the kernels (49) because no exponent term touches two pairs. The force is additive in the pairs. Every local normalizer uses only that pair's integration variables and the fixed complement. In particular the residual
$$
          r_x=T-E_u[T\mid\text{all links except the pair at }x]
$$
depends on that pair and the complement, and on no other selected pair. It is conditionally centered given $\mathcal C$. The residuals have zero cross expectation given $\mathcal C$ and sum to $T-E_u[T\mid\mathcal C]$. This proves (48) by (51). The same conclusion holds for any actual record or stopping decision in §6 by adjoining its independent coins, since the visited links, their stars and the choice of the next visit all miss the selected pairs. An extra rule that inspects a pair would require its likelihood in (49).

For every $x$ both $\Xi_x$ and $r_x$ have **zero projection** on the joint strip, on its low spectral subspace, and on the separating tangents. Indeed every test there is $\mathcal C$-measurable. A nonzero such witness cannot itself be measurable on the wall, since then its conditional mean there would be the witness. With $F_u=E_u[T\mid\mathcal C]-P_u T$, for any strip eigenfunction,
$$
       P_u[X_u\phi_\nu]=P_u[F_u\phi_\nu],\qquad
       \|F_u\|^2=V_u-\sum_x P_u r_x^2\le V_u-\sum_i L_i(u).              \tag{52}
$$
Here $V_u=P_u X_u^2$ on the given experiment. The equality for a linear combination uses the same $F_u$ for all supports. In particular this computation never replaces the signed square by independent squares of the head contributions. The terms on the right include the full centered conditional means of the pairs with their $\mathcal C$-dependent coefficients. Explicitly split $T=T_{\rm out}+\sum_x t_x$, assigning every term meeting a tested pair to that pair. Then $F_u=T_{\rm out}+\sum_x \int t_x e^{L_x}/\int e^{L_x}-P_u T$ under that conditioning. In the original row of §6 both
$E_-[r_x 1_{G_e} k_e(q)]$ and $E_-[r_x 1_{G_e}]$ vanish by the same argument. The equality holds for the actual stopped prefix almost surely with the original $p_e=E_- k_e>0$ in the denominator. In fact for $q$ it holds simultaneously by continuity. These are not statements about an end row conditioned on seeing the pivot.

Combining (52) with (16), or directly with $D_j^2\le4\|P h_1\|^2$, gives a genuine full-interval subtraction for each $j$,
$$
 \int_0^1 D_j^2\,du
 \le 4\left[P_1T-P_0T-
      \sum_i\frac{8d\,\lambda_i^2}
       {729(1+12\beta)(1+12\beta+128\lambda_i)}\right].                  \tag{53}
$$
This uses $(P_u T)'=V_u$ and the exact integral of $L_i$. The term subtracted inside the bracket is of order $nR^5/\beta$ with fixed head constants. The bracket is still of order $nR^5$. Indeed (2) gives $|P_0Y_i|\le32768d/\beta$ and (3) gives $P_1Y_i\ge(16-3/8)d$ eventually since $\lambda_i/\beta\to\infty$. The change of crossing means costs at most $\sum_i\operatorname{osc}\Delta_i=o(d\sum_i\lambda_i)$. This diagnoses the remaining **upper bound**, giving no lower bound on the actual wall prediction. It is an alternative subtraction to (15). Adding them without a new joint projection would count some variance twice.

One can test even the **exact** subtraction for this chosen grid, without the numerical slack of (51). Let $\mathcal Y=\sigma(Y_0)$, $\mathcal Z$ the whole strip. Both are contained in $\mathcal C$. Then
$$
 \|P h_1\|^2
 = V_u-\sum_x P_u r_x^2
       -P_u\operatorname{Var}_u(F_u\mid\mathcal Z)
       -P_u\operatorname{Var}_u(h_1\mid\mathcal Y).                       \tag{54}
$$
This follows by three nested conditional projections of $X_u$. The first two subtractions give $\|h_1\|^2$. In particular the direction needed for an upper bound on the retained scalar uses an upper bound on $V_u$ and lower bounds on disjoint variance losses.

Choose a second class with the same time residue and all three spatial parities reversed at each origin. Two sites in different classes at the same time differ in all three spatial coordinates. No first links there can occur in the same product. For F123 both would have to be electric. For F112 the product uses only the two spatial directions $1,2$. Two second links likewise could only be in the same magnetic face, which has two spatial directions. A Wilson face containing two parallel links requires transverse displacement one along a single axis. The first-to-second cross test is still $y=x$ or $x-\hat k$. Different times obey the previous separation. Hence the combined conditional product is valid. For the second grid the number of sites per core is at least $d/48$ eventually by the elementary residue counts. Every second-grid residual is measurable in $\mathcal C$ since its local normalizer and numerator miss the first grid. Its pairing with $F_u$ equals its own squared norm. The second-grid residuals are mutually orthogonal, so
$$
              V_u-\sum_{\rm first}P_u r_x^2=\|F_u\|^2
                         \ge \tfrac12\sum_i L_i(u).                     \tag{55}
$$
In particular the first exact subtraction alone leaves at least order $nR^5/\beta$ after tilt integration. The second witnesses also project to zero on $\mathcal Z$. This rules out pricing the low coefficients by the entire first residual norm even with exact local pair integrals. It does not rule out an affordable projected scalar.

## 15. Subtracting the whole region at once

For $\ell=0,w$ take $\mathcal Y_\ell=\sigma(Y_\ell)$ and the law $\rho_{u,\ell}$ of those tangents under (1). Conditional on the wall, separate the free regions as in §6. Index by $a$ the following components carrying a force $T_a$.

* In the torus experiment use one inner region per origin, with force $S_i$. The periodic outer region has no force but contributes to **the joint wall density**.
* In the mixed experiment use one inner region per origin with force $S_i$ and one outer region per origin with force $-\Delta_i$. The outer region uses its prescribed pins. The central regions have no force.

At the inner wall use the links with at least one endpoint strictly inside it, and at the outer wall those with at least one endpoint strictly outside it within the filling, excluding fixed pins. Distinct regions meet only through fixed tangents, by whole-face span one. The width assumptions of §6 ensure that (49) is entirely internal to an inner region. For each region define $Z_{a,\ell}(u,y)$ by integrating its ordinary Wilson exponent plus $uT_a$ against product Haar at fixed wall $y$, including all faces involving its free links once. The mixed ordinary base is at $y_i$ of §1, distinguishable from the variable wall. Terms involving only fixed data can be allocated consistently to the base. Put
$$
 l_a=\log\frac{Z_{a,\ell}(u,y)}{Z_{a,\ell}(0,y)},\quad
 m_a=\partial_u l_a,\quad v_a=\partial_u^2 l_a,\qquad
 q(u)=\log P_0 e^{uT}.
$$
All $m_a,v_a$ are the conditional means and variances of the **signed** contributions with their own region normalizers. The joint prediction and variance are
$$
 \frac{d\rho_{u,\ell}}{d\rho_{0,\ell}}=\exp(\sum_a l_a-q),\qquad
 g_\ell=\sum_a m_a-q',\qquad
 I_\ell=P_u g_\ell^2=q''-\sum_a \rho_{u,\ell}v_a .                       \tag{56}
$$
These follow by conditional product integration, then the law of total variance. In particular $g_0=P h_1$ and $g_w=h_1$. For the low modes in (16) the coefficients are exactly $\sum_a\langle m_a-\rho_{u,w}m_a,\phi_\nu\rangle_\mu$ at $\ell=w$. The global square includes both orders of every mixed pairing. This gives a joint norm bound on the whole low projection by $I_w$ and the direct stopped estimate $D_j^2\le 4 I_0$. The two are alternatives. Passing from $I_w$ to $I_0$ costs the last conditional variance in (54) once. One must not subtract the grid loss from (56) again.

### Signed profile variation and a deterministic sufficient bound

Fix either wall. For any probability $\zeta_a$ on its component boundary, independent of $u$, the integrated identity is
$$
 \int_0^1 I_\ell\,du=\sum_a\left[
  (\rho_{1,\ell}-\zeta_a)m_a(1)-(\rho_{0,\ell}-\zeta_a)m_a(0)
        +\int_0^1(\zeta_a-\rho_{u,\ell})v_a(u)\,du\right].                \tag{57}
$$
Here $\rho$ acts by its appropriate marginal. Indeed $q'(i)=\sum_a\rho_{i,\ell}m_a(i)$ at the two endpoints, and the frozen integral of $v_a$ is exactly the change of $m_a$. In particular, taking $\zeta_a=\rho_{0,\ell}$ removes the entire initial derivative and the last term keeps the difference of wall measures **inside** the signed integral. This removes the individual leading extensive slopes algebraically. It does not bound the remaining integral.

There is a sufficient test using only independent calculations on one region at a time. Set $\underline v_a(u)=\min_y v_a(u,y)$ and use
$$
  0\le\int_0^1 I_\ell\,du\le
  \sum_a\left[\max_y m_a(1,y)-\min_y m_a(0,y)
                      -\int_0^1\underline v_a(u)\,du\right].             \tag{58}
$$
Continuity on the compact wall gives all extrema, and the inequality follows directly from (56). Each bracket is nonnegative by comparison to any fixed boundary throughout the tilt. A common constant upper bound per bracket would give an $O(n)$ bound even for arbitrarily many separated origins with the specified fixed-tuple onset, without a tensorization claim for the wall. It suffices, for example, to bound the sum of the endpoint ranges and $\int_0^1(\max_y v_a-\min_y v_a)\,du$ per region. Here the min and max are taken **before** integrating. Replacing the integral of the minimum by the minimum of the integrals reverses the useful direction. At $\ell=0$ one can also use (57) with the actual marginal prices if the extrema are too expensive.

### What the actual fixed-boundary estimates pay

For the inner contribution a sharper endpoint estimate uses the same saturating SU(2) configuration of §2 (the chosen links lie in a circle subgroup). In its cap proof now take chord $\lambda_i^{-1}$ at each edge, for $\lambda_i\ge1$. The deficit $16d-Y_i$ on the caps is at most $144d/\lambda_i$. The negative log of their ordinary probability is at most $128\beta d+32d[\log(1/b_0)+3\log\lambda_i]$ at the same eventual onset, since $Q\le96d$ and $6144\beta M^3\le32\beta d$ eventually. This holds at every fixed complement of $\Lambda$. Concavity of the negative log Laplace transform, as in (3), gives
$$
 0\le\lambda_i(16d-P_1[Y_i\mid y])
 \le d[144+128\beta+32\log(1/b_0)+96\log\lambda_i]=:A_i                 \tag{59}
$$
also at every fixed wall by mixture. At zero tilt (2) gives $|P_0[Y_i\mid y]|\le32768d/\beta$. Thus at **each fixed** inner wall,
$$
 \left|\int_0^1 v_a(u,y)\,du -16d\lambda_i\right|
        \le A_i+32768 d\lambda_i/\beta .
$$
The deterministic ordinary centering in $S_i$ cancels in this difference. For the outer component the corresponding integral lies between zero and $\operatorname{osc}\Delta_i$. The actual integral of $V_u$ on the torus or mixed law differs from $16d\sum_i\lambda_i$ by at most $\sum_i[A_i+32768d\lambda_i/\beta+\operatorname{osc}\Delta_i]$ by the same endpoint computation. This is a two-sided leading estimate. It concerns the total and the frozen integrals separately. It does **not** give the same accuracy for the subtraction at moving wall weights.

For example, with the initial marginal as reference in (57), the terminal signed expectation error is bounded by $\sum_i(A_i+\operatorname{osc}\Delta_i)=O(nR^4\log R)$, saving a power up to a logarithm. A positive bound of order one per origin still needs the signed moving variance term together with that error. From (48), $\underline v_a(u)\ge L_i(u)$ for an inner component. Inserting only this proved floor in (58) still leaves order $nR^5$. Even perfect agreement of the **integrals** at different frozen walls would not justify moving the minimizing boundary through the integral.

One can localize the expensive tilt range without a choice of wall. For $\beta\le t\le\min_i\lambda_i$ and $u_0=t/\min_i\lambda_i$, (59)'s cap argument at parameter $u_0\lambda_i$ gives
$$
 \int_{u_0}^1 I_\ell\,du\le P_1T-P_{u_0}T
       \le\sum_i(A_i/u_0+\operatorname{osc}\Delta_i).
$$
The same estimate with factor four applies to each stopped energy. For $t=\beta^2$ this costs $O(nR^5/\beta)$ on the late interval. On $[0,\beta/(16\max_i\lambda_i)]$, (2) gives the same order as (9). Consequently the order $nR^5$ of the **total** integrated variance already occurs between those two cutoffs, on an interval shrinking to zero. The bounds do not assert a comparable projected cost there. A proof at fixed positive tilts without quantitative control of the onset in $u$ would miss that interval. Equations (56)–(59) leave (42)'s positive-part test and (44)'s moment test separate.

## 16. The actual low coefficients from a frozen wall profile

Equations (56)–(58) bound a norm. Here is a different use of the wall profile, as an **exact input** to the spectral filter. Take $\ell=w$ in §15 and work at fixed $u$. A conditional variance profile by itself loses the affine part of a log partition. For a component put
$$
  p_a(u,y)=m_a(0,y)+\int_0^u v_a(t,y)\,dt
   =l_a(1,y)+\int_0^1
       [t\,1_{t\le u}-(1-t)1_{t>u}]\,v_a(t,y)\,dt .                     \tag{60}
$$
The equality follows by integrating $l_a''=v_a$ with $l_a(0,y)=0$. Both expressions equal $m_a(u,y)$. In particular the second formula needs the actual conditional log partition **relative to the ordinary filling at that same wall**. There is no cancellation of its wall dependence by normalization. Set $p_\Sigma=\sum_a p_a$ and $\sigma_\Sigma=\sum_a v_a$. With $\rho=\rho_{u,w}$ and $y=Y_w$ the conditional moments under the tilted law are
$$
 \begin{split}
 E_u[T\mid y]&=p_\Sigma,&
 E_u[T^2\mid y]&=\sigma_\Sigma+p_\Sigma^2,\\
 h_1&=p_\Sigma-\rho p_\Sigma,&
 h_2&=\sigma_\Sigma+h_1^2-q''(u),&
 q''(u)&=\rho\sigma_\Sigma+\rho h_1^2 .
 \end{split}                                                            \tag{61}
$$
This uses independence only of the separated **fillings at fixed tangents**. The distribution $\rho$ includes the ordinary central normalizer, the periodic exterior where present, and the simultaneous tilt $e^{\sum l_a-q}$. On a mixed path $p_\Sigma$ adds the contributions of $S_i$ and $-\Delta_i$. Squaring it includes their negative cross term before any projection. On the torus every product of different signed slots uses this same $\rho$. No coordinate of an actual prefix is redrawn in (60).

Let $C_u\phi=E_{\mu_u}[\phi\mid Y_w]$ on the joint strip at this tilt and $P_u^{\rm near}\phi=E_{\mu_u}[\phi\mid Y_0]$ (the $P$ of §6). For an orthonormal positive-energy eigenbasis of $K_u$, put $\chi_{\nu,u}=C_u\phi_{\nu,u}$. Their means vanish. In the real convention of §6,
$$
 \begin{split}
 b_\nu &=\rho[\chi_{\nu,u} p_\Sigma],\\
 e_\nu &=\rho[\chi_{\nu,u}(\sigma_\Sigma+h_1^2)],\\
 G_{\nu\nu'}&=\langle P_u^{\rm near}\phi_{\nu,u},
                          P_u^{\rm near}\phi_{\nu',u}\rangle_{\mu_u}.
 \end{split}                                                            \tag{62}
$$
The first two are exactly $P_u[X_u\phi_{\nu,u}]$ and $P_u[(X_u^2-V_u)\phi_{\nu,u}]$ by the tower and (61). In (60) the integration over $t$ changes **only** the frozen filling. For example the contribution of the variance term to $b_\nu$ in the first formula is $\sum_a\int_0^u\rho[\chi_{\nu,u}v_a(t,\cdot)]dt$. Neither $\rho$ nor $\chi$ here is evaluated at $t$. Replacing them by their values at $t$ would need a separate change of law and an identification of the varying spectral subspaces. Fubini is at fixed cutoff with bounded forces. Measurability of the assembled spectral operators follows as in §6.

With $B_\nu=e^{-s\nu}b_\nu$ on $0<\nu\le\kappa$, (14) gives the two-sided estimate
$$
 \left|\,\|P h_1\|-\sqrt{B^{\mathsf t}G B}\,\right|\le H e_*,
 \qquad
 \left(\int D_j^2\right)^{1/2}
       \le 2\left(\int B^{\mathsf t}G B\right)^{1/2}+2H e_* .            \tag{63}
$$
The integrals are over the full unit tilt interval. The Gram matrix is positive semidefinite and bounded above by the identity by conditional Jensen. It can have a kernel. No inverse or diagonal substitution is needed. This is sharper than dropping the near projection in (16). With that equation's values of $s,\kappa$, the integrated quantity under the radical is the remaining price for this approach to the unflagged wall norm. It is sufficient for the flags by the original transfer and does not assert every stopped rule sees that norm.

For the other cutoff of §7, put $b_0^{\rm near}=\sum e^{-s\nu} b_\nu P\phi_{\nu,u}$ and $e_0^{\rm near}=\sum e^{-s\nu} e_\nu P\phi_{\nu,u}$ on that larger interval of positive spectrum. Then
$$
 P_u\big|d_0-\big[(b_0^{\rm near})^2-e_0^{\rm near}\big]\big|
                  \le 3 H^2 (1+2D\sqrt{s})e^{-w/4} .                    \tag{64}
$$
This is (17) with (62), so the pointwise square must be formed before taking any positive part. For the oscillation at the ordinary law use instead the local conditional means of $\epsilon_i\lambda_i(d\psi_i(z_i)-H_i)$ in place of $p_a$, summed over inner regions in the first line of (62). Those means are not inferred from $v_a$. Equation (22) or the alternative (44)–(46) then applies. In particular no extra initial-mean assumption has been inserted into the common-event implication.

There is an elementary physical size check on the missing datum $l_a(1,\cdot)$ for an inner region. Two boundary values affect the free weight only through faces meeting wall tangents. Each tangent has six incident faces, with log-weight difference at most $4\beta$ per face. For $L_a$ tangents, comparison in numerator and denominator gives oscillation at most $48\beta L_a$, uniformly in the core tilt. The same estimate holds for the outer component whose changed crossing is away from the tangents. This price is $O(\beta R^3)$ per component, much too large by itself. The scalar projections in (62) would have to use more of the sign or more decay than this comparison. Treating the affine part as zero in the first formula of (60) would set the centered initial prediction to zero without proving that it vanishes.

## 17. Which statistic differentiates the wall law?

The parameter $u$ in (1) multiplies $T$ itself. The single raw signed sum $Y_i$ of §1 has coefficient $u\lambda_i$ up to constant offsets. The two experiments have
$$
 \partial_u\log p_F=X_u=T-P_u T,\qquad
 T=\begin{cases}
       \sum_i\lambda_i(Y_i-\mathsf W Y_i)&\text{torus},\\
       \sum_i[\lambda_i(Y_i-\mathsf W Y_i)-\Delta_i]&\text{mixed}.
    \end{cases}
$$
Here $p_F$ is the normalized full density. In the second line the reference is ordinary at the prescribed pins. Relative to the maximizing pins the same path has exponent $\sum_i[u S_i+(1-u)\Delta_i]$ before normalization. In the original parameter $t=1-u$ its score is $-X_u$. The mixed prediction reverses sign on reversing this parametrization, with the same integrated squared price.

For fixed tangents $W$, the normalized conditional kernel has derivative of log density $T-E_u[T\mid W]$. For a fixed bounded observable $A$, differentiation of the numerator and the **same** denominator gives
$$
 \partial_u\{E_u[A\mid W]-P_u A\}
   =\operatorname{Cov}_u(A,T\mid W)-\operatorname{Cov}_u(A,T).          \tag{65}
$$
For a differentiable $A_u$ with dominated derivative add $E_u[\partial_u A_u\mid W]-P_u\partial_u A_u$. Consequently (60) applies with $v_a$ for $T_a$: at fixed wall all *other* contributions use conditionally independent regions, so $\operatorname{Cov}_u(T_a,T\mid W)=v_a$. The corresponding global derivative is $\sum_b\operatorname{Cov}_u(T_a,T_b)$, not just the diagonal. The full $X_u$ has derivative $-q''(u)$ as a function on the field, and its conditional mean has derivative $\sigma_\Sigma-q''$. For $Y_i$ alone the conditional derivative of its mean is $\lambda_i\operatorname{Var}_u(Y_i\mid W)$ and its global derivative includes all other heads and the negative mixed crossing terms. For an arbitrary $A$ the exact coefficient replacing $b_\nu$ is
$$
 \rho_{u,w}\left[\chi_{\nu,u}
       \left(E_0[A\mid Y_w]+\int_0^u\operatorname{Cov}_s(A,T\mid Y_w)\,ds\right)\right].
                                                                         \tag{66}
$$
Here $A$ is fixed across the integral. The mean of $\chi_{\nu,u}$ kills the global centering constant at the final parameter. The same $e^{-s_{\rm heat}\nu}$ filter and $G$ of (62)–(63) apply. For $h_2$, (61) instead computes the conditional second moment directly. For the actual oscillation (21), (66) at zero uses just the initial datum. Neither is obtained by assigning an individual variance derivative to that different observable.

One further distinction concerns the clean row. Freeze a disclosed prefix, its independent coins and the next unobserved link, meaning its **index** only. Work with the canonical filling of this fixed prefix for the derivative. Write $b=E_-1_{G_e}$, $f(q)=E_-[1_{G_e} k_e(q)]/p_e(q)$, $m=E_- X_u$, and $s(q)=\partial_u\log p_e(q)$. The kernel $k_e$ and the flag have no explicit $u$ dependence. At fixed prefix the conditional score before the observation is $X_u-m$. Hence
$$
 s(q)=E_-[X_u k_e(q)]/p_e(q)-m,\qquad
 L_e(q)=\partial_u(f(q)-b)+f(q)s(q)+(f(q)-b)m .                          \tag{67}
$$
Indeed differentiating the numerator of $f$ gives $E_-[(X_u-m)1_{G_e}k_e(q)]$ and the quotient rule subtracts $f s$. Differentiating $b$ gives $E_-[(X_u-m)1_{G_e}]$. Subtraction proves (67), including the last term from global rather than prefix centering. This is not a log derivative of a normalized clean sublaw. The formula uses the canonical kernel even for a prefix at which the actual policy changes with $u$. It is evaluated on visits at their own $u$, without differentiating a moving policy or a support restriction. The spectral route uses (65) **before** the stopped observation map, then (16) or (63). A derivative of the flagged row is unnecessary there.

## 18. The affine datum really can reach the wall

There is a strict finite-cutoff test on the actual ordinary torus. Use **one origin**, $M\ge2$, either head and either sign, $\beta>0$ and $N>8R+8$ with the periodic and strip conditions above. At $u=0$ the wall predictions of each of the following centered quantities are nonzero in $L^2$ at either separating wall:
$$
 \psi(0),\qquad H_{\rm box}=\sum_{v\in V}\psi(v),\qquad
                  d\psi(0)-H_{\rm box} .                                 \tag{68}
$$
Translate the origin to zero. Multiplication by a nonzero signed normalization preserves this conclusion. The test also works on the actual annulus means for a single center and on its averaged oscillation. This will prove visibility without exposing an extra core link. It does not give a lower bound of order one for any filtered mode.

### Slice kernel and a nonzero insertion

Use time direction zero and the transfer argument of [Signed seam spectrum §3](SignedSeamSpectrumAndTheCriticalWilsonWindow4D.md#L261) at 4892d5454d. For spatial slices $X,V'$ let $a(X)$ be the square root of the spatial Wilson weight. Introduce temporal links $g_x$ between the slices. The transfer kernel is
$$
 \mathcal T(X,V')=a(X)a(V')\int
 \exp\!\left(2\beta\sum_x\sum_{j=1}^3
      \operatorname{Re}\big[g_x V'_j(x)g_{x+\hat j}^{-1} X_j(x)^{-1}\big]\right)\,dg ,
$$
where the sum ranges over all spatial sites and three spatial directions. Denote insertion of one raw $E(x)$ in this integral by $\mathcal K_x^{\rm raw}$ and subtract $\mathsf W E(0)\mathcal T$ for $\mathcal K_x$. The kernels are continuous and separately spatial gauge invariant by changing the temporal variables. They are real symmetric. Interchange the slices and invert all $g_x$. Conjugating the reversed electric plaquette by $g_x$ gives $A^{-1}$ and conjugating the reversed transported magnetic difference gives $B-C$. The two signs cancel in the dot product. This uses precisely the transporter in §14.

On the invariant space $\mathcal T$ is positive injective. In detail, before vertex averaging and multiplication by $a$ on both sides the kernel is a product of $e^{2\beta X_e\cdot V'_e}$. Expanding in powers shows its quadratic form is a positive weighted sum of squared tensor moments. At $\beta>0$ their joint vanishing implies the function is zero by polynomial density. The product commutes with vertex gauge transformations by the quaternion isometries. Gauge averaging is the identity on invariants and multiplication by $a$ is bounded invertible there. Off invariants all the integrated kernels vanish. Thus we may use the positive eigenvalues of the compact $\mathcal T$ on the invariant space. The torus denominator is $\operatorname{Tr}\mathcal T^N$ by product integration.

Nonvanishing must be checked **after** integrating the temporal links. Set the lower slice to identity and write $Z(V')$ for the temporal integral with no $a$ factors. For the perturbations below all upper $kl$ plaquettes of interest lie in the circle generated by a fixed unit imaginary quaternion $b$. If at $x$ this plaquette is $e^{b\theta}$, the normalized raw insertion is
$$
 \frac{\mathcal K_x^{\rm raw}(1,V')}{\mathcal T(1,V')}=
            -\frac4\beta\sin\theta\;\partial_{\phi_x}\log Z(V'),             \tag{69}
$$
where $\partial_{\phi_x}$ varies $V'_1(x)$ by left multiplication by $e^{b\phi_x}$ **inside the bare integral**. Indeed cyclic conjugation by $g_x^{-1}$ brings the electric factor to $V'_1(x)g_{x+\hat1}^{-1}g_x$ and the magnetic difference to the upper plaquette minus identity. Differentiating the real part inserts minus the dot product with $b$. No derivative of the magnetic coefficient or the spatial weight is taken.

For one link $V'_1(0)=e^{b\phi}$ with all other upper links identity, $\partial_\phi^2 Z(0)<0$. Here is a proof for every positive $\beta$. Expand the temporal bond weights into powers of the real inner products $\langle g_x V'_j(x),g_{x+\hat j}\rangle_{\mathbb R^4}$. At a vertex the uniform sphere moment of odd degree is zero. At degree $2s$ it is a sum of all index pairings times $1/[4\cdot6\cdots(4+2s-2)]$, by writing a standard four-dimensional Gaussian as an independent radius and uniform direction and expanding its exponential moment. Each pairing system contracts the bond matrices into traces of products around closed walks, using transposes on reversed steps. Each product is orthogonal, so its real four-dimensional trace has modulus at most four, attained positively at identity. Every term therefore has its maximum at identity, including products of traces. The sum converges there by the exponential expansion and positivity. Already the multi-index using once the four bonds of one elementary spatial square through the changed link and zero elsewhere gives
$$
              (2\beta)^4\,4^{-4}\,4\cos\phi .
$$
Subtract the entire series from its identity value term by term, keeping just this loss. Smoothness of the integral gives $-\partial_\phi^2 Z(0)\ge (2\beta)^4/64$. No sign of the other trace products away from identity was assumed.

For F112 take this perturbation alone. Only the plaquette at $0$ in the spatial core has a nonidentity $12$ holonomy, since the other incident one starts at $-\hat2$ outside the core. It equals $e^{b\phi}$, so (69) is nonzero at sufficiently small positive $\phi$. For F123 first choose a small positive $\phi$ with $\partial_\phi Z\ne0$, then perturb also $V'_2(0)=e^{b\theta}$ for small positive $\theta$. The derivative stays nonzero by continuity. Only the $23$ plaquette at zero in the core is affected, since the other starts at $-\hat3$. In both cases the raw insertion at zero and its spatial core sum are nonzero while all raw insertions vanish at the identity pair of slices. Hence neither kernel is a constant multiple of the transfer. Also $\mathcal K_0$ is not invariant under all spatial translations, since a different site in the spatial core has zero raw insertion in the same example. Continuity and full support turn each strict kernel difference into a nonzero operator.

### A test entirely outside all the required radii

Use a length-$M$ slab from time 0 to $M$. Write $C=\sum_{x\in[0,M-1]^3}\mathcal K_x$. The three insertions $B$ for (68), in order, are
$$
  B_s=\mathcal K_0\mathcal T^{M-1},\qquad
  B_b=\sum_{j=0}^{M-1}\mathcal T^j C\mathcal T^{M-1-j},\qquad
  B_o=d B_s-B_b .                                                       \tag{70}
$$
The first is nonzero by injectivity and dense range on invariants. The second has the matrix of $C$ multiplied entrywise by strictly positive $\sum_j \lambda_p^j\lambda_q^{M-1-j}$, where $\lambda_p,\lambda_q$ here are transfer eigenvalues, independent of the tilt notation. For the third take a complex orthonormal eigenbasis diagonalizing also the commuting spatial translations on each positive eigenspace. These translations are unitary and form a finite abelian group. Because $\mathcal K_0$ is not translation invariant it has a nonzero matrix element between different translation characters. By symmetry of the kernel choose its order with $\lambda_p\le\lambda_q$. On this entry $C$ is the entry of $\mathcal K_0$ times a sum of character ratios over the spatial box. This sum has absolute value strictly less than $M^3$, since the box contains zero and all three unit steps. Thus the absolute value of the entry of $B_b$ is strictly less than $M^4\lambda_q^{M-1}|(\mathcal K_0)_{pq}|$. The subtraction in $B_o$ cannot annihilate this entry.

Reflect the entire slab to the slab starting at $N/2$ by sending time $t$ to $N/2+M-t$ modulo $N$ and inverting each reversed temporal link. Denote the reflected observable by $F^\#$ for $F$ in (68). It reads only links whose bases are at time distance at least $N/2-M>2R$ from zero. Its insertion is $B^*$ by change of integration variables. At $g=N/2-M>0$, exact finite-torus integration gives
$$
  A=\mathsf W[F F^\#]
   =\frac{\operatorname{Tr}(B\mathcal T^g B^*\mathcal T^g)}
          {\operatorname{Tr}\mathcal T^N}
   =\frac{\sum_{p,q}|B_{pq}|^2\lambda_p^g\lambda_q^g}
          {\sum_p\lambda_p^N}>0 .                                       \tag{71}
$$
No limiting vacuum or simple largest eigenvalue is needed in (71). In particular the test has nonzero norm in the reflection form across the two equal free intervals. Equivalently at this separation the reflection form on these insertions is a positive Hilbert–Schmidt Gram form with representatives $\mathcal T^{g/2} B\mathcal T^{g/2}/\sqrt{\operatorname{Tr}\mathcal T^N}$. The fractional powers make sense even for an odd free interval.

For either wall, conditioning $F^\#$ on the wall gives a genuine wall test of norm at most $\|F\|_2$ by invariance under reflection. Conditional independence of the deep and remote regions gives
$$
  \big\langle E[F\mid Y_\ell], E[F^\#\mid Y_\ell]\big\rangle=A,\qquad
  \|E[F\mid Y_\ell]\|\ge A/\|F\|_2 .                                     \tag{72}
$$
For every $\mathcal O_j$ of (19), $F^\#$ is already measurable and pairs with $E[F\mid\mathcal O_j]$ to give the **same** $A$. Hence so does their arithmetic radius average. For the first and third entries these averages are the centered site annulus and the interior oscillation exactly. For the second entry this tests the initial mean needed in (60), after multiplying by the signed normalization. The independence used in (72) is at a fixed common wall. Neither the individual kernel probes at specified slices nor the hidden pair of §14 are being supplied to the predictive rule.

### What energy cutoff is justified?

At fixed thermal circumference, increasing one free interval from $g$ to $g+t$ decreases the other from $g$ to $g-t$. The factors then involve ratios of transfer eigenvalues. One cannot use a Laplace transform with a nonnegative generator for that variation merely by reflection positivity.

At the balanced pair in (71) there is an exact **different** construction. Let $\lambda_*$ be the largest transfer eigenvalue, $\tau_p=\lambda_p/\lambda_*$, $Z_N'=\sum_p\tau_p^N$, and define the Hilbert–Schmidt vector $\Psi_{pq}= B_{pq}/(\lambda_*^M\sqrt{Z_N'})$. On that space use the nonnegative diagonal generator $\mathcal H$ with eigenvalues $-\log\tau_p-\log\tau_q$, on its square-summability domain with these weights. Then $A=\langle\Psi,e^{-g\mathcal H}\Psi\rangle$. The zero space is spanned by the top-to-top entry. In fact the continuous strictly positive kernel gives a simple largest eigenvalue: replacing a real maximizer by its absolute value strictly increases the quadratic form if it changes sign on sets of positive measure. A nonnegative maximizer is everywhere positive by the eigen-equation, excluding two orthogonal real maximizers. The complexification gives the same simplicity.

Thermal centering is $\sum_p B_{pp}\lambda_p^{N-M}=0$. It does **not** justify dropping $B_{**}$. Since $B\ne0$, this centering also proves $B$ cannot be supported solely on the top entry. Thus
$$
 A_+=A-\|\mathbf1_{\{0\}}(\mathcal H)\Psi\|^2>0,\qquad
 \|\mathbf1_{(0,\Lambda]}(\mathcal H)\Psi\|^2
        \ge A_+-e^{-g\Lambda}\|\Psi\|^2 .                                 \tag{73}
$$
Split the spectral integral into zero, $(0,\Lambda]$, and $(\Lambda,\infty)$ to prove the inequality, which for a general fixed vector holds for each time $t\ge0$ with the corresponding pairing at $t$. For example $\Lambda=g^{-1}\log(2\|\Psi\|^2/A_+)$ gives at least $A_+/2$ here. Only the value at $g$ was identified with the balanced physical correlation, and this choice of cutoff has no uniform physical upper bound from the argument.

For the **strip** operator $K_0$ at zero tilt instead take $h=E[F\mid Y_w]$, $U=\|F\|_\infty$. Its constant mode vanishes by centering. From (11), the gradient estimate there and (72),
$$
 \|\mathbf1_{(0,L]}(K_0)h\|^2\ge (A/\|F\|_2)^2-D^2U^2/L .
$$
Indeed the high tail costs at most $\|dh\|^2/L$ before projection onto the near wall. More directly (63) gives $\sqrt{B^{\mathsf t}G B}\ge(A/\|F\|_2-U e_*)_+$ for the coefficient vector of this $F$ at the actual filter. Here $B$ in the Gram form denotes the vector in §16, not the insertion operator. Strict positivity in (71) does not put the pairing above the error at the prescribed $\kappa$. The estimates establish physical visibility at fixed cutoff and the need to retain the initial datum. They do not give a rate in $N,\beta,R$, a uniform-in-tilt statement, a multi-origin lower bound, or the missing upper bound on signed energy.

## 19. A quantitative cutoff comparison directly on the strip

The thermal tensor product of §18 is not used here. Work at each fixed $u$ on $L^2(\mu_u)$ of the entire strip of §6. This gives a second operator with **the same state space and center**, a comparison of its low projections at separated cutoffs, and a finite sequence of conditional steps with a bound on the error in the tested scalar. It does not assume a uniform inverse of either generator.

### The two conditional generators

Partition links by parity of the depth index of §6, not by the eight classes of §11. Let $K_i=d_i^*d_i$, $i=0,1$, differentiate on parity $i$ only. The subscript on these two operators denotes parity here, not $u=0,1$. The adjoint uses the true strip density $p$. Equivalently the generators are formed fiberwise with
$$
            p(z_i,z_{1-i})\big/\int p(v_i,z_{1-i})\,dv_i .
$$
Here $z_i$ is the block of all coordinates of that parity. Product Haar is the reference for integration. On each compact fiber this is a smooth strictly positive weight and the form closure is the corresponding weighted Sobolev space. Integrating the closed forms over the other coordinates gives the partial operators. In particular $K=K_0+K_1$ on smooth functions and as a form sum. Smooth functions are a core for the full operator, by ellipticity on the closed product, or by smooth approximation in the graph norm of the round Laplacian with bounded smooth first-order perturbation. Neither parity need have a uniform Poincaré constant.

Every factor of the density is either supported at one index, or at two consecutive indices. This includes the integrated factors at both ends by §6. Thus, given the opposite parity, distinct indices of a parity have separate conditional laws. At **one** index the generator is allowed to couple every link and origin there. Define for $b>0$ (an operator parameter here)
$$
  R_i=b(b+K_i)^{-1},\quad R_p=(R_0+R_1)/2,\qquad
  B_b=2b(I-R_p).
$$
These $R_i$ preserve $\mu_u$ and constants and are positive self-adjoint contractions. They are Markov kernels by integrating the conditional heat kernels over an independent exponential time of rate $b$. Conditional on that time the different depth components in the selected parity evolve independently with the other parity held. The time itself is shared in one resolvent. This construction uses the actual marginal potentials, including any long interactions within an end. No selected patch or boundary value is resampled from a bare law. The span of the constant function is the entire zero space of $B_b$: vanishing of the positive form forces both parity gradients to vanish, hence the function is constant by connectedness. This is also the zero space of $K$.

### The mixed term and the comparison

For a smooth real $v$,
$$
        \|K_0 v\|^2+\|K_1 v\|^2
             \le\|K v\|^2+36\beta\|dv\|^2.                               \tag{74}
$$
To check the sign, take unit rotation derivatives $D_a,D_c$ on different parities. Because they act on different links,
$$
 \langle D_a^*D_a v,D_c^*D_c v\rangle
     =\|D_aD_c v\|^2-\int (D_a D_c\log p)(D_a v)(D_c v)\,d\mu_u .
$$
This follows by moving $D_c$ through $D_a^*$, retaining its commutator. Sum over the orthonormal frames. The entire cross-parity Hessian comes from retained Wilson plaquettes, since both endpoints of every integrated Hessian block have the same index. Its mixed operator norm is bounded by $36\beta$ by the incidence bound in §6. Twice the bilinear term in absolute value is bounded by $36\beta\|dv\|^2$. Keeping the nonnegative mixed derivative squares on the lower side of the expansion of $\|Kv\|^2$ gives (74).

Put $c=36\beta$. In quadratic form order I obtain
$$
                \frac{bK}{K+b+c}\ \le\ B_b\ \le\ K .                    \tag{75}
$$
The right inequality uses $b x/(b+x)\le x$ in the two partial operators. For the other direction, for any $f\in L^2$ and smooth $v$, apply Cauchy to the two pairs of factors using spectral calculus in each parity:
$$
 |\langle f,Kv\rangle|^2
 \le\langle f,B_b f\rangle\sum_i(\langle v,K_i v\rangle+b^{-1}\|K_i v\|^2)
 \le b^{-1}\langle f,B_b f\rangle\langle v,K(K+b+c)v\rangle .
$$
The first pair of multipliers is $\sqrt{bx/(b+x)}$ on $f$ and $\sqrt{x(b+x)/b}$ on $v$. Take $v=(K+b+c)^{-1}f$ by full graph-norm approximation in the last inequality. Cancellation of the common nonnegative scalar gives (75), with zero trivial. This proves the comparison even though $K_0$ and $K_1$ need not commute.

For $a>0$ write $S_A(a)=a(a+A)^{-1}$. Then
$$
 0\le S_{B_b}(a)-S_K(a)\le\frac{a+c}{b}I.                               \tag{76}
$$
Inversion reverses form order by the variational formula for a positive resolvent. The upper comparison reduces to
$$
 \frac{a x(x+c)}{(a+x)[a(x+b+c)+b x]}\le\frac{a+c}{b},\qquad x\ge0 .
$$
For positive-spectrum projections $\Pi_A(a)=\mathbf1_{(0,a]}(A)$ it follows that
$$
 \begin{split}
 \|(I-\Pi_{B_b}(2a))\Pi_K(a)\|,\quad
 \|(I-\Pi_K(2a))\Pi_{B_b}(a)\| \ \le\ 6(a+c)/b .                         \tag{77}
 \end{split}
$$
Here both products vanish on constants and have no constant output. For clarity, on the source range the corresponding $S$ is at least $1/2$, and on the centered target range its counterpart is at most $1/3$. With $X$ the cross projection, $X S_{\rm src}-S_{\rm dst} X$ is the compression of the difference in (76) in the appropriate order. Multiply it on the left by $e^{tS_{\rm dst}}$ and on the right by $e^{-tS_{\rm src}}$, then integrate from zero to infinity. The integral equals $X$ and costs at most $\int_0^\infty e^{-t/6}dt=6$ times the difference norm. This is a quantitative comparison with a buffer. It does not identify individual eigenvectors, or justify an unbuffered comparison at an eigenvalue.

### A finite comparison for both spectral prices

Choose $s,\kappa,\xi$ as in either §6 or §7. Fix an integer $m\ge1$ local to this calculation (independent of the schedule level). Put $a=m/s$, $b=m^2(a+c)$. For $V=S_{B_b}(a)^m$, (76) and telescoping contractions give
$$
                \|V-e^{-sK}\|\le3/m .                                  \tag{78}
$$
Indeed the comparison of the two powers costs at most $1/m$. For $0\le x\le m$ the error $(1+x/m)^{-m}-e^{-x}$ is at most $e^{-x/2}x^2/(2m)\le2/m$, by $x-m\log(1+x/m)\le x^2/(2m)$. For $x\ge m$ use $2^{-m}$. Apply this at $x=sK$. Uniformity in (74)–(78) uses only the original face Hessian constant. For a fixed cutoff, measurability in $u$ follows also by conjugating with $\sqrt p$ on product Haar: each partial operator becomes the corresponding partial round Laplacian plus a bounded smooth potential continuous in $u$, so its resolvent is norm continuous.

There is an exact Markov interpretation. $S_{B_b}(a)$ is the average of $R_p^j$ with probabilities
$\frac{a}{a+2b}(\frac{2b}{a+2b})^j$, $j\ge0$. In $V$ take the sum of $m$ such independent counts with mean sum $2bs$. Replace the whole transition on total counts exceeding $\lceil 2bs m\rceil$ by identity. The resulting convex polynomial $V_f$ in $R_p$ differs by at most $1/m$ in operator norm by Markov's inequality and $0\le R_p\le I$. This operation discards no field configurations. It changes only the auxiliary transition count. These are finitely many applications of conditional resolvents, each still a continuous-state integral.

Let $h$ be any of $h_1,h_2,h_O=E_{\mathsf W}[O_\epsilon\mid Y_w]$ at its own original law, and set $U=H,H^2,H$ respectively. With $F_b=\Pi_{B_b}(2\kappa)V_f$,
$$
 \|P h-P F_b h\|\le U\epsilon_f,\qquad
 \epsilon_f=2D\sqrt s\,e^{-\xi w/4}+e^{-2s\kappa}+7/m .                    \tag{79}
$$
Use (12), then (78) and truncation. On the $B_b$ spectrum above $2\kappa$, $V$ costs at most $e^{-2s\kappa}+2/m$ by the same scalar inequality. Truncation adds $1/m$ there. The zero mode is zero for all three centered inputs and is preserved as zero by $V_f$. Thus dropping $\Pi_{B_b}(2\kappa)$ altogether also works, with the last two terms in $\epsilon_f$ replaced by $4/m$. This alternate estimate bounds a near prediction error, not the norm of the full dropped spectrum of $h$.

In particular, with $m=\lceil R^{20}\rceil$ and the polynomial parameters of (16), put
$$
             Q_b(u)=\|P F_b h_1\|^2=\langle h_1,F_b P F_b h_1\rangle .
$$
Then
$$
  \Big|\|P h_1\|-\sqrt{Q_b(u)}\Big|\le H\epsilon_f,\qquad
  \left(\int_0^1D_j^2\,du\right)^{1/2}
     \le 2\left(\int_0^1 Q_b(u)\,du\right)^{1/2}+2H\epsilon_f .           \tag{80}
$$
Here $H\epsilon_f=o(1)$ at fixed-tuple onset. Both operators $F_b$ act on the full sum in (61). In (80) the two sides of the projection retain the full double sum over origins and, in the mixed path, over both ends with the original minus sign. Neither parity nor conditioning on the wall asserts that supports are disjoint in this quadratic form. With $V_f$ alone its quadratic form is the signed product of two endpoint forces: draw $Y_0$ at the actual marginal, then conditionally independently draw two strips given it, run the transitions, and extend each terminal strip independently with the normalized posterior of omitted links. Use $X_u$ on each extension. This follows by conditioning twice and retains the global center. The cutoff projector itself is not used as a Markov kernel.

For exponential accuracy take $m=\lceil e^{w/4}\rceil$ and the §7 parameters. Equation (79) gives $\epsilon_f\le(8+2D\sqrt s)e^{-w/4}$. The replacements of $d_0$ and the ordinary near oscillation by
$$
               (P F_b h_1)^2-P F_b h_2,\qquad P F_b h_O
$$
at their respective laws cost at most $3H^2\epsilon_f$ and $H\epsilon_f$ in $L^1$. These are the errors in (18) and (22) by contractivity and (79). They allow precisely the same transfer (19)–(20). In the finite moment version (44), use $P F_b h_O$ and replace $4H e^{-w/2}$ in (45) by $H\epsilon_f$. This preserves exponential accuracy at every smaller rate as in §7. Neither large choice of $m$ estimates the surviving expectations. The count cost grows with $b,s,m$, and the interval $B_b\le2\kappa$ corresponds to $R_p\ge1-\kappa/b$. Thus (77) and (79) do not prove that the physical score has a small projection there. A bound on the actual normalized endpoint correlation in (80) or on the conditional response in (57), and both tail tests, are still required.

## 20. The tested comparison needs only rate $36\beta$

The fine discretization in §19 can be avoided for the physical wall pairing, even though it was useful for comparing arbitrary vectors. Take $b=36\beta$, $J=R_p$ from §19 and $B_b=72\beta(I-J)$. For any of the original far-measurable centered inputs $h$ used in (79),
$$
     P J^r h=P h \quad (0\le r\le w),\qquad
     \|P(h-J^k h)\|\le \delta_k\|h\|                                     \tag{81}
$$
with exactly (40)'s $\delta_k$. Indeed a parity resolvent acting on indices at least $l>0$ can read indices down to $l-1$, because conditional on the other parity and the common heat time it acts separately in each depth. For a bounded near test $v$, if depth zero is frozen, $\langle v,R_i h'\rangle=\langle v,h'\rangle$ by invariance for any $h'$. If zero is active and $h'$ omits it, integrate the unused zero component by stationarity at that fixed heat time. Given the other parity its starting configuration and all the other active components have a product law. This again gives $\langle v,R_i h'\rangle=\langle v,h'\rangle$. This proof includes both end factors even when one end contains several origins. It proves the polynomial identity (39) with $J$ by iteration. Apply the same scalar Chebyshev expansion as in (40) to this positive self-adjoint contraction. It is important here that $P$ reads only the near tangents, and that the input is the **original** far conditional expectation, not a globally supported spectral cut.

Use the same $s,\xi,\kappa$ as the chosen continuous filter, and put
$$
 k=\lfloor72\beta s\rfloor,\qquad
 U_B=\Pi_{B_b}(\kappa) J^k,\qquad U_K=\Pi_K(\kappa)e^{-sK}.
$$
The gap between the *tested outputs at the same numerical cutoff* satisfies
$$
 \begin{split}
 \|P h-P U_B h\|&\le \|h\|\,\epsilon_B,\qquad
       \epsilon_B=\delta_k+(1-\kappa/(72\beta))^k,\\
 \|P(U_B-U_K)h\|&\le U(\epsilon_B+e_*).                                 \tag{82}
 \end{split}
$$
Here $U$ is the corresponding uniform input bound. The proof uses (81) and the spectral theorem for $J$, then (14) for the same physical $P h$. Both operators annihilate the constant subspace, which has zero coefficient already. In contrast to (77), the second line is restricted to these tested inputs. It makes no comparison of the discontinuous projectors on arbitrary functions.

* For (16), $k=\lfloor w^2/(96\log R)\rfloor$ and $\kappa/(72\beta)=1536\log^2 R/w^2<1$ eventually. Thus $\epsilon_B\le4 R^{-96}+e\,R^{-16}$. Here the base $e$ in the bound is Euler's number. The floor loses at most one in the exponent.
* For (17)–(18) and (22), $k=w$, so $\delta_k=0$ and $\epsilon_B=(3/4)^w<e^{-w/4}$. These steps give the entire unsmoothed near prediction **exactly** if the projection $\Pi_{B_b}(\kappa)$ is omitted.

In (80) one can therefore use $U_B$ with $\epsilon_B$ and the unchanged parameter integral and denominator. More explicitly the squared tested prices for $U_B$ and $U_K$ differ by at most $2 U^2(\epsilon_B+e_*)$ by factoring the difference of norms. This bound already pays their cross term. On a mixed path write $h_1=h_I-h_O$ as in §6. The $U_B$ price is the two individual squared norms minus $2\langle P U_B h_I,P U_B h_O\rangle$. Each term uses the **same** joint transition and density. The first estimate in (82) applies to the sum before expanding and requires no support bound. For the two torus tail prices the $L^1$ replacement errors are at most $3H^2(3/4)^w$ and $H(3/4)^w$, using the signed second score and the ordinary oscillation under their respective laws.

In particular there is a direct endpoint product left at the polynomial time with no extrapolation in heat time. Two stationary branches sharing the near wall as in §19, with exactly $k$ parity steps on each, give
$$
   \mathcal C(u)=\|P J^k h_1\|^2,\qquad
   |\mathcal C(u)-I_0(u)|\le 2\delta_k\,P_u X_u^2 .                       \tag{83}
$$
The latter follows from (81), contractivity and $\|h_1\|^2\le P_u X_u^2$. Its integrated error is at most $8H R^{-96}$. This quantifies why a bound on that product cannot be assumed from stationarity or the high-mode estimates. Even at $b=36\beta$ it retains essentially the entire first-score price. Neither (82) nor (83) alone establishes $O(n)$.

## 21. Status

The electric-face obstruction rules out controlling (16) by the norm on the displayed extra core data. The heat estimate pays the high spectrum and both spatial ends jointly. It gives no absolute bound on the low positive coefficients of the true wall prediction. The signed positive parts in (18) and (22) are also unpaid. Neither the core test nor an integrated Fisher bound alone establishes either of them. No mass gap or joint moment result follows from these estimates alone.
