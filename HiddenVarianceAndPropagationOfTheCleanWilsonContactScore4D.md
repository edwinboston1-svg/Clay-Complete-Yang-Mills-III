# Hidden variance and propagation of the clean Wilson contact score

27 December 2026. Integrated Ring, III/master. Paper results. Source cut `1e861757687e7ca3d2034fe5bda503dce806cf81`. The estimates below are for the actual interacting Wilson field. In particular the leading $3d$ in the *second* derivative calculation is recovered on the hidden side. The remaining term has no established constant bound.

## 1. Which score and which price

Use [Six-staple rows, (1)–(7)](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L7) at `dddda8d65a`, denoted by J, and [Saturation, (1)–(8)](SaturationAndTheNormalizedPressureOfTheWilsonElectricMagneticSources4D.md#L19) at `519f92f6c3`, denoted by P. Use unit quaternions and probability Haar on the positive links of the periodic $N^4$ lattice. The plaquette exponent is $2\beta\operatorname{Re}U_p$. Radii use the periodic sup distance of the positive base to $z$. Assume $4\mid N$, $N>8R+8$, $M=\lfloor R/2\rfloor+1$, $d=M^4$, $a=\lfloor3R/5\rfloor$, $b=\lfloor4R/5\rfloor$. The two pairs $(k,l)=(1,2),(2,3)$ give F112 and F123. Write $h=(1,k,l)$, $\epsilon\in\{-1,1\}$ and
$$
 E_h(v)=8\operatorname{Im}U_{01}(v)\cdot\operatorname{Im}
 [U_0(v)U_{kl}(v+\hat0)U_0(v)^{-1}-U_{kl}(v)],\qquad
 F=\sum_{v\in z+[0,M-1]^4}(16-\epsilon E_h(v)).
$$
For $c_h>0$ fixed put $\lambda=32R/c_h$. With $\mathsf W$ ordinary periodic Wilson probability the original source is $S=\lambda(16d-\epsilon d\,\mathsf W E_h(0)-F)$. The order of the two magnetic terms is essential. See [root 2930, raw_eq](Aperanton/ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D.lean#L59) at `bccf498587` and [the transport definition](Aperanton/IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean#L162). The factor $R$ here is $R^5/R^4$ in [the box tilt](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L704).

Let $\nu_y$ be the ordinary filling through radius $b$ at fixed exterior $y$. Take $y_*$ maximizing $\nu_y e^S$ separately for each sign and head. Put $\nu_*=\nu_{y_*}$ and let $D_y=B_y-B_{y_*}$ be the difference of the boundary exponents. Reparametrize J (1) backwards, with $w=\lambda(1-t)$, by
$$
 Y=F+D_y/\lambda,\quad
 dP_w=e^{-wY+p(w)}d\nu_y,\qquad
 p(w)=-\log\nu_y(e^{-wY}),\quad X_t=\lambda(Y-E_wY).                    \tag{1}
$$
Here $E_w$ uses this whole normalized law. Indeed $d\nu_y/d\nu_*=e^{D_y}/\nu_*e^{D_y}$, so the exponent over $\nu_*$ is $-wF+(1-w/\lambda)D_y$ up to constants. This gives ordinary $y$ at $w=0$ and tilted $y_*$ at $\lambda$. The deterministic terms of $S$ cancel in the derivative. No boundary term has been dropped from $Y$.

All estimates below are uniform for the two signs and heads, **every** $y,y_*$, and all sufficiently late placements on
$$
 R=\lfloor\delta/(16a_m)\rfloor,\qquad
 \beta=\frac{11}{6\pi^2}(\log R+\tfrac{51}{121}\log\log R)+O_\delta(1).
$$
See [twoLoopBetaSchedule](Aperanton/TwoLoopRescaledSchedule4D.lean#L249) with the SU(2) slope and bounded higher-loop remainder. Fix the finite tuple, labels and physical separation before the common onset. The condition $a_m d_\infty\ge\delta/3$ separates the balls of radius $2R+1$ with no common face for late $m$. At fixed exterior the other sources are then outside this ball. The estimates use no evidence inside the source cube, no internal charge restriction and no altered kernel at a contact link. The asymptotic constants in the local Hessian estimates are absolute. The length bounds are eventual with $c_h,\delta$ fixed.

In J write $C_0$ for the full layer at $a$, and $C_j$ for both layers at $a\pm jD$ with the fixed buffer $D$ of J §2. $C_{j+1}$ screens the open strip containing $C_j$ from both terms of $Y$. Order the links in $C_j$ deterministically. Write $E_-$ for expectation at the preceding prefix under (1), $v_i$ for the sum of the six unit staples in one frame, $G_i=\{|v_i|>s\}$, $s=1/10$ or $1/4$. The precise clean prediction of J (5) is
$$
 k_i(q)=\frac{\exp(2\beta v_i\cdot q)}{\int\exp(2\beta v_i\cdot u)\,du},
 \quad p_i(q)=E_-k_i(q),\quad
 L_i(q)=\frac{E_-[X_t1_{G_i}k_i(q)]}{p_i(q)}-E_-[X_t1_{G_i}].            \tag{2}
$$
Neither the score nor the denominator in the first term is recentered on the flag. In particular $L_i(U_i)=\Delta_i(X_t1_{G_i})$ for the difference of the two prefix expectations. This uses row independence of the *formulas* for $X_t$ and $G_i$ at fixed other links, with the full six-face heat bath for the row. Define
$$
 D_j(t)^2=\sum_i E_w\!\int p_i L_i^2,\qquad
 \mathcal D_j=\int_0^1 D_j(t)\,dt .
$$

I obtain
$$
 \mathcal D_j\le C R^2\sqrt{\beta},\qquad
 \int_{w\ge\beta^4}D_j(t)\,dt\le C R^2\sqrt{\log(\lambda/\beta^4)} .       \tag{3}
$$
Here and below the notation on a $dt$ integral restricts $t$ by $w=\lambda(1-t)$. These improve the $C R^2\log R$ comparison in J. In §5 the entire part of the score outside an explicit slow spectral interval can be discarded at cost $o(1)$ in this prediction, with the same normalization. Section 6 gives a version without a logarithmic widening of the frequency scale. Neither result pays for the slow component.

## 2. A uniform count of transverse directions

Let $\Lambda=z+[0,M]^4$. Hold all time links and all other links except the positive internal spatial links of directions $1,l$ in $\Lambda$. On the free variables the density of (1) is proportional to $\exp(-V)$, $V=wF+\beta Q$, where $Q$ sums $2-2\operatorname{Re} U_p$ including every incident crossing plaquette. No derivative hits the exterior tilt. Use product round metrics of radius one. Write $H=\nabla^2 F$ for the Hessian endomorphism on these variables, and $m$ for the real dimension, $m=6M(M+1)^3=6d+O(M^3)$.

We prove for $0<\theta\le1$ and integers $1\le n\le M$ that at **each** configuration
$$
 \operatorname{tr} W\ \ge\ 6d-Cd/n-C n^{12}(F+d\theta^2),
 \qquad W=H^2(H^2+\theta^2 I)^{-1}.                                      \tag{4}
$$
All derivatives are in the original link metric. For computing $F$ only, transport the spatial links into time gauge at the fixed time links. This is a separate isometry on each variable. It makes no change of the held law. In that frame set $A_j=U_1^{j+1}(U_1^j)^{-1}$, $B_j=U_{kl}^j$ at each spatial base in $[0,M-1]^3$. Each site has two losses, for $(\sigma,B)=(-\epsilon,B_j),(\epsilon,B_{j+1})$. They have the form
$$
 8(1-\sigma\operatorname{Im}A_j\cdot\operatorname{Im}B)
 =4\big(|\operatorname{Im}A_j-\sigma\operatorname{Im}B|^2+
           (\operatorname{Re}A_j)^2+(\operatorname{Re}B)^2\big).
$$
Stack the real and vector residuals on the right into $J_0$. Thus $F=4|J_0|^2$, $H=8(dJ_0)^*dJ_0+E$, and $\|E\|_{\rm HS}^2\le C F$. For the last bound each residual has a uniformly bounded Hessian on a fixed number of factors. Each entry of the sum sees a bounded number of residuals by incidence. The same locality gives
$$
 |\nabla F|^2\le C F,\quad
 \|\nabla^2 Q\|_{\rm op}\le C,\quad |\nabla Q|^2\le C d.
$$

For a tangent variation use dots. Impose zero tangent values in the following linear constraints.

* On each direction-1 time column used by $A$, set $\dot U_1$ to zero at the initial point and every $n$ steps. Set unused direction-1 variations to zero.
* On the direction-$l$ lines along $k$ used by $B$, set $\dot U_l$ to zero at their initial points and every $n$ steps. Set unused direction-$l$ variations to zero.
* On each chain $B_0,A_0,B_1,\ldots,A_{M-1},B_M$ impose zero variation at the initial node and every $n$ nodes.

These are at most $C(d/n+M^3)$ scalar conditions and require no independence. With signs adjusted successively on the chain, the squared differences of adjacent variations sum to at most $2|dJ_0|^2$, since the two real parts are both measured. Telescoping from each pin and summing squares gives $\|(\dot A,\dot B)\|_2\le C n |dJ_0|$. The identities
$$
 U_1^{j+1}=A_j U_1^j,\qquad
 U_l(x+\hat k)=U_k(x)^{-1} B(x) U_l(x) U_k(x+\hat l)
$$
propagate one tangent with coefficient an isometry. Thus $\|\dot U_1\|_2\le C n\|\dot A\|_2$ and $\|\dot U_l\|_2\le C n(\|\dot B\|_2+\|\dot U_1\|_2)$. In the last inequality direction $k=2$ is fixed for F123, whereas $k=1$ for F112 requires the displayed extra term. Each sequence estimate uses $(\sum_{i=1}^r b_i)^2\le n\sum_{i=1}^r b_i^2$ for $r\le n$ with bounded incidence. Hence on the constrained tangent space $8(dJ_0)^*dJ_0\ge c n^{-6} I$. Exclude also the eigenspaces of $|E|$ above $c n^{-6}/2$, losing at most $C n^{12} F$ dimensions. Min-max gives the corresponding count of eigenvalues of $H$ at least $c n^{-6}/2$. Each contributes at least $1-C n^{12}\theta^2$ to the trace, proving (4).

## 3. A second integration by parts at the growing tilt

For $\beta^4\le w\le\lambda$ and any contact sigma field $\mathcal C$ determined by links outside the cube I obtain
$$
 w^2 E_w\operatorname{Var}_w(Y\mid\mathcal C)
       \ \ge\ 3d-Cd w^{-1/64}.                                               \tag{5}
$$
The estimate also holds inside the filling at each fixed complete exterior of the internal edges, with variance over the internal edges. In this statement one does **not** fix arbitrary other directions inside the cube when applying the pressure estimate.

Put $\theta=w^{-1/8}$, $n=\lfloor w^{1/64}\rfloor$ and
$$
 T=H(H^2+\theta^2 I)^{-1},\quad W=TH,\quad
 V_1=T\nabla F,\qquad V_2=THT\nabla F.
$$
All fields are smooth including at a singular Hessian. In the following estimates $E$ means expectation under (1), or in the filling at a fixed exterior of the internal edges. By P (8), $E F\le C d/w$ after integrating the internal edges. In particular (4) gives
$$
 A_1:=E\operatorname{tr}W\ge6d-Cd w^{-1/64},
 \qquad 0\le A_2:=E\operatorname{tr} W^2\le A_1 .
$$

Here are details of the cost of differentiating the regularizer. For $T_1=T$, $T_2=THT$ the norm is at most $\theta^{-1}$ and, in an orthonormal product frame,
$$
 \sum_i|(\nabla_i T_r)u|^2\le C\theta^{-4}|u|^2,\qquad r=1,2.             \tag{6}
$$
Indeed $\sum_i|(\nabla_i H)u|^2\le C|u|^2$ by the fixed supports and bounded third derivatives of each site term. For each $i$ only a bounded neighborhood of $u$ enters, and each coordinate of $u$ is charged a bounded number of times. Write $T$ as the average of the two resolvents $(H\pm i\theta I)^{-1}$. Differentiating a resolvent inserts $-\nabla_i H$ between two copies with norm at most $\theta^{-1}$. For $T_2=TW$ use $W$ as the average of $I\mp i\theta(H\pm i\theta I)^{-1}$ with the corresponding signs. This proves (6) with no extra volume factor. Consequently
$$
 E|V_r|^2\le C d/(\theta^2 w),\qquad
 E\|\nabla V_r-W^r\|_{\rm HS}^2\le C d/(\theta^4 w).
$$
Here the derivative acts on the input vector of the endomorphism. The divergence errors are at most $C d/(\theta^2\sqrt w)$ in mean absolute value by the dimension bound.

Use the adjoint $\partial^*Z=-\operatorname{div}Z+\nabla V\cdot Z$ on the two varying directions. All integrations by parts first hold at fixed remaining variables, including crossing links. In particular $E\partial^*Z=0$ and
$$
 w E[\nabla F\cdot V_r]
 =E\operatorname{div}V_r-\beta E[\nabla Q\cdot V_r]
 =A_r+O\left(d(\theta^{-2}+\beta\theta^{-1})/\sqrt w\right).               \tag{7}
$$
The last estimates average the remaining variables. The crossing energy is included in $\nabla Q$. For the second moment the exact identity is
$$
 E(\partial^*V_1)^2=
 E\left[\operatorname{tr}((\nabla V_1)^2)
       +2|V_1|^2+\nabla^2 V(V_1,V_1)\right].
$$
For verification integrate $V_1\cdot\nabla(\partial^*V_1)$, commute derivatives of the divergence (the Ricci term), and integrate once more in the contracted derivative. The derivative of the weight cancels the term containing $\nabla V$ and $\nabla V_1$. Each unit three-sphere has Ricci tensor twice the metric. The first term differs from $A_2$ by at most $C d(\theta^{-2}/\sqrt w+\theta^{-4}/w)$, by expanding the trace and Cauchy. In the last term $w E[H(V_1,V_1)]=w E[\nabla F\cdot V_2]$ **exactly**. The other parts including the Ricci term cost at most $C d(1+\beta)/(\theta^2 w)$. Using $\beta\le w^{1/4}$ we have
$$
 E(\partial^*V_1)^2\le 2A_2+C d w^{-1/8}.
$$
The contact mean has zero pairing with $\partial^*V_1$ by conditional integration. The free derivative of $Y$ is $\nabla F$. Expand the nonnegative square of $w(Y-E[Y\mid\mathcal C])-\tfrac12\partial^*V_1$ and use (7). This gives
$$
 w^2 E\operatorname{Var}(Y\mid\mathcal C)
 \ge A_1-A_2/2-Cd w^{-1/8}
 \ge 3d-Cd w^{-1/64}.
$$
This proof requires no choice of a minimizing field, no assumption of independence under the tilted law and no derivative of a hard flag.

## 4. What cancels along the entire path

Put $I_{\mathcal C}(w)=\operatorname{Var}_w(E_w[Y\mid\mathcal C])$. We have $p'(w)=E_wY$, $-p''(w)=\operatorname{Var}_wY$. A constant can be removed from $D_y$ throughout as long as it is removed consistently in $p$. In the crossing convention $\|D_y\|_\infty\le C\beta R^3$. Thus for $0\le w\le\lambda$ its contribution to $p$ is bounded by $C\beta R^3=O(d)$, and $|w E_w(D_y/\lambda)|$ has the same bound. P (1) and (8) give, for $u=\beta^4$,
$$
 \int_u^\lambda w\operatorname{Var}_wY\,dw
 =p(\lambda)-p(u)-\lambda p'(\lambda)+u p'(u)
 =3d\log(\lambda/u)+O(d).
$$
Indeed both pressures include the identical $e_h\beta d-3d\log\beta$, where $e_{112}=4,\ e_{123}=8-2\sqrt2$. Conditional variance subtraction using (5) at the **current** law gives the unconditional estimate
$$
 0\le\int_u^\lambda w I_{\mathcal C}(w)\,dw
 \le C d + C d\int_u^\lambda w^{-1-1/64}\,dw\le C'd.                      \tag{8}
$$
This is the cancellation of the whole logarithmic term. The $O(d)$ remainder is much too large to infer a physical bound from that cancellation alone.

For completeness the shorter source interval has a better estimate than applying Cauchy with weight $w$ once. From P (2), completing a square in $\sqrt F$ and allowing $O(\beta M^3)$ at the boundary,
$$
 \beta e_h d-C d(\beta^2/w+\log(2\beta))\le p(w)
       \le\beta e_h d+C d\log(2\beta),\qquad \beta/2\le w\le\beta^4.      \tag{9}
$$
The lower bound uses the ordinary denominator estimate P (4). The upper bound uses positivity of $F$ to compare the pressure without $D_y$ to its value at $\beta^4$, and then the uniform crossing allowance above. These comparisons hold at a fixed complete exterior and pass to mixtures by bounds on the positive integrals. By concavity, for $\beta\le v\le b'\le\min(2v,\beta^4)$,
$$
 v\int_v^{b'}\operatorname{Var}_wY\,dw
 =v(p'(v)-p'(b'))\le 2(p(v)-p(v/2))+C\beta R^3
 \le C d(\beta^2/v+\log(2\beta)).
$$
Here $p'(b')\ge-\|D_y\|_\infty/\lambda$. Integrating $\sqrt{I_{\mathcal C}}$ on these dyadic intervals and summing costs at most $C\sqrt d(\sqrt\beta+\log^{3/2}(2\beta))$. On $[0,\beta]$ use $\int\operatorname{Var}_wY\,dw\le\operatorname{osc}Y\le C d$ and Cauchy. On $[\beta^4,\lambda]$ use (8) and Cauchy with weights $w,1/w$. In all,
$$
 \int_0^\lambda\sqrt{I_{\mathcal C}(w)}\,dw
 \le C\sqrt d\left(\sqrt\beta+\log^{3/2}(2\beta)
                          +\sqrt{\log(\lambda/\beta^4)}\right)
 \le C'\sqrt{d\beta}.                                                     \tag{10}
$$
Use J (6) at $C_j,C_{j+1}$ and $dt=-dw/\lambda$ to obtain (3). Specifically the rough probability sum given the buffering pair is at most
$\eta=640 R^3 C_{.01}\exp[-(1089/50-2s-26s^2/25-.01)\beta]$.
This is a free-patch estimate from J, not a bound at arbitrary frozen prefixes. The length comparison costs $1+\sqrt\eta$ when both projected lengths have the same upper bound. In J (7) one may therefore replace the terminal error by $C\eta^{k/2}\sqrt{d\beta}$. Four steps for $s=.1$ and five for $s=.25$ still suffice by J (4). Their clean terms remain to be estimated.

## 5. Exact propagation with the original predictive density

There is a way to discard most of the relaxation spectrum in the clean prediction itself. It uses the nearest-layer Markov property of the *radial* process. This works with both signs even though there is no translation or reflection symmetry of the mixed filling.

Take $0\le j\le4$ fixed, $h_0=(j+1)D$ and $m=\lfloor(a-M-h_0-4)/2\rfloor$ for this section. Thus $m/R\to1/20$. Use the pairs $H_i$ of **all** links with base radii $a\pm(h_0+i)$, $0\le i\le2m$. Here $H_0=C_{j+1}$. The last pair leaves the source inside its inner wall and $D_y$ outside its outer wall. In particular the largest radius is at most $2a-M-4<b-1$ eventually. Write $\Pi_i$ for conditional expectation given $H_i$.

At each $w$, under (1), the vector of pairs is a Markov chain in its index. In fact the two walls of every pair screen all smaller indices from all larger indices. Products of face weights touching a free part on one side cannot touch free links on the other, since the bases in a face differ by at most one. Conditioning gives separate normalized integrals. This also screens the open contact strip containing (2) from the other pairs. The source and boundary are outside the strip and separated from it together. Thus for $Z=\Pi_{2m}X_t$ we have $\Pi_0X_t=\Pi_0 Z$ and $EZ=0$. All conditional expectations here are on the same probability space.

Let $P,Q'$ retain all even, respectively odd, pairs by conditional expectation, and use $K=P Q' P$ on the even space. It is a positive self-adjoint contraction. These operators **integrate** the regions left out, including their actual normalizers. The endpoint components bordering the source and $y$ use (1). If $Z'$ uses only the even pair indices at least $2r$, $Q'Z'$ uses only indices at least $2r-1$ for $r\ge1$. Indeed the retained pair $2r-1$ screens the earlier readings. Conditioning back by $P$ decreases the minimum index by at most one more. Also
$$
 \Pi_0 K Z'=\Pi_0 Q' Z'=\Pi_0\Pi_1 Q' Z'=\Pi_0\Pi_1 Z'=\Pi_0 Z'
$$
by screening and the tower property. Consequently
$$
 \Pi_0 X_t=\Pi_0 f(K)Z
 \quad\text{for every polynomial of degree at most $m$ with $f(1)=1$}.   \tag{11}
$$
This argument has a finite range. It says nothing about the next power after $m$.

To see why this applies with the flags, let $\mathcal B g=(\Delta_i(1_{G_i}g))_i$ on $H_0$-measurable functions, with the direct sum of the true $L^2$ spaces. By J (2) the **vector** in (2) is $\mathcal B\Pi_0X_t$. Subtract the unflagged vector. The latter has norm at most $\|g\|_2$ by martingale orthogonality. Each removed component has squared norm at most $E[g^2 1_{G_i^c}]$. J (4) conditional on $H_0$ proves
$$
 \|\mathcal B\|\le 1+\sqrt\eta,\qquad
 (L_i(U_i))_i=\mathcal B\Pi_0 f(K) Z.                                     \tag{12}
$$
For a filtered input the row insertion is **first** projected to $H_0$. In particular one cannot declare a general spectral projection of $Z$ to be independent of the current link given its neighbors. The fixed map on the left of the filter avoids that substitution. Both $p_i$ and $G_i$ are unchanged.

Let $u=(2\log R/m)^2<1$ eventually, $E_u=\mathbf1_{[1-u,1]}(K)$, and choose
$$
 f(x)=\frac{T_m(2x/(1-u)-1)}{T_m((1+u)/(1-u))}
$$
with $T_m$ the first-kind Chebyshev polynomial. This has norm at most one on $[0,1]$. On $[0,1-u]$ the norm is at most $2\exp(-2m\sqrt u)=2R^{-4}$, by $\operatorname{arcosh}((1+u)/(1-u))=2\operatorname{artanh}\sqrt u$. Hence, using (10) at the last pair,
$$
 \int_0^1 \big\|(L_i(U_i))_i-\mathcal B\Pi_0 f(K)E_u Z\big\|\,dt
 \le 2(1+\sqrt\eta) R^{-4}\int_0^1\|Z\|_2\,dt
 \le C R^{-2}\sqrt\beta .                                                 \tag{13}
$$
All norms and operators inside are at $t$. The finite-density kernels can equally be conjugated to fixed product Haar $L^2$ using square roots of the marginal densities. Their projections depend continuously in operator norm on the finite parameters by compactness and strict positivity. Spectral interval projections in these expressions are strongly measurable by bounded pointwise approximation. No derivative of a spectral cut is used.

The averaging in (13) has no exceptional price in $y$. The small remainder applies to the *filtered representation* (12). It is not an estimate for $\mathcal B\Pi_0(I-E_u)Z$ in isolation. The same computation at fixed $0<u<1$ makes the remainder exponentially small in $R$, at the expense of retaining a much wider interval.

## 6. Testing the remaining interval at scale $R^{-2}$

Here are two attempts to control the part left in (13). Neither requires a gap for arbitrary observables. For $n=m+1$, the polynomial
$$
 F_n(x)=\frac{1-T_n(2x-1)}{2n^2(1-x)},\qquad F_n(1)=1
$$
is admissible in (11) and $0\le F_n(x)\le\min(1,1/(n^2(1-x)))$. This follows by the finite geometric sum on the unit circle. Thus, writing $b=1-x$ only in the following spectral integrals, for $d\mu_t(b)=d\langle Z,\mathbf 1_{db}(I-K)Z\rangle$ the exact price is bounded by
$$
 \mathcal D_j\le \frac{1+\sqrt\eta}{n^2}
  \int_0^1\left(\int\min(n^4,b^{-2})\,d\mu_t(b)\right)^{1/2}dt .            \tag{14}
$$
At zero use $n^4$. For instance a uniform bound by $c R^2$ on the time integral alone, with $c<\pi/400$, at the required exteriors and signs would pay J (7), since $n/R\to1/20$ and $\eta\to0$. One can afford larger bounds for the terms $j\ge1$ with vanishing weights. The unconditional estimate (10) alone gives $C n^2 R^2\sqrt\beta$ on that integral.

A second route avoids summing a logarithm at a critical power. Let $n'=\lfloor m/2\rfloor+1$, $v=1/(n')^2$. Take $F_{n'}^2$ in (11). If the integrated low spectral mass obeyed
$$
 \int_0^1\mu_t([0,x])^{1/2}\,dt\le c R^2 x
 \quad\text{at }x=\min(1,2^i v),\quad i=0,1,\ldots,                       \tag{15}
$$
then the price would be at most $5(1+\sqrt\eta)c R^2v$. Indeed split at $v$ and on $(2^i v,2^{i+1}v]$ use $2^{-2i}$ for the multiplier and $cR^2 2^{i+1}v$ for the integrated norm. Thus $c<\pi/8000$ would suffice in this stronger test. At the smallest $x$, (15) asks for an order-one norm. A sufficient margin is not a necessary condition.

The natural global mixing estimate fails to verify these tests. Conditional on the odd pairs, the density of all even pairs against product Haar is bounded below by $\exp(-24\beta L)$ with $L$ the total number of retained even links. To check this, condition first on all other links. Each of at most $6L$ faces changes by at most $4\beta$ and neither source nor exterior term reads the retained links. Average the conditional density at fixed odd pairs. The same argument bounds the even marginal above by $\exp(24\beta L)$. Thus the $P Q' P$ row on the even variables minorizes their stationary marginal with coefficient $\exp(-48\beta L)$. Subtracting the stationary part and applying conditional Jensen bounds the centered norm by $1-\exp(-48\beta L)$. Here $L$ has order $R^4$. This proves strict contraction at each finite cutoff, but it gives no gain at the first point $x=v$ of (15). In particular the true finite-volume positivity theorem cannot be read as the needed uniform spectral estimate.

## 7. Varying all six couplings under a fixed prefix

There is another direct calculation of (2). It works for the true law at **every** prefix, regardless of its length. It gives an order-$\beta$ positive integration price with the sign still inside. It does not require an improvement of the worst-history estimate in the separate two-box problem.

Fix $i,t$ and the true earlier readings. Let $\pi$ be the resulting posterior of all other links with link $i$ integrated out. Write $v=v_i$, $\rho=|v|$, $d_e=36-\rho^2$, $U=X_t1_{G_i}$, and $b_0(x)=\int_{S^3}e^{xq_0}dq$. First delete the row by setting
$$
 d\sigma=\frac{b_0(2\beta\rho)^{-1}d\pi}{\pi(b_0(2\beta\rho)^{-1})}.
$$
This removes its six faces exactly once. It is permitted here because the source, exterior terms and earlier readings miss the link. It does not remove the dependence of the remaining staples on one another. For $x=rq$ in the closed unit ball of $\mathbb R^4$ set
$$
 z(x)=\int e^{2\beta x\cdot v}d\sigma,\quad
 E_x f=\frac{\int f e^{2\beta x\cdot v}d\sigma}{z(x)},\quad u(x)=E_x U,\quad
 Z(r)=\int z(rq)dq .
$$
For functions of $x$ denote by brackets the average with density $z(rq)/Z(r)$ against probability Haar on $q$. Write
$$
 \bar u=[u],\qquad m(x)=u(x)-\bar u(r),\qquad
 \chi(r)=[E_x 1_{G_i}],\quad D(x)=E_x d_e,\quad
 C(x)=\operatorname{Cov}_x(U,v),\quad B(x)=\operatorname{Cov}_x(U,d_e).
$$
At $r=1$, $z(q)/Z(1)=p_i(q)$, $\bar u(1)=E_-U$ and $m(q)=L_i(q)$. In particular $U$ uses the same global center even at $r<1$. In this section $r$ varies only the six incident couplings, leaving the mixed path parameter $t$ fixed.

Define
$$
 \begin{aligned}
 \mathcal J(r)
 &=2[|C|^2]-2(\bar u'(r)/(2\beta))^2
     -2[m B]-[m^2(D-[D])],\\
 W_0(r)&=r^3 Z(r)^2\int_r^1 \frac{da'}{(a')^3 Z(a')^2}.
 \end{aligned}
$$
The following identity includes the angular part and all radial normalizations,
$$
 \boxed{\displaystyle
 \int p_i(q)L_i(q)^2dq
   =4\beta^2\int_0^1 W_0(r)\mathcal J(r)\,dr,\qquad
 0\le 4\beta^2 W_0(r)\chi(r)\le \frac{3\beta}{s}.}                         \tag{16}
$$
One may set $\mathcal J/\chi=0$ if the clean flag has zero probability. In that case $U$ vanishes throughout. The bound in (16) multiplies $\mathcal J/\chi$, not $\mathcal J$ alone.

**Proof of the identity.** With $a_0$ constant, $\nabla u=2\beta C$ and the product rule give
$$
 \Delta\{z(u-a_0)^2\}
 =4\beta^2 z\{(u-a_0)^2 E_x\rho^2-2(u-a_0)B+2|C|^2\}.
$$
Indeed $\Delta z=4\beta^2 z E_x\rho^2$ and $\Delta(zu)=4\beta^2 z E_x(U\rho^2)$. Average over $q$ so the Laplacian becomes $\partial_r^2+3r^{-1}\partial_r$. Subtract the radial Laplacian of $Z(\bar u-a_0)^2$ and evaluate with $a_0=\bar u(r)$ **after** differentiation. The subtracted term is $2Z(\bar u')^2$. Writing $G(r)=[m^2]$ gives
$$
  (r^3 Z^2 G')'=4\beta^2 r^3 Z^2\mathcal J .
$$
The density $Z$ itself satisfies $Z''+3Z'/r=4\beta^2 Z(36-[D])$, causing the centered $D-[D]$ above. The integrated moments are even smooth functions of $r$, $G(0)=0$ and the initial flux vanishes. Integrate twice, using $W_0\le r/2$ as below. No radial covariance or positive angular term was dropped.

**Proof of the price.** The function $\ell=\log Z$ is convex and nondecreasing on $[0,1]$ by the symmetric moment-generating representation. Thus $W_0\le r/2$ by integration of $(r/a')^3$, and $W_0\le1/(2\ell')$ when $\ell'>0$ by using the tangent line for $\ell$. Let $\mu(x)=b_0'(x)/b_0(x)$. The radial Laplace identity gives $\mu'=1-3\mu/x-\mu^2$ for $x>0$. Then $\mu(x)\ge x/(4+x)$ since $v_0=x/(4+x)$ has $1-3v_0/x-v_0^2-v_0'=5x/(4+x)^2\ge0$. Multiply the difference equation by $x^3\exp\int_0^x(\mu+v_0)$ and use the zero initial flux. For $r\ge1/(\beta s)$,
$$
 \ell'(r)=2\beta\,[E_x(\rho\mu(2\beta r\rho))]\ge(2\beta s/3)\chi(r)
$$
by first integrating the angular link. For smaller $r$ use $W_0\le r/2$. This proves (16), even when an earlier prefix heavily favors short staples.

An additional check gives a bound **without** $\chi$, by using a free link in a detour. This uses actual link geometry and full trace. If the current link has direction $e$ and some extremal base coordinate is transverse to $e$, take the outward detour in that coordinate. Its parallel edge is based one layer farther out. If the sole extremal coordinate is $e$ at positive radius, take the positive transverse detour. Its transverse edge based at $x+\hat e$ leaves the layer. At the sole negative extremum the latter base lies one layer farther in. These links have not been revealed even if all other links in the pair were read. They miss both source and boundary. A chosen edge occurs only once among the six detours. Upon fixing the remaining environment under $\sigma$, write $v=v_*+u_0$ in its frame. Then $u_0$ has density proportional to $e^{b_*\cdot u_0}$ against probability Haar, $|b_*|\le10\beta$, because the deleted face leaves at most five faces and multiplication and inversion are orthogonal.

On $\mathbb R^4$ put $\phi(b)=\log b_0(|b|)$. Then $\Delta\phi=1-\mu^2=\mu'+3\mu/|b|\ge 1/(8\beta)$ for $|b|\le12\beta$, $\beta\ge1$. For $\mu\le1/2$ use $1-\mu^2\ge3/4$, and otherwise use $\mu'\ge0$. The spherical average of $\phi(b_*+2\beta r q)-\phi(b_*)$ is at least $\beta r^2/16$ by integrating the radial Laplacian twice in four dimensions. The angular average of the linear $v_*$ term vanishes. Jensen on $q$ and the fixed remaining environment gives $\ell(r)\ge\beta r^2/16$. Since $\ell(0)=0$, $\ell'(r)\ge\beta r/16$. Therefore
$$
 W_0(r)\le\min(r/2,8/(\beta r)),\qquad
 4\beta^2\int_0^1 W_0(r)\,dr\le16\beta(1+\log\beta)\quad(\beta\ge16).
$$
The restriction on hidden evidence matters in this argument. The auxiliary link need not have this kernel at a record of additional inner measurements.

For a test of the missing scale, (16) gives
$$
 D_j(t)^2\le (3\beta/s)\sum_i E_w\!\int_0^1
                         (\mathcal J_i(r)/\chi_i(r))_+\,dr.                \tag{17}
$$
The signed integral in (16) is the sharper test. A bound on $d_e$ alone cannot replace (16). Even the product rule contains $2[|C|^2]$ before taking any absolute value. For an unconditional check set $M_X=\|X_t\|_\infty$. Then $|C(x)|\le12M_X E_x1_G$, $|B(x)|\le36 M_X E_x1_G$, $[m^2]\le M_X^2\chi$, $|m|\le2 M_X$. Hence $\mathcal J_+\le468 M_X^2\chi$. This genuine bound in (17) gives a length of order at most $R^{13/2}\sqrt\beta$ since $M_X=O(R^5)$. It loses even to (3). A fixed clean price via (17) would require, for example, the $t$ integral of the square root of its sum without $3\beta/s$ to be at most $c\sqrt{s/(3\beta)}$ with $c<\pi$ for a common bound on the first few layers. Uniform control of the kernel is insufficient for this.

## 8. A scale check in the exact joint variance of the boxes

There is a consequence on the physical boxes that does not use a contact spectral hypothesis. This uses the two heads here only. In the notation of [jointExcessVar](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L134), take a fixed list of $n\ge1$, signed strengths $a_i=\epsilon_i\lambda_i$, $\lambda_i=32R/c_{h_i}$, and the shifted core sums of the ordinary centered fields. Write $\mathfrak E(r,j,W)$ for the specified joint excess at common interpolation $r$ and radii $R+j$, $0\le j<R$. Here $W$ is the field holding the exteriors. Put $r_0=\beta^4/\min_i\lambda_i$, eventually less than one. Uniformly over placements as in §1 and every vector of signs,
$$
 \boxed{\displaystyle
 \int_{r_0}^1 r\,\sup_{j,W}(-\mathfrak E(r,j,W))_+\,dr\le C n d .}         \tag{18}
$$
In particular the leading logarithm cancels even with the worst fixed-boundary subtraction taken **inside** this integral. This is still a volume price. The signs are fixed before integrating. A supremum over signs in the integral would require a separate argument or a finite sum.

For verification see [coreBox](Aperanton/MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean#L507), [coreBoxAt](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L477), [ballLinkPred](Aperanton/UVCompositeOperatorLocalization4D.lean#L371), [condTiltMean and condTiltVar](Aperanton/ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D.lean#L174). The box includes its last site coordinate $\lfloor R/2\rfloor$ and the ball uses the positive base including the radius. Each conditional variance is normalized by its own integral. With $w_i=r\lambda_i$ its weighted value is $\lambda_i^2\operatorname{Var}_{w_i} F_i$. By (5) with no $D_y$, at **every** held outside, it is at least
$$
 \frac d{r^2}\big(3-C(r\lambda_i)^{-1/64}\big).
$$
One can first condition down to all internal edges of the source cube, then apply total variance. For the global subtraction use one partition
$$
 p_n(r)=-\log\mathsf W\exp(-r\textstyle\sum_i\lambda_i F_i),\qquad
 V_n(r)=-p_n''(r).
$$
The omitted additive constants cancel in variances. Conditioning on the complement of the disjoint cubes makes the fillings independent. The bounds in P (1) multiply at fixed complement and survive the common outer average, giving
$$
 p_n(r)=\sum_i(\beta e_{h_i}d+3d\log(r\lambda_i/\beta))+O(nd).
$$
By P (8) at fixed complement $0\le r p_n'(r)\le Cnd$ after mixing with the actual tilted exterior weights. At the same conditioning the variance of the sum adds. Thus $V_n$ is at least the sum of the displayed lower bounds by total variance. In particular $V_n$ minus that sum is nonnegative and dominates the supremum in (18). Integrate using $\int_{r_0}^1 r V_n\,dr=3nd\log(1/r_0)+O(nd)$ and $\int_{r_0}^1 (r\lambda_i)^{-1/64}dr/r\le64$. This proves (18) without splitting the torus partition into a product of unconditional means.

The analogous bound on $[0,r_0]$ by the global variance alone costs $O(nd\beta)$ since $p_n(0)=0$, $p_n'\ge0$ and $p_n(r_0)\le Cnd\beta$. Neither estimate implies the pointwise lower bound $-n C_v$ for all $r,j$ on the **same** set of fields in [JointExcessVarianceHyp](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L766). That hypothesis also includes the oscillation moment and all labels.

## 9. Comparison with the concurrent work and the remaining test

* [The fixed-wall cell §9](TheWilsonCellAtFixedBoundaryAndItsElectricMagneticContact4D.md#L296) at `37dd0ea2ea` uses a free ordinary cell for the site and rates proportional to $\beta^{7/5-\nu}/R^5$ and $1/(R^3\beta^{1/10}\log^{3/4}(2\beta))$. These vanish. The measured core of (1) is itself tilted. An ordinary interior estimate and a comparison of two endpoint normalizers give no bound on the centered angular covariance of (16).
* The concurrent [six-coupling note](SignedOccupiedWilsonExchangeAndSixCouplingContact_B75A.md#L42), local uncommitted snapshot SHA256 `a33feae5aa8ed551cde046bd3bbc37080a88102aee2dc0917b5d43d1721ef99d`, uses two different periodic boxes. Its (1) follows monomial by monomial from $a(a+1)-b(b+1)=(a-b)(a+b+1)$. In its (4) shifting the factorial coefficient gives the radial difference in the order $E_F d_e-E_H d_e$. Neither calculation includes a squared posterior divided by the predictive density. The homogeneous plaquette estimate of its (2) cannot be substituted at a frozen prefix. Its lines 123–135 explicitly change the mask upon reflection and give a propagation-limited cancellation. Equations (11)–(16) above use the original mask throughout.
* During this calculation [root 2942, diffusive_bound](Aperanton/DiffusiveReturnBoundForTheProjectedWilsonForce4D.lean#L149) landed at `7e3e137d5c9ee965c4e6e8732d77436c814ba7b2`. Its abstract locality hypothesis holds here on paper with $f=Z$, belt projection $\Pi_0$ and distance $m$. Indeed the reflected words expand in $P,Q'$ with at most $2m$ letters. A word of length at most $2m$ applied from the right to $Z$ loses at most one index per letter. Each $P$ preserves $\Pi_0$, and each $Q'$ does so as long as the minimum input index is at least one, as in (11). The coefficients sum to one, also for inverse powers. This verifies the premise without a reflection of physical links. Its conclusion leaves $\|K^\tau Z\|$ at $64\tau\log R\le m^2$. No decay of that term is in the root.
* [Root 2943, joint_path](Aperanton/AnInteriorCorrectionAlongTheJointWilsonTilt4D.lean#L97) at `a6d83703c3` gives two **integrated** covariance identities under a simultaneous source. It does not bound their magnitude by a scale-independent constant. I inspected the archived `Probes/` outputs on the tree at `4e512b3dcf`. Roots 2930, 2942 and 2943 have 18, 12 and 10 reports respectively, each file ending in `LEAN_RC=0`. All named dependencies in those reports are within `propext`, `Classical.choice`, `Quot.sound`. These are checks of the cited modules only. They do not formalize the applications or the variance estimates above.

One can also test (15) with true returns and a shorter list of scales. For $v\le x<R^{-1/2}$ use $\tau=\lfloor1/x\rfloor$. Then $\mu_t([0,x])^{1/2}\le e^2\|K^\tau Z\|$ since $(1-x)^\tau\ge e^{-2}$ eventually. In the dyadic proof of (15) stop just before the first upper endpoint at least $R^{-1/2}$. The omitted band starts above $R^{-1/2}/2$ for large $R$, so by (10) the squared Fejér filter there costs at most $4R(n')^{-4} C R^2\sqrt\beta=o(1)$. It would therefore suffice that
$$
 \int_0^1\|K^\tau Z\|_2\,dt\le c' R^2/(\tau+1),\qquad
 c'<\pi/(8000e^2),                                                        \tag{19}
$$
on those dyadic times, which reach order $R^2$. This tests one signed input under the actual alternating conditional dynamics. No estimate on the whole centered operator is required. Applying contraction and (10) pays $C R^2\sqrt{\beta}$ instead, even at the last time. The missing factor there is of order $R^2\sqrt\beta$ in this comparison of upper estimates. This is no lower bound on the true return.

For the physical application any of the sufficient constants in §§6–9 must work before choosing the tuple and $\delta$, apart from ordinary exterior mass $C_{h,\delta} e^{-\gamma R}$ with $\gamma>0$ also fixed in advance. An onset and prefactor may depend on that fixed tuple and separation. If the clean sum in J (7) is below $\pi-\kappa$, the normalized square-root densities have angle at most $(\pi-\kappa+o(1))/2$, so the contact argument gives a fixed partition fraction. Equations (3), (13), (16) and (18) do not give that margin. The ordinary $R^{-5}$ site test with exponentially small exceptional mass in J (11) is separate. The joint variance at every interpolation, the other channels and the continuum conclusions remain open. No new Lean root is asserted by this paper.
