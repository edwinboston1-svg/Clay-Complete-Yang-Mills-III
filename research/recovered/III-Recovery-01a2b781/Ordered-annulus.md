# Keeping the order of the Wilson annulus measurements

27 December 2026 • Continuation of Reviewing III’s History • Finite Wilson law

**Result on paper.** The exponential moment conclusion at root 2314, line 572, follows from a single signed comparison per good configuration, with the same constant and with a nonnegative contribution from the changes between successive conditional moments. The original variance hypothesis implies the comparison. A Haar example below separates the two requirements. I have no estimate of the required size for the actual raw fields on the continuum schedule.

## 1. The exact place to change the argument

Use the notation and all spatial, regularity and measurability hypotheses of
[Aperanton root 2314](https://github.com/edwinboston1-svg/III/blob/dddda8d65aaadaa1052a399ab97504f51bcfffc4/LEAN/aperanton/Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L572).
Keep the original probability measure throughout. In particular the good event never enters a conditional law.

Let \(R\ge1\), \(n\) be the number of sites, \(d_\infty(z_i,z_l)>4R\) for different sites, and \(H_i\) be the continuous core sum at \(z_i\), supported in the ball of radius \(R+2\). Write \(\mu_i=E H_i\). Use the ball convention of the library, which tests the base of each positive link. Starting at the **largest** ball and revealing one shell at a time, put

\[
 r_k=2R-1-k,\quad 0\le k<R,\qquad
 x_{ik}=E[H_i-\mu_i\mid\text{outside }B_i(r_k)],\quad
 \bar x_i=R^{-1}\sum_k x_{ik}.
\]

The source already has \(|Y_i|A_i=\bar x_i+o_i\), where \(A_i\) is the centred annulus mean and \(o_i\) the signed core oscillation. See the [one-box identity](https://github.com/edwinboston1-svg/III/blob/dddda8d65aaadaa1052a399ab97504f51bcfffc4/LEAN/aperanton/Aperanton/MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean#L367). Root 2314 lines 534–561 bound the absolute value of this radius average by the average of the absolute values. Lines 615–650 then use convexity. Line 437 additionally offers an absolute covariance bound, but the main proof does not invoke it.

Fix \(\sigma_i\ge0\). For **each fixed** \(a_i=\pm\sigma_i\), set

\[
 F_{ik}=E[\exp(a_i(H_i-\mu_i))\mid\text{outside }B_i(r_k)],\quad
 L_{ik}=\log F_{ik},\quad
 G_a=\log E\exp\!\left(\sum_i a_i(H_i-\mu_i)\right).
\]

The common Wilson normalizer \(G_a\) includes all interactions. It cannot be replaced by a sum of one-box logarithms. Put \(p_k=(R-k)/R\) for \(1\le k<R\),
\(d_{ik}=L_{ik}-L_{i,k-1}\), and

\[
 b_p(d)=\log(1-p+p e^d)-pd,\qquad
 B_a=\sum_{i,k\ge1} b_{p_k}(d_{ik}),\qquad
 D_a=\sum_i R^{-1}\sum_k (L_{ik}-a_ix_{ik}).
\]

Both \(B_a\) and \(D_a\) are nonnegative by convexity. A fully explicit lower bound is
\(b_p(d)\ge p(1-p)(|d|-1+e^{-|d|})\).
Indeed \(b_p(0)=b'_p(0)=0\) and \(b_p''(u)=p(1-p)e^u/(1-p+p e^u)^2\ge p(1-p)e^{-|u|}\). Integrate twice.

**Replacement test.** For each \(W\in E\) take \(a_i=+\sigma_i\) when \(\bar x_i(W)\ge0\) and \(-\sigma_i\) otherwise. Require only

\[
                  G_a-D_a(W)-B_a(W)\le C/2.                    \tag{1}
\]

Keep \(2\lambda_i\le \sigma_i|Y_i|\) and the original bound \(E[1_E\exp(\sum_i\sigma_i |o_i|)]\le D\). Then

\[
 E[1_E\exp(\sum_i\lambda_i|A_i|)]
 \ \le\ \tfrac12\,2^n\exp(C/2)+\tfrac12 D.                       \tag{2}
\]

## 2. Why the order pays without changing the normalization

For fixed signs form the positive random variable

\[
 W_a=e^{-G_a}\prod_i F_{i0}
       \prod_{i,1\le k<R}(1-p_k+p_k F_{ik}/F_{i,k-1}).
\]

**Its expectation is one.** For any vector of radii between \(R\) and \(2R-1\), condition on the links outside the union of the corresponding balls. No plaquette reading one ball reads another. A plaquette touching a ball of radius \(r\) is inside radius \(r+2\), and \((2R-1)+2+(2R-1)=4R\). The support of each \(H_i\) also misses every other ball. Product Haar and the factorization of the Wilson density thus give the product of the corresponding \(F_i\)'s as the conditional moment of the entire exponential. The statement holds with arbitrary exterior test functions. It is also the calculation of root 2314 lines 174–202 before taking logarithms.

Start with all radii outermost. Decrease one radius at a time, respecting each site's order. The product just described is a positive martingale for this growing exterior information. Its new value divided by its old value is exactly \(F_{ik}/F_{i,k-1}\). Each affine factor therefore has conditional mean one. The previously accumulated product is measurable before this reveal. Iterate the tower law, starting with \(E\prod_i F_{i0}=e^{G_a}\). All factors have finite bounds at fixed volume by compactness and positivity. This argument also covers \(R=1\), where there are no updates.

Pathwise summation by parts gives
\(L_{i0}+\sum_{k=1}^{R-1}p_k d_{ik}=R^{-1}\sum_k L_{ik}\).
Consequently

\[
 \log W_a=\sum_i a_i\bar x_i+D_a-G_a+B_a.
\]

On \(E\) use the specified signs in (1). Then
\(\exp(\sum_i\sigma_i|\bar x_i|)\le e^{C/2}\sum_{a}W_a\).
The sum runs over the \(2^n\) labelled sign choices, retaining duplicates for zero amplitudes. This is where the cost of choosing signs after observation is paid. The selected weight alone need not have mean one. Finally use the one-box identity, the triangle inequality **after** averaging, and \(\exp((u+v)/2)\le(\exp u+\exp v)/2\). Integrating gives (2).

For comparison, at every common radius the original all-sign, all-tilt lower variance bound gives
\(\sum_i a_i x_{ik}\le\sum_i L_{ik}-G_a+C/2\)
by root 2314 line 208. Average in \(k\) for the one selected sign vector. This implies (1) even with \(B_a\) dropped. No premise saying the covariances are nonnegative was used. The gain need not exceed the gain of the arithmetic mixture on every path. One can mix two mean-one constructions with fixed prior weights, charging the logarithm of the reciprocal weight for choosing the better one.

## 3. Checks on the actual zero-coupling SU(2) law

**Different history, identical multiset.** Use \(R=3\) on a periodic torus of side at least 13. Use the 12-plane plaquettes based at \(4e_0,5e_0\). Every link base of each square is on the indicated shell. Their fundamental traces \(X_4,X_5\) are independent at \(\beta=0\). Under Haar, \(E X^2=1\) and \(E X^4=2\), obtained by integrating \(X=2\cos\theta\) against \(2\sin^2\theta\,d\theta/\pi\).

Take \(B=1/2+X_5^2/2\), \(V=1/4+3X_4^4/8\), \(H=\log(BV)\), \(a=1\). Both factors have mean one. Omitting the common centering multiplier, the readings at radii \(5,4,3\) are \(1,B,BV\). Centering cancels against the global normalizer.

| \(X_5^2\) | \(X_4^4\) | Conditional moments | Geometric mean | Ordered weight |
|---|---|---|---|---|
| 3 | 0 | \(1,2,1/2\) | 1 | \(5/4\) |
| 0 | 10 | \(1,1/2,2\) | 1 | \(4/3\) |

All chosen traces are attainable on disjoint plaquettes. The average conditional means of \(H\) are identical on the two paths, since \(2\log B+\log V=0\) on each and the omitted expectations are constants. The centred average is positive by strict Jensen. The cases thus use the same selected plus sign. These particular paths are pointwise examples. The strict difference persists in neighborhoods by continuity. This field illustrates a finite observation and is not identified with any raw curvature channel.

**A strict separation with growing radius.** For any \(R\ge2\), side \(8R+5\), take a translated field measuring the trace of the tangential 12 plaquette based at \(z+(R+1)e_0\). Use \(Y=\{z\}\), so \(o=0\). The estimate of line 572 permits this support. Take \(E\) the whole space and \(\sigma=R\). At the innermost radius the plaquette is known, so the conditional variance is zero. At tilt zero the full variance of the signed source is \(R^2\). The old finite hypothesis thus needs \(C\ge R^2\).

At each of the other \(R-1\) radii the plaquette is integrated completely. Hence \(D_a=(1-1/R)G_a\). Since the ordinary trace is bounded by two and has mean zero, \(G_a\le2R\), so (1) holds with **\(C=4\)** for all these radii. The same calculation gives \(4n\) for disjoint translated copies at the required separation. This separation already follows from averaging. The two-history example above isolates the additional effect of order. These are zero-coupling, radius-dependent test fields and do not satisfy the whole tower specification merely by this construction.

## 4. A check against overclaiming

For fixed direction \(a\) replace it by \(t a\), holding signs fixed. At zero tilt the derivative of the log of the normalized product is \(S=\sum_i a_i\bar x_i\). Since \(E W_{ta}=1\), differentiation twice at zero yields
\(E[(G_{ta}-D_{ta}-B_{ta})''|_{t=0}]=E S^2\).
All derivatives are bounded near zero at fixed volume. Thus the fluctuation of the averaged exterior prediction is still present. The correction removes exactly the excess quadratic cost of treating the reveals separately in expectation. Reordering cannot eliminate a positive reflected square.

For a one-site check, any separator lying outside the **largest** ball predicts the same component of every conditional mean by the tower law. Its prediction variance is at most the variance of the averaged predictor. The earlier mirror obstruction on such separators remains. A bound on that variance by itself supplies no full exponential estimate.

This is a conditional probability identity. It works for U(1), the two-element group, the quaternion group, SO(3), SU(5), and five-dimensional SU(2) with the same separation assumptions. It also works for a local Gaussian specification when the products are integrable and the same conditional factorization holds. It gives no mass prediction for any of them. A group-specific physical estimate must enter in (1) or in the other hypotheses.

## 5. The remaining Wilson experiment

Use the raw fields and core boxes of root 2314 line 766, the very same signs and normalization above, and the radii at fixed physical separation. For exponent four the tilt is \(32/c_{\rm weib}\). Bound (1) with \(C=nC_v\), keep the original \(D^n\) oscillation bound and the \(C_{\rm lf}e^{-\gamma R}\) exception probability. The constants \(C_v,D,\gamma\) have to precede the choice of \(n\), channels and separation. A failure would be a sequence where the residual per site becomes unbounded on sets too large to discard. Test the one-site reflected prediction first, then mixed signs on the same tower.

This would supply the moment estimate used downstream. It does **not** imply the original pointwise joint excess variance hypothesis. Replacing that input in the formal end theorem would require routing the new moment estimate through the subsequent Lean implications. The accompanying Lean draft treats one conditional update and two scalar checks only. The exact arithmetic file checks finite cases and a look-ahead control. The all-radius argument in this note is a written proof.

