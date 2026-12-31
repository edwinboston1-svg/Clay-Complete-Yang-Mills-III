# The last Wilson crossing and the two annulus clauses

Edwin Boston, III. Manual continuation of the Wilson recursion, 27 December 2026.

## 1. Which statements are involved

In the end theorem with tied rows in
[the earlier file](Aperanton/EndTheoremOfSU2OnTheTargetWithTiedRows4D.lean)
there are two different annulus requirements. In the notation of the master
ledger they occur in H2(1) and in the use of H6. The first concerns the
ordinary normalized cell observable, at **all** radii in a window. The
second concerns the raw fields of the chosen tower at **fixed physical
separations**. The end theorem consumes the conclusion of
§5 below at the point where the earlier file uses joint excess variance.

Write \(P\) for the ordinary periodic Wilson law and \(Q_{r,z}\) for
the conditional expectation which resamples the links whose bases lie
in the closed radius \(r\) ball at \(z\). Let \(c\) be a real constant.
For a translation covariant field \(f\) take \(c=E f(0)\). The annulus is
the arithmetic average of \(Q_{R+j,z}f(z)-c\) for \(0\le j<R\).

## 2. The last crossing

[The first file](Aperanton/TheLargestWilsonPredictionOverAllNestedBallRadii4D.lean)
treats any finite interval \(b\le r<b+d\). Let \(A\) be the event that
\(|Q_{r,z}f-c|>t\) somewhere in this interval. Suppose \(H\) is continuous
and \(Q_{r,z}H\ge w\ge0\) at each crossing. Then
\[
 wP(A)\le E[1_A H].
\]
Charge a configuration to its **largest** offending radius. Its assignment
to \(r\) depends only on the exterior of that ball, since the exteriors
shrink as \(r\) increases. Integrate the charge with the indicator form
of the Wilson tower law. The assigned events are disjoint. This direction
of stopping is essential.

For \(v\ge0\), putting \(H=(|Q_{b,z}f-c|-a)_+\) gives
\[
 vP\{\exists r:\ |Q_{r,z}f-c|>a+v\}
 \le E (|Q_{b,z}f-c|-a)_+.
\]
The bound has no interval length on the right. A ceiling \(B\) on the
absolute centred inner prediction and \(a\ge0\) bound this last expectation
by \(B P\{|Q_{b,z}f-c|>a\}\). Exponential Jensen likewise gives the
exponential maximal inequality. In the SU(2) head estimate the rate is
\(\beta/384\) with the original one-site price from root 2930.

## 3. Many adaptive observations under the actual SU(2) law

[The joint proof](Aperanton/TheJointExponentialMomentForAdaptivelyChosenWilsonHeadRadii4D.lean)
uses the conditional means of a positive field \(H\). Write \(X\) for the
maximum of zero and these means. When scanning from larger to smaller balls,
if the old maximum is \(Y\), the increase of its square is at most
\(2(X-Y)Q_r H\), using \(X\) here for the updated maximum. The increment
\(X-Y\) reads only the exterior. Integrate against any continuous nonnegative
weight \(W\) exterior to all trial balls. Telescoping and completing the square
give
\[
 E[WX^2]\le2E[WXH]\le \tfrac12 E[WX^2]+2E[WH^2].
\]
The factor four in the resulting inequality is the classical Doob square
constant. Wilson collar locality allows us to use all the other maxima
as factors of the weight, then all previously exposed raw factors as well.
No independence of collar values is needed.

For sides divisible by four and \(0\le\beta\le M\), take one electric–magnetic
head \(f_i\) of root 2930 at each centre and let
\(H_i=\exp((\beta/768)|f_i-c_i|)\).
Take all radii \(2\le r<2+d\) and pairwise distances strictly greater than
\(2(2+d)+1\). The three plaquettes per head form disjoint sets across centres.
Their union is charged with the ordinary joint plaquette moment. The torus
mean costs at most the same price per field again. Thus there is one
continuous \(B\) such that, for every configuration and every vector of radii,
\[
 \exp\!\left(\frac{\beta}{384}\sum_i|Q_{r_i,z_i}f_i-c_i|\right)
 \le B,\qquad
 E B\le (4 e^{\mathrm{siteCost}})^n .
\]
The same \(B\) works simultaneously for the annulus means whenever
\(2\le r_i\) and \(2r_i\le 2+d\). The selections need no measurability for
this pointwise statement. For measurable selections one may integrate
the dominated quantity. This yields the full power \(R^p/384\) on the
range \(R^p\le\beta\). It gives no such conclusion at a fixed physical
separation as the mesh goes to zero.

## 4. All orders of the ordinary cell

[The cell proof](Aperanton/AllFixedAnnulusOrdersFromLogarithmicTestsOnDyadicWilsonBalls4D.lean)
uses the fixed-order quantifiers. In each octave \(r\le R<2r\) take the
dyadic \(r\). If \(r^4\le\beta\), the existing faithful-carrier estimate
applies directly since \(R^4\le16\beta\). Otherwise set
\(x=|Q_{r,0}f(0)-c|\) for the normalized plaquette cell field, so \(x\le2\).
The remaining test for \(A\ge2,\ D\ge1\) is
\[
 E\min\{\exp(r^4 x/A),r^{4k}\}\le D^k
\]
eventually in the level, for each fixed \(k\ge2\), uniformly at these
dyadic radii in the UV window. The exponential ceases to increase at
logarithm \(4k\log r\). Below the cap the exponential series pays for
\(x^k\). Above the cap the ceiling 2 does so. Conditional Jensen at the
inner ball and over the annulus gives the required moment with coefficient
\(16AD\) before allowing for the short octaves and the carrier normalization.
The resulting H2(1) has \(C_{\rm span}=0\). The dyadic test above crossover
has not been proved. The midpoint and the two families of step estimates
are separate hypotheses.

## 5. The chosen tower

[The end theorem](Aperanton/TheTiedRowTargetOfSU2FromOneExteriorTestPerChannel4D.lean)
uses the following sufficient condition. For fixed \(u,\gamma>0\) and
constants \(A_\alpha\ge0\), take each raw channel of the chosen tower
separately. For every fixed \(0<\delta\le u\) require, eventually in the level,
\[
 P\{|Q_{2r+1,0} f_\alpha(0)-c_\alpha|>A_\alpha r^{-p_\alpha}\}
 \le D_{\alpha,\delta} e^{-\gamma r},\qquad
 r=\lfloor\delta/(16a_m)\rfloor .
\]
This is in the form of the ordinary exterior test (284). Its fields,
powers and quantifiers matter. A result just for the two head insertions
of the prediction experiment does not give this family.

At target separation \(\delta\) and radius \(R\), apply the hypothesis at
\(\delta/4\) and denote that smaller radius by \(r\). Eventually \(2r+1\le R\)
and \(R\le6r\). Apply §2 with \(b=2r+1\) and \(v=r^{-p_\alpha}\).
The two growth factors \(2r^{p_\alpha}\) and the raw site sup norm are
each at most \(\exp(\gamma\delta/(384a_m))\) eventually. This follows
from the polynomial multipliers and trace limit already used for these
rows. Since \(r\ge\delta/(96a_m)\) their product consumes at most half
the original exponent. Translation and a union bound cost
\[
 \left(\sum_i D_{\alpha_i,\delta/4}\right)e^{-\gamma R/12}.
\]
On the common event the annulus constants are
\((A_\alpha+1)6^{p_\alpha}\). The tower witnesses may be taken as
\(Y_i=1,\ L_\alpha=1,\ M_{\rm mgf}=e\). The resulting statement has no
hypothesis on a joint source, though its one-site tail demand can be
strong. There is no assertion that the assumptions are necessary.

The theorem `su2_tiedRows_of_one_exterior_test` uses both replacements on the same cold schedule
and with the binary row choices, further mixing and other hypotheses of the
tied-row theorem. It proves an implication. Neither the exterior probability
estimate nor the predictable entropy bound of (59) follows from this work.
The simultaneous tilted variance, cold schedule, other lattice hypotheses,
continuum identities and full Millennium claim remain separate obligations.

## 6. The schedule and the remaining comparisons

The specialization `su2_tiedRows_at_remaining_contacts` uses
[the signed two-loop comparison](Aperanton/PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D.lean)
of root 3045. Take \(M=4\,2^{22+j}\), intercept \(2c\) for the faithful
one-loop slope \(c\), and zero shifts. On step \(i\) put \(N=2^{22+j+i}\).
Among the couplings between the start and the target of that step,
the only contact input requested is
\[
 \operatorname{Joint}(N,t,0.01875)
 \quad\text{if}\quad 0.035\le A(N,t)\le0.10,\qquad
 0.09<\operatorname{twistCap}(N,t)+0.350001(\operatorname{target}(i)-t).
\]
The specialization derives the cold schedule from this input. The
contact implication itself is open.

There is also an important distinction between two filtrations.
The [incoming excess estimate](Aperanton/BothWilsonCurrentsFromOneOrdinaryIncomingExcess4D.lean)
and [stopped forecast](Aperanton/TheStoppedOrdinaryWilsonForecastOnActualRawRecords4D.lean)
of roots 3027 and 3028 concern records with the actual fixed joint
prediction and its full tilt. The unweighted raw head in §3 cannot be
substituted for that terminal excess. In particular the factor
\(\sqrt{P_r}\) in [the compensated predictable bound](Aperanton/WilsonPredictableEntropyAndTheExactInnerPressure4D.lean)
still needs to be removed at a controlled price on one common event.
The ordinary estimates proved here do not remove it.
