# One cap at the first Wilson radius and the whole annulus window

Edwin Boston, III. 28 December 2026. A consequence of the square estimate in
[The last Wilson crossing and the two annulus clauses](TheLastWilsonCrossingAndTheTwoAnnulusClauses4D.md).
The [Lean proof](Aperanton/OneJointCapForAllLaterWilsonBallAndAnnulusPredictions4D.lean)
uses the actual periodic Wilson integral.

## The finite-volume statement

Take \(n\) continuous fields \(f_i\) supported on the links with bases
in the balls of radius \(b\) about \(z_i\). Include the centering and
the scale factors in the fields. Assume the centres are pairwise at
torus distance greater than \(2(b+d)+1\). Set
\[
 X_{\mathbf r}=\sum_i |Q_{r_i,z_i} f_i|,\qquad X=X_{(b,\ldots,b)} .
\]
Suppose \(T\ge0\) and \(1+X/2\le e^{T/2}\) on the whole field space.
Then there exists one continuous nonnegative \(B\) such that
\[
 e^{\min(X_{\mathbf r},T)}\le B\quad(b\le r_i<b+d),\qquad
 E B\le 4^n E e^{\min(X,2T)} .
\]
At a fixed physical separation the size comparison holds eventually for
polynomially bounded fields and \(T=\gamma R\), with any fixed \(\gamma>0\).
The number of fields is fixed before the onset. This size comparison
alone gives no useful bound on the last integral.

## Why the cap is paid once

For each \(0\le a\le T\), consider the supporting line
\[
 L_a(x)=e^{a/2}\big(1+(x-a)/2\big).
\]
It lies below \(F=\exp(\min(X,2T)/2)\) at \(x=X\).
Below the cutoff use convexity. Above the cutoff its positive part
is at most \(e^{T/2}(1+X/2)\le e^T\).

Start with \(F\) and process the centres in any fixed order. At centre
\(i\), replace the current function by the maximum of zero and all
its Wilson projections over the trial radii there. The weighted square
estimate with unit weight costs four in the second moment at each step.
At the same time, every lower line propagates with exactly the same
slope and intercept. Indeed the other predictions already in the sum
have support in balls of radii at most \(b+d+1\) by collar locality.
They are constant on the fibre currently integrated. For the active
term use
\[
  |Q_{r_i,z_i} f_i|
  = |Q_{r_i,z_i} Q_{b,z_i} f_i|
  \le Q_{r_i,z_i}|Q_{b,z_i} f_i|.
\]
The upper function need not be local. Its maximum bounds the result
of this integration for every choice of the active radius. At the end
take \(a=\min(X_{\mathbf r},T)\) and square the upper function.
No interchange of the order of conditional projections is assumed.

## The event

Use \(f_i=\lambda_i(\psi_i(z_i)-E\psi_i(0))\) with the field centering
of the annulus and \(\lambda_i\ge0\). If the initial capped integral
is at most \(D\), put \(E_0=\{B<e^T\}\). Then
\[
 P(E_0^c)\le4^n D e^{-T},\qquad
 1_{E_0}\exp\Big(\sum_i\lambda_i|\mathcal A_{R_i,z_i}\psi_i|\Big)\le B
\]
for every vector with \(R_i\ge\max(1,b)\), \(2R_i\le b+d\).
Choose for each annulus the largest absolute prediction among the
radii in its average. This works for all choices on the same event.
The event is taken under the original Wilson law. No survival
denominator is introduced.

For example, set \(b=R,d=R\). The usual separation \(4R+3\) suffices.
One joint test with logarithmic cap \(2\gamma R\) on the inner
predictions gives the ordinary annulus conclusion with deletion
exponent \(\gamma R\). The exponent is independent of the tuple size.
The scaled predictions can have exponential tails on the retained
set without a fixed constant ceiling independent of the radius. The physical bound on the initial joint integral
still has to be proved. The construction does not change the law of
the noisy experiment or prove its entropy price.

## Specialization to the tower

In `JointCap` use \(R=\lfloor\delta/(16a_m)\rfloor\),
\(\lambda_i=R^{p_i}/c_i\) and \(T=\gamma R\). Require the initial
integral to be at most \(D^n\). The positive \(\gamma\), the radius of
the physical window, \(D\ge1\) and the positive channel constants all
precede the tuple and separation. Only the onset depends on the tuple
and separation. The input concerns the actual raw fields after choosing
the rows and further mixing.

For \(v=\gamma\delta/(144a_m)\), eventually
\(1+n\le e^v,\ \lambda_i\le e^v,\ \|\psi_i\|_\infty\le e^v\).
The last inequality uses translation symmetry, the trace limit and
the polynomial multiplier estimate for the actual tower. Hence
\(1+X/2\le (1+n)e^{2v}\le e^{3v}\le e^{\gamma R/2}\).
The raw locality radius \(m\) lies inside \(R\) eventually. The physical
separation condition gives distance at least \(4R+3\). No extra size
or independence input is needed in `tower_of_cap`. The annulus witnesses
are the scaled absolute annulus means, with power one, moment constant
\(4D\), deletion prefactor \((4D)^n\) and rate \(\gamma\).

The theorem `su2_from_windows_and_caps` uses
[the finite windows of root 3060](Aperanton/ColdWilsonSchedulesFromFiniteWindowsAtArbitraryPositiveSides4D.lean),
[the cell test of root 3054](Aperanton/AllFixedAnnulusOrdersFromLogarithmicTestsOnDyadicWilsonBalls4D.lean)
and the preceding tower estimate together. It retains the estimate
\((5/32)(124/125)^{512q}\) at sides at least \(q\) times the selected
dyadic base at the given level. It uses the centred rows, chooses their
binary coefficients, then tests the tower actually produced. It supplies
a sufficient route to the tied-row target. The windows, the two capped
estimates, the midpoint, step and row hypotheses and the continuum
identities have to be proved. In particular no joint tilted excess
variance estimate or solution of the Millennium problem is claimed here.

## A second way to supply the windows

The same theorem accepts `RemainingStar` in place of the finite
windows. This combines [the initial interval](Aperanton/AUniformInitialIntervalBeforeAnySignedWilsonStarCrossing4D.lean),
[the integrated star](Aperanton/IntegratingTheSignedWilsonStarExchange4D.lean)
and [the simultaneous failure test](Aperanton/PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D.lean).
For side \(N=2^{22+j+i}\) and an interval \([l,u]\) of the step in the
occupied strip, require the contact comparison only if
\[
 l>0.32957181,\qquad N^4(u-l)>0.0002453\,l.
\]
For \(i\ge200(22+j)\) also require, as a condition for testing contact,
that the integral over the middle occupation band exceeds
\(0.01132249-2/10^{20}\). The larger occupied index lies between
\(\lfloor\log N/100\rfloor\) inclusive and \(\lceil4\log N\rceil\)
exclusive. Every smaller partner is kept. Within that interval test only
the interior points where the twist estimate leaves a deficit. Any first
crossing would satisfy all these conditions on the interval and would
have just such a point failing contact. This proves the implication to
windows at a fixed base. The remaining contact test is unproved.
The finite-window selection theorem can choose a new base and intercept.
The bound for the fields has to be supplied on that selected schedule.

## Common growing prefix for the two reflected pairs

The theorem also uses [the two original pairs](Aperanton/ReflectedWilsonCarriesAfterTheGrowingWindow4D.lean)
of root 3080. After selecting the schedule and the torus sequence \(K\),
it produces a common width and depth \(w(j)\to\infty\), with the proved
prefix estimates for the pseudoscalar and stress insertions. It requires
the summable relative comparison on the uncovered suffix for each pair.
The proof splices each suffix into its own prefix before constructing
the three carries. The difference pair still requires its frequent-step
estimate. No sign or size estimate on the uncovered suffix is inferred
from the prefix.
