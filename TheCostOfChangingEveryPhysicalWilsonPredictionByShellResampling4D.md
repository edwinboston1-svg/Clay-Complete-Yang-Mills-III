# The cost of changing every physical Wilson prediction by shell resampling

Edwin Boston. 28 December 2026. A continuation of [One cap at the first
Wilson radius](OneCapAtTheFirstWilsonRadiusAndTheWholeAnnulusWindow4D.md).

## What changes

Write \(Q_{R,z}\) for the normalized Wilson conditional integral over the
links whose bases are at torus sup distance at most \(R\) from \(z\).
Use the ordinary periodic Wilson probability for the outer integral.
Colour links by whether the distance of the base from \(z\), modulo four,
is in \(\{0,1\}\) or in \(\{2,3\}\). Write \(P_0,P_1\) for the two
projections that integrate all links of the indicated colour with the
other colour held. One time step is \(T_z=(P_0+P_1)/2\).
There are no bounds on the density or on the oscillation of the action
in the finite-volume argument. The probabilities are the normalized
ones for that lattice at that coupling.

For \(f\) supported within radius \(r\) and \(|f|\le A\), the following
holds for each integer \(d\ge0\) with \(r+5d\le R\) and each real \(x\ge0\).
\[
 E\big|Q_{R,z}(T_z^t f-f)\big|^2
 \le 10 A^2 \exp\{t x^2/2-dx\}.                                      \tag{1}
\]
In particular for \(t>0\) choose \(x=d/t\). This gives Gaussian suppression
in \(d/\sqrt t\). Even when \(t\) exceeds the distance to the exterior
many times, the error can be small.

## Why the bound holds

The [finite propagation proof](Aperanton/FiniteSpeedOfReflectionsInThePeriodicWilsonShells4D.lean)
cuts each colour at a distance \(c\in[r,r+3]\) for which both distances
\(c+1,c+2\) are of the other colour. Every plaquette reading a link of
the truncated region is inside radius \(c+2\). Hence the conditional mean
over the truncated region is invariant under changes of the entire colour.
Pairing against continuous functions of the other colour proves equality
with the full projection. The square of the difference has zero Wilson
integral and continuity gives equality everywhere.

Each \(S_i=2P_i-I\) is a self-adjoint involution in the Wilson pairing.
For every alternating word \(v\) of length \(j\) in these reflections,
\(vf\) is supported within \(r+5j\) and \(E(vf)^2=Ef^2\).
If \(w\) reads the exterior of the radius-\(R\) ball, then
\(E[w vf]=E[wf]\) for \(j\le d\).

The [walk argument](Aperanton/DiffusionOfTheWilsonShellsAndThePhysicalJointCap4D.lean)
moves a step off the test \(w\) onto \(vf\). With weight \(1/2\) the
length stays put. With weight \(1/4\) each it grows or decreases by one.
At zero both moves grow the word. This follows from
\(T_z=(2I+S_0+S_1)/4\) and cancellation of two equal reflections.
With \(B\ge Ef^2+Ew^2\), the absolute difference between \(E[(T_z^t w)vf]\)
and \(E[wf]\) is bounded by
\[
 2B e^{-dx} e^{t x^2/2}\cosh(jx).
\]
At time zero use the exact pairing up to \(d\), then use the bound on the
two pairings from their squares. The induction uses
\((1+\cosh x)/2\le e^{x^2/2}\), including the reflected step at zero.
At length zero take \(w=Q_{R,z}(T_z^t f-f)\) and \(B=5A^2\).
Pairing with the difference gives its projected square. This proves (1).

## The actual joint integral

For \(f_i\) at \(z_i\) put
\[
 C(f)=E\exp\min\{\textstyle\sum_i |Q_{R,z_i}f_i|,\,2\gamma R\},
 \qquad g_i=T_{z_i}^{t_i}f_i .
\]
Assume \(2r+10\le R,\ |f_i|\le 2 e^{\gamma R}\) and
\(2000\gamma t_i\le R\) for a common \(\gamma>0\).
Take \(d=\lceil R/10\rceil,\ x=200\gamma\). Equation (1) costs at most
\(40e^{-8\gamma R}\) per centre. For \(u=\gamma R\), use
\(e^{2u}|y|\le e^{-2u}+e^{6u}y^2\) and the Lipschitz constant
\(e^{2u}\) of the clipped exponential. Thus
\[
 |C(g)-C(f)|\le41 n e^{-2u},\qquad C(g-f)\le1+41n e^{-2u}.             \tag{2}
\]
No independence, separation, positive sign or common choice of time
is required. Each time vector is fixed before the outer integral.

In [the tower specialization](Aperanton/TheJointCapForTheEvolutionOfAllRawWilsonChannels4D.lean)
take \(R=\lfloor\delta/(16a_m)\rfloor\) and the actual
\(f_i=c_{\alpha_i}^{-1}R^{p_i}(\psi_{\alpha_i}(z_i)-E\psi_{\alpha_i}(0))\)
of root 3083. For every positive \(\gamma\), every positive channel
table \(c\), every fixed tuple and every fixed positive \(\delta\),
eventually the two errors in (2) are at most \(e^{-\gamma R}\).
The trace limit and the polynomial multiplier bounds of the tower
are used to pay the size comparison. All sites and all allowed time
vectors are covered at that level. The cost does not use a bound
on \(R^p/\beta\).

For the normalized 24-face cell use \(f=R^4(\psi-E\psi)/A,\ A\ge2\).
For \(k\ge2,\ R\ge12,\ 4000 k t\log R\le R^2\), the logarithmic test
of root 3054 changes by at most \(41R^{-4k}\). The test on the difference
is at most \(1+41R^{-4k}\). This follows by taking
\(\gamma=2k\log R/R\). This finite estimate applies above crossover.

## Noisy observations

[The stopping argument](Aperanton/BothSignedWilsonHeadsAtEveryNoisyPrefixDuringShellResampling4D.lean)
uses the actual binary channels of root 2962, including zero-charge bits.
At \(W\) held outside radius \(L\ge R\) let \(E_W\) integrate the
radius-\(L\) ball. A prefix has positive likelihood \(A\). For a finite
family \(X_i=g_i-f_i\), stop as soon as any
\[
 \left|E_W[A X_i]/E_W[A]\right|>e^{-\gamma R}.
\]
The test includes the empty prefix and the last one. Each observation
may depend on previous results and must read the exterior of the inner
ball. The remaining tree can be different at each child.
Put \(H=\sum_i|Q_{R,z}X_i|\) for one centre. At a stop the threshold
times the prefix mass is bounded by \(E_W[A H]\), by exact insertion
of the inner conditional integral. Before a stop the two child bounds
sum back to that same quantity. Consequently \(B(W)=e^{\gamma R}E_W H\)
bounds the stopping probability for every such tree and
\(E B\le 41n e^{-\gamma R}\).
The majorant is common to the trees. The probability refers to one
chosen tree, with all its prefixes tested together.

The specialization takes \(f_i=a_i R^5\) times the ordinarily centred
electric and magnetic head with indices \(1,k_i,l_i\), under the true
SU(2) action. Include both 112 and 123 and either sign in this list.
The size condition \(16|a_i| R^5\le e^{\gamma R}\) holds eventually
for each fixed list. The bound is for \(R\ge14\).

## A common event for every allowed time

The following are direct consequences of the finite estimates. To
choose times after seeing the predictions, put every pair \((i,t)\),
\(0\le t\le m=\lfloor R/(2000\gamma)\rfloor\), into the list at once.
The sum of the maxima of the absolute prediction errors is at most
the sum over this list. By (2) its capped exponential has mean at most
\(1+41 n(m+1)e^{-2\gamma R}\). Also, the mean of the largest absolute
change of the clipped exponential over all time vectors is at most
\(41 n(m+1)e^{-2\gamma R}\). Indeed the Lipschitz bound preceding (2)
holds pointwise with the sum over the enlarged list. There is no
factor \((m+1)^n\). The choice is made on the values of the conditional
predictions, outside the integrals defining those predictions.

For the signed heads at one centre take the same enlarged list in
`head_stop`. The ordinary exterior set \(B>e^{-\gamma R/2}\) has
mass at most \(41 n(m+1)e^{-\gamma R/2}\) by Markov's inequality.
At each remaining exterior and for every legal tree, the chance of
any error above \(e^{-\gamma R}\), at any prefix and any allowed
time, is at most \(e^{-\gamma R/2}\). This also covers the empty
record at \(L=2R+1\). These two corollaries use the checked bounds
on longer lists. The maxima and the exterior set are spelled out
here on paper.

## Boundary of the result

The estimate on \(C(g-f)\) is unconditional under the stated field
and size conditions. To prove the original JointCap one still needs
a bound on \(C(g)\) uniform in the level and separation with the
required cost per site. In particular (1) also holds when a slow
component is transmitted almost unchanged. It supplies no upper
bound on that component. The ordinary stopped estimate controls a
change in the signed predictions. It does not bound the original
predictions, the simultaneous tilted partition ratios, or the actual
predictable entropy on the retained set. The hypotheses on clean balls
in root 3094 and the transfer estimates on the cold schedule have not
been supplied by this argument.
