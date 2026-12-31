# A local equation for the signed Wilson returns and the integrated seam response

Paper calculations using the sources at 5e7040d8ae80. No new Lean entry.
Formula (3) is an exact order-dependent block equation for the original
returns. Formula (9) separates their small singular directions. The
last section treats the signed scalar even where no inverse has been estimated.

## 1. Law, order and zero modes

Fix one of the four boxes in
[root 2872](Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean#L157),
its level potential $s$, setting $y$, and both seam parameters in $[0,1]$.
The [density](Aperanton/CutSlabHeatBathCrossover4D.lean#L2291)
is proportional to $\exp(y\sum_a c_a s(U_a))$ relative to product probability
Haar. The face multiplier $c_a$ is $\tau$ on the cut, $u$ on the middle
and one elsewhere. Call the probability $\pi$. All projections, residuals
and norms for this box at this pair use $\pi$.

Use $x=|y|(\sup s-\inf s)/2$, $q=1,2$ sheets, $L\ge6$,
$H=q(2L)^3$, $p=4LH$ links. The [seam derivatives](Aperanton/SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D.lean#L251)
are $f=y\sum_{\rm cut}s(U_a)$ and $g=y\sum_{\rm middle}s(U_a)$.
Set $F=f-\pi f$, $G=g-\pi g$. Write $S,B$ for the cut and middle
links. Neighbors share a face, with degree at most 18.
Then $d(S,B)\ge h=\lfloor L/2\rfloor-1$ and $|S|=|B|=7H$.
See the [incidence calculation](SpatialPropagationOfTheSignedWilsonSweepReturns4D.md#L16).

Number the links by the [complete list](Aperanton/Dobrushin.lean#L631).
The [function updates](Aperanton/DobrushinMeasure.lean#L655)
apply $P_1$ first, $T=P_p\cdots P_1$, with $P_i$ the conditional
projection integrating link $i$ and $D_i=I-P_i$. Put
$\mathcal E_i=\operatorname{ran}D_i$ and $\mathcal E=\bigoplus_i\mathcal E_i$
in real Gibbs $L^2$. One may restrict throughout to gauge-invariant
functions, since the gauge action preserves the law and every coordinate
complement. Write

$$
D v=(D_i v)_i,\qquad
(\mathcal A v)_i=D_iP_{i-1}\cdots P_1 v,\qquad
X(R)=\mathcal A\sum_{t=0}^{R-1}T^tF .
$$

These are the original [signed collected functions](Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean#L43)
and [single-round linearization](Aperanton/EnergyOfAllSignedWilsonReturnsThroughACompleteSweep4D.lean#L114).
With $\mathbf 1_B$ the coordinate mask,

$$
Q_B(R)=\|\mathbf 1_B X(R)\|^2,\quad
b(R)=\sqrt{J_g Q_B(R)},\quad
J_g=\|DG\|^2,\quad J_f=\|DF\|^2,\qquad J_f,J_g\le42H x^2.
$$

The signed scalar is $\langle X(R),DG\rangle=\langle F-T^R F,G\rangle$.
There is no division by volume, number of visits or variance.

Every conditional density is at least $e^{-12x}$ against Haar. A complete
sweep therefore dominates $\kappa=e^{-12xp}$ times product Haar. Subtract
this common kernel, normalize the remainder and apply Jensen using
$\pi T=\pi$, as in the [fixed-box argument](SpatialPropagationOfTheSignedWilsonSweepReturns4D.md#L767).
On the centered space $\|T\|\le\rho=\sqrt{1-\kappa}$. Thus constants
are the only fixed vectors. For $x=0$ both derivatives are constant,
and $T=0$ on centered functions. At every finite box define

$$
Z=(I-T)^{-1}F,\qquad X=\mathcal A Z,\qquad
\|\mathcal A v\|^2=\|v\|^2-\|Tv\|^2 .
$$

This inverse is on the centered scalar space. Each $\mathcal E_i$
already consists of centered functions. Multiplication by a scalar on
each block preserves their full direct sum. A constraint linking several
blocks requires its own check.

## 2. Exact range-one system for the original order

For distinct $i,j$ let $R_{ij}$ project orthogonally onto
$\mathcal E_i\cap\mathcal E_j$, and set $B_{ij}=I_{\mathcal E_i}-R_{ij}$
on $\mathcal E_i$. The range of $B_{ij}$ is the closure of
$\operatorname{ran}(D_iP_j)$ inside $\mathcal E_i$, since its orthogonal
complement there is exactly $\mathcal E_i\cap\ker P_j$.
For a visit to $j$, put $v'=P_jv$. Then

$$
D_i v'=B_{ij} D_i v-B_{ij}D_i D_j v,\qquad D_j v'=0 . \tag{1}
$$

Indeed $D_iv'$ is in the range of $B_{ij}$ and $v'=v-D_jv$.
If $i,j$ are nonneighbors their conditional projections commute by
factorization of the two-link conditional law given the exterior. In that
case $B_{ij}D_i D_j=0$ and $B_{ij}$ on $\mathcal E_i$ acts as $P_j$.
The nonneighbor step can still change the residual carried by $i$.

For an ordered list $a_1,\ldots,a_s$ avoiding $i$, use
$B_i[a_1,\ldots,a_s]=B_{i a_s}\cdots B_{i a_1}$, with empty product
the identity. Define

$$
U_i=B_i[1,\ldots,i-1],\qquad
L_{ij}=B_i[j,j+1,\ldots,i-1]_{\rm cyclic}\,D_i|_{\mathcal E_j}
\quad(j\ne i),\qquad L_{ii}=0 .
$$

The cyclic list starts at $j$, includes its projection, and stops just
before $i$. For $j>i$ it crosses the end of the round. Let $L_{<},L_{>}$
be the strictly lower and upper parts, $U=\operatorname{diag}(U_i)$, and
$\mathcal H=I+L_{<}+L_{>}$. This plus sign matters. No absolute values
are taken inside a block.

Starting at $v$, iterate (1) up to the visit to $i$. After the visit
the residual at $i$ is zero. Iterating (1) over the suffix and multiplying
by $U_i$ gives the second equality below.

$$
(I+L_{<})\mathcal A v=UDv,\qquad
UDTv=-L_{>}\mathcal A v,\qquad
\mathcal H\mathcal A v=UD(I-T)v . \tag{2}
$$

In particular the exact source and finite endpoint are

$$
\boxed{\mathcal H X= b_0:=UDF,\qquad
       \mathcal H X(R)=b_0-UDT^R F .} \tag{3}
$$

Here $b_0$ is a vector. The scalar $b(R)$ is the charge used in root 2872.
The source has support in $S$ and $\|b_0\|^2\le J_f$. The finite
endpoint can have support anywhere.

All $B_{ij}$ are contractions. By the [projection coefficient identity](SpatialPropagationOfTheSignedWilsonSweepReturns4D.md#L117),
$\|B_{ij}D_i|_{\mathcal E_j}\|$ is the correlation angle coefficient
$\alpha_{ij}=\alpha_{ji}$, at most one and zero off the graph. Consequently

$$
\mathcal H_{ij}=0\quad(d(i,j)>1),\qquad
\max\left(\max_i\sum_{j\ne i}\|L_{ij}\|,
          \max_j\sum_{i\ne j}\|L_{ij}\|\right)
\le K_0:=\max_i\sum_{j\ne i}\alpha_{ij}\le18.
$$

In particular $\|\mathcal H\|\le19$ independently of coupling, box,
seams and order. The blocks act on functions of the **whole field**.
Range one refers to their link indices, as required for the weight
in the inverse lemma. The complete sweep may propagate through the box.

### Why the dense telescoping identity does not give this equation by itself

In this notation ordinary telescoping gives
$D_i(F-T^R F)=X_i(R)+\sum_{j\ne i}D_iX_j(R)$.
The term $D_iD_j$ can be nonzero for commuting projections. On a
product of two fair signs $D_1D_2(\xi_1\xi_2)=\xi_1\xi_2$.
For commuting $D_i,D_j$ their product **equals** $R_{ij}$.
Thus $B_{ij}D_iD_j=0$, although $D_iD_j$ need not vanish.
The projection $B_{ij}$ is applied at the visit, on both terms of
the difference in (1). It leaves the difference unchanged because
that difference is $D_iP_j v$, orthogonal to the common residual
space. This is the cancellation behind the local system.
Merely dropping the distant terms in the dense equation is invalid.

More explicitly, consider a finite fixed list $i_1,\ldots,i_m$, with
removed functions $r_t=D_{i_t}v_{t-1}$. At a visit $t$ to $i$ let $s$
be its previous visit time or zero if absent. Then

$$
r_t=\mathbf1_{\{s=0\}}B_i[i_1,\ldots,i_{t-1}]D_iF
 -\sum_{k=s+1}^{t-1}B_i[i_k,\ldots,i_{t-1}]D_i r_k ,
$$

where the first term is omitted altogether for $s>0$.
This follows by (1) and the own reset at $s$. A neighbor's residual
can immediately reintroduce dependence on $i$. All subsequent projections
are applied to that contribution in the specified order. A distant
visit can remove part of it. For arbitrary order changes the coefficient
on a return can change too. Equation (3) uses the repeated fixed complete
order to make the intervening lists identical across rounds.

For $R\ge1$, componentwise summation of the last display gives exactly

$$
(I+L_{<}) X(R)+L_{>} X(R-1)=b_0,\qquad X(0)=0.
$$

The upper triangle uses the preceding round. Thus another description
of the endpoint in (3) is $L_{>}(X(R)-X(R-1))=-UDT^R F$.
This shows explicitly which visits are missing at the final boundary.
For $R=0$, equation (3) gives zero on both sides.

### Three signs, one round, exact nonzero dense term

Give three signs probability
$(1+\xi_1\xi_2/2)(1+\xi_2\xi_3/2)/8$. Integrating an endpoint gives
mean $\xi_2/2$, and the conditional mean of $\xi_2$ is
$2(\xi_1+\xi_3)/5$. Use order $1,2,3$ and $f=\xi_1\xi_3$.
A constant centering changes none of the following residuals.
The successive outputs are

$$
v_1=\xi_2\xi_3/2,\quad v_2=(1+\xi_1\xi_3)/5,\quad
v_3=(1+\xi_1\xi_2/2)/5 .
$$

Write $a=\xi_1-\xi_2/2$, $b=\xi_3-\xi_2/2$.
The first residual is $r_1=a\xi_3$. After that reset the second
visit restores $D_1 v_2=a\xi_3/5$. The third leaves
$D_1v_3=a\xi_2/10$, exactly the first residual in the next round.
In the **dense** first row

$$
D_1 r_2=-a\xi_3/5,\qquad D_1r_3=ab/5\ne0.
$$

In the **local** first row $B_{12}D_1r_2=D_1r_2$ because
$D_1r_2=-D_1P_2v_1$. On $\mathcal E_1$, $B_{13}$ acts as $P_3$.
Consequently

$$
r_1+B_{13}B_{12}D_1 r_2+B_{13}D_1r_3
=a\xi_3-a\xi_2/10+0=D_1(f-v_3).
$$

The dense row gives the identical answer since
$-a\xi_3/5+ab/5=-a\xi_2/10$. Dropping $D_1r_3$ from the dense row
loses $ab/5$. Dropping the endpoint from the local equation loses
the nonzero correction $-a\xi_2/10$. This is a finite algebra check,
separate from any estimate on Wilson correlations.

## 3. What the inverse argument buys

Write $W_\mu$ for multiplication by $e^{\mu d(i,S)}$ in block $i$,
$\mu>0$. For the two conjugations by $W_\mu^{\pm1}$ the diagonal cancels
and the multiplier on each off-diagonal difference has absolute value
at most $e^\mu-1$. The row and column bounds and Cauchy–Schwarz give

$$
\|W_\mu\mathcal H W_\mu^{-1}-\mathcal H\|
\le\delta=K_0(e^\mu-1).
$$

This verifies the perturbation step of the shared
`DOCS/ORDERED_INFLUENCE_RESOLVENT_2026-12-27_SKYDIVE.txt` test.
If $\mathcal H$ has a bounded inverse on the full direct sum with
$\|\mathcal H^{-1}\|\le1/\sigma$ and $\delta<\sigma$, the Neumann
argument gives the conjugated inverse bound $1/(\sigma-\delta)$.

For the particular Wilson solution even surjectivity is unnecessary.
It suffices that $\|\mathcal H W_\mu X\|\ge\sigma\|W_\mu X\|$.
Indeed $W_\mu b_0=b_0$ and (3) imply
$(\sigma-\delta)\|W_\mu X\|\le\|b_0\|$. Thus

$$
\boxed{\sqrt{J_g Q_B(\infty)}
 \le\frac{\sqrt{J_fJ_g}}{\sigma-\delta}e^{-\mu h}
 \le\frac{42H x^2}{\sigma-\delta}e^{-\mu h}.} \tag{4}
$$

The squared-tail estimate counts the source norm exactly once.
There is no additional target-area multiplier. A usable uniform
small-coupling example is $K_0\le c<1$. Then $\mathcal H$ has inverse
norm at most $1/(1-c)$ by the block Schur bound, so $ce^\mu<1$
works on the full space. The [SU(2) calculation](SpatialPropagationOfTheSignedWilsonSweepReturns4D.md#L315)
supplies this regime simultaneously on all levels for
$0\le\beta\le19/200$. The statement about a single weighted vector
above is a sufficient premise, not a lower bound already proved on it
at large coupling.

For scale, a sufficient uniform choice at fixed coupling and level is
$\mu=10\log N/N$ and $\sigma\ge360\log N/N$ for large $N$.
Indeed $e^\mu-1\le(3/2)\mu$ eventually, so $\delta\le270\log N/N$.
Since $h\ge N/2-2$, the right side of (4) is then
$O_{\beta,k}(N^{-1}/\log N)$ in each row. This quantifies the singular
scale that would be sufficient even if the inverse norm grows with the
side. The actual estimate (5) below is much weaker.

**Why scalar invertibility alone is insufficient.** Write
$\mathcal M=\operatorname{ran}\mathcal A$ from the centered space.
This is closed because $\|\mathcal A v\|\ge\sqrt\kappa\|v\|$ there.
By (2) the map $\mathcal H$ takes $\mathcal M$ bijectively onto
$(I+L_{<})\mathcal M$. In fact $I+L_{<}$ is invertible by finite triangular
summation. In particular a solution of (3) in $\mathcal M$ is unique.
An explicit bound for its singular value on $\mathcal M$ is

$$
\|\mathcal H\mathcal A v\|
\ge\frac{\sqrt{\kappa}\,(1-\rho)}{\sum_{j=0}^{p-1}18^j}
       \|\mathcal A v\| . \tag{5}
$$

Use (2), the triangular inverse bound, and
$\|(I-T)v\|\ge(1-\rho)\|v\|$. This is a poor finite-box bound.
It does not apply automatically to $W_\mu X$. The image condition
ties together innovations from a common input and no invariance of
$\mathcal M$ under spatial weights has been used. Neither invertibility
on all blocks nor a uniform full-space singular value follows from
(5). In particular a spectral-radius estimate on $T$ alone would not
justify (4).

**A concrete obstruction to restricting the weighted inverse.** In the
three-sign example, center the same $f=\xi_1\xi_3$. Its mean is $1/4$.
Then $TF=(\xi_1\xi_2-1/2)/10$ and $T^2F=0$. The second round has
only the first removal. Hence $X_2=r_2$ and $X_3=r_3=\xi_1 b/5$ even
at infinite time. The spatial weight from the actual support $\{1,3\}$
is $(1,w,1)$ with $w=e^\mu>1$.

If $W_\mu X=\mathcal A v$, its second component forces
$D_2(P_1v-w v_1)=0$. The function in parentheses ignores both
links 1 and 2, so it has the form $c_0+c_1\xi_3$. Its contribution
to the third component after $P_2$ is $c_1 b$. The required identity
$w\xi_1 b/5+c_1 b=\xi_1 b/5$ is impossible on the full-support law.
Thus even a stationary physical vector need not remain physical under
its own source weight. This rules out a general argument based on (5)
on the restricted space. It does not rule out an inverse on the full
direct sum, or any particular Wilson lower bound.

**Endpoint and common horizons.** Directly from (3) and the original
series, without any condition on $\mathcal H$,

$$
X-X(R)=\mathcal A T^R Z,\qquad
|b(R)-b(\infty)|\le
\sqrt{J_g}\,\rho^R\sqrt{\operatorname{Var}_\pi f}/(1-\rho). \tag{6}
$$

For the signed scalar the error is at most
$\rho^R\sqrt{\operatorname{Var}_\pi f\operatorname{Var}_\pi g}$.
For $R=0$ use the zeroth power one. These rates are uniform on the
seam square at each fixed box and coupling. They allow a common late
$R$ for all four boxes by taking a maximum. No localized transient
has been assumed.

## 4. A source-specific estimate without a block inverse

This estimate is valid at every coupling. Put $M=19$, $A=\mathcal H^*\mathcal H$,
$n=\lfloor h/2\rfloor$, and choose $0<s_*<M$. The spectrum of $A$
is contained in $[0,M^2]$. For the Chebyshev polynomial $T_n$ use

$$
p_n(z)=
\frac{T_n((M^2+s_*^2-2z)/(M^2-s_*^2))}
     {T_n((M^2+s_*^2)/(M^2-s_*^2))}.
$$

The recurrence [used in the slab calculation](Aperanton/CouplingWeightedUR6bAndColoredSlabContraction4D.lean#L231)
gives $T_n(\cos t)=\cos(nt)$ and $T_n(\cosh t)=\cosh(nt)$.
Thus $p_n(0)=1$, $|p_n|\le1$ on $[0,M^2]$, and on $[s_*^2,M^2]$

$$
|p_n|\le\eta_n=\operatorname{sech}(2n\operatorname{arctanh}(s_*/M))
\le2e^{-2ns_*/M}. \tag{7}
$$

Now $1-p_n(z)=zq_{n-1}(z)$. By (3)
$(I-p_n(A))X=q_{n-1}(A)\mathcal H^* b_0$. Its support has distance
at most $2n-1<h$ from $S$, since $A$ has range at most two and
$\mathcal H^*$ has range at most one. Consequently

$$
\mathbf1_B X=\mathbf1_B p_n(A)X . \tag{8}
$$

Let $\Lambda_{s_*}=\|\mathbf1_{[0,s_*^2)}(A)X\|$ with a spectral
projection in this definition. The complementary component of $X$
has norm at most $\|b_0\|/s_*$ by $\|\mathcal H X\|^2=\langle X,AX\rangle$.
Orthogonality before restriction to $B$ gives

$$
\boxed{Q_B(\infty)\le
\Lambda_{s_*}^2+\eta_n^2 J_f/s_*^2.} \tag{9}
$$

The low term includes the full projection of the physical solution on
$\ker\mathcal H$. Trivial intersection of $\mathcal M$ with that kernel
would not imply orthogonality to it. No low component is discarded.

These spectral quantities are measurable in the two seam parameters.
For clarity, identify each law with product Haar $L^2$ by multiplication
by $\sqrt w$ for $w=d\pi/d{\rm Haar}^{\otimes p}$. The image of
$\mathcal E_i$ is $w^{-1/2}$ times the fixed subspace of functions of
zero Haar mean in link $i$. This follows by multiplying the conditional
mean equation by its denominator. The same description holds for the
intersection for $i,j$. Multiplication by $w^{-1/2}$ is norm continuous
in the parameters at fixed box, with bounded inverse. For its restriction
$V$ to any of these fixed subspaces the image projection is
$V(V^*V)^{-1}V^*$. Hence all the block projections vary continuously.
Use the ambient finite direct sum extending the maps by zero on the
unused coordinates. Bounded continuous functions approximating the
interval indicator pointwise then give measurable projected norms.
The physical vector is continuous by the fixed-box uniform convergence.

For the four rows at fixed $\beta,k$ take, for sufficiently large $N$,

$$
s_*=228\log N/N .
$$

Then $n\ge N/4-2$ in every row. The high component of the bound on
$b(\infty)$ is at most
$42H x^2\eta_n/s_*=O_{\beta,k}(N^{-2}/\log N)$ uniformly on the square.
The power follows from $2ns_*/19\ge(6-48/N)\log N$.
It suffices for the grouped comparison that the weighted seam integrals
of $\sqrt{J_g}\Lambda_{s_*}$ fit strictly below the bar along a common
unbounded set of sides. For instance $\int\Lambda_{s_*}^2=o(N^{-3})$
in each row would suffice. This is a low singular **mass of one
solution** test. A gap above $s_*$ in the full direct sum is unnecessary.

## 5. The seam square and the cost of failed tests

Let $\Omega=[0,1]^2$ with ordinary area and $V_f=\pi(F^2)$,
$V_g=\pi(G^2)$. Differentiate the normalized integrals at fixed side.
The observables are bounded continuous, and
$\partial_\tau\pi f=V_f$, $\partial_u\pi g=V_g$.
Subtracting the midpoint of the potential range bounds each raw test
by $3Hx$. Thus

$$
\int_0^1 V_f(\tau,u)\,d\tau\le6Hx,\qquad
\int_0^1 V_g(\tau,u)\,du\le6Hx. \tag{10}
$$

These are estimates of the actual interacting variances. In particular
$\int_\Omega\sqrt{V_fV_g}\le6Hx$, saving one power of the seam area
compared with the product of the raw suprema.

For any Borel region $E$ of area $m_E$, including any set on which a
proposed test fails, there are two different costs.

* The grouped integral obeys

$$
\int_E b(\infty)
\le\sqrt{42H x^2 m_E}
      \left(\int_E\|X\|^2\right)^{1/2}
\le\sqrt{252 H^2 x^3 m_E\,\frac{1+\rho}{1-\rho}} . \tag{11}
$$

Indeed $\|X\|^2=2\langle Z,F\rangle-V_f
\le(1+\rho)V_f/(1-\rho)$ by the centered inverse bound.
This price can be exponentially poor in volume. Small area alone
does not control the middle return energy.

* The integrated absolute signed scalar on $E$ obeys

$$
\int_E|\langle F,G\rangle|
\le\min\big(9H^2 x^2 m_E,\,
           6Hx\sqrt{|\operatorname{pr}_\tau E|\,|\operatorname{pr}_u E|}\big).
\tag{12}
$$

Use the raw variance bounds for the first estimate, then Cauchy–Schwarz
and (10) for the second, using outer lengths if needed. The second
estimate also holds with $\langle F,G\rangle$ replaced by
$\langle C F,G\rangle$ for any measurable family of $L^2(\pi)$
contractions $C$. This scalar estimate cannot replace (11) in the
nonnegative grouped premise.

### At large coupling the whole-space row failure can fill the square

For the level-zero fundamental SU(2) potential this can be decided
without extrapolating from the two weakened seams. Put
$m=\lfloor L/2\rfloor$ and take the time slices $1,\ldots,m-2$
in a single period. Keep all spatial links on these $a=m-2$ slices
and all temporal links connecting successive retained slices.
Every retained link has **all six incident faces at full strength**.
The first spatial slice meets time origins $0,1$, and the last meets
$m-3,m-2$. The weakened time origins are $m-1,L-1$.
Every interior spatial link has eighteen neighbors in the retained
graph, each endpoint spatial link has fifteen, and every retained
temporal link has eighteen. This gives average degree

$$
\bar d=18-\frac{18}{4a-1}
$$

for $a\ge2$, because each of the two endpoint slices loses three
neighbors per spatial link, and there are $4a-1$ retained links per
spatial site.

By the [two-link exterior construction](SpatialPropagationOfTheSignedWilsonSweepReturns4D.md#L456)
and its [positive-measure test](SpatialPropagationOfTheSignedWilsonSweepReturns4D.md#L504),
each retained adjacent ordered pair needs coefficient at least
$m(\beta)=M'(2\beta)/M(2\beta)$, where $M$ is the exponential moment
of one coordinate of a uniform unit quaternion. The proof only uses
the faces incident to these two links, so arbitrary weakening elsewhere
leaves the lower bound intact. This holds for the all-observable test
even on continuous gauge-invariant functions. The scalar $m(\beta)$
is increasing by differentiation. At $\beta\ge14/125$,

$$
18m(\beta)\ge 3912804/3906250 .
$$

For $L\ge304$, $a\ge150$ and
$(3912804/3906250)(1-1/599)>1$. The nonnegative coefficient matrix
dominates this scalar $m(\beta)$ times the adjacency matrix of the
retained graph. That symmetric matrix has top eigenvalue at least
$\bar d$ by the constant test vector. Diagonal reweighting preserves
the eigenvalue, and the maximum row sum dominates it. Therefore
**no choice of positive link weights gives the whole-space reset
test a strict row bound below one at any seam pair in this regime**.

This statement concerns the uncompressed single-update coefficients.
The cyclic products in (2) contain additional projections and retain
their signs. The argument proves neither singularity of $\mathcal H$
nor failure of a cut-orbit bound. It does show that a proof which
discards the region where the whole-space row test fails would discard
the entire square for these boxes.

## 6. Matching root 2878 with the correct four coefficients

Use the [potential and setting](Aperanton/ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D.lean#L101)
at the specified level, with $y=\beta$ at level zero and $y=1$ at
positive levels. The potential still depends on $\beta$. Here $x_C,x_F$
denote the resulting two half oscillations including the settings.

| Row | Level | Period | $H/N^3$ | Signed $a_i$ | Grouped magnitude |
|---|---:|---:|---:|---:|---:|
| Coarse half | $k+1$ | $N$ | 8 | $+2$ | 2 |
| Coarse full | $k+1$ | $N$ | 16 | $-1$ | 1 |
| Fine half | $k$ | $2N$ | 64 | $-2$ | 2 |
| Fine full | $k$ | $2N$ | 128 | $+1$ | 1 |

The four laws are distinct, with common parameters. The
[seam derivatives and endpoints](Aperanton/SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D.lean#L379)
give by two integrations, first in $u$ and then in $\tau$,

$$
\mathrm{weightedMove}
=\int_\Omega\sum_i a_i\langle F_i,G_i\rangle_{\pi_i}.
\tag{13}
$$

Indeed the seam slope at $u=0$ is zero, and the primitive at $\tau=0$
is zero and at $\tau=1$ is the level defect. Subtract the two levels
using [the move identity](Aperanton/WeightedMoveCurvatureOnEverySideAtTheEndOfTheWilsonHierarchy4D.lean#L94).
Bounded continuous normalized integrals give the needed continuity.
Thus any signed estimate on (13) can enter the
[signed descent](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L463)
directly. It need not bound the grouped sum.

For the [grouped descent](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L490)
one may instead bound $I_N=\int_\Omega\sum_i |a_i| b_i(\infty)$.
At a fixed side each finite sum is continuous by induction through
the normalized conditional integrals. The uniform convergence (6)
makes its limit continuous. Add any positive slack to that limit and
clamp the two parameters to the unit interval outside the square.
This supplies a continuous majorant for all sufficiently late common
$R$, including the cofinal quantifier. Conversely every such cofinal
majorant dominates the limit. This proves the
[infimum formula](SpatialPropagationOfTheSignedWilsonSweepReturns4D.md#L1032).

For example, let $E_i$ be the part of the square without a certified
weighted lower bound (4) for row $i$. Write $m_i=|E_i|$. A sufficient
integral budget, using measurable choices on the complement, is

$$
\sum_i |a_i|\left[
42 H_i x_i^2\int_{\Omega\setminus E_i}
       \frac{e^{-\mu_i h_i}}{\sigma_i-\delta_i}
+\sqrt{42H_i x_i^2 m_i\int_{E_i}\|X_i\|^2}
\right] . \tag{14}
$$

This is an upper bound on $I_N$. The second term can be replaced by
the integral of $\sqrt{J_{g_i}}$ times the square root in (9) on $E_i$.
If $E_i$ is the whole square, the first integral contributes zero and
the second term must carry the full cost. Small $J_{g_i}$ can always
be retained in place of the area upper bound. No inverse variance
enters.

For each fixed coupling and each required level, a liminf of this
grouped budget strictly below $31/200$ gives a common $\ell<31/200$
and cofinally many sides by reserving some slack. The order is level
and coupling, then a side beyond any requested lower bound, then the
continuous majorant, then every interior seam pair and cofinally many
common horizons. A uniform pointwise $3/20$ instead suffices for
[root 2872](Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean#L201).
For the [single-side result](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L380)
add the level $k+1$ defect at that side before comparing strictly with
$31/200$. All these applications retain the group and potential
hypotheses in the corresponding theorems.

## 7. A finite-time signed test on the whole seam square

Here is an alternative for (13) that needs no hypothesis on
$\mathcal H$. We work on even $N$, a cofinal set of sides. It is
important to distinguish the following auxiliary projections from the
original list. Only the signed limiting scalar is being computed here.
No comparison of individual ordered returns with a different history
is made.

**Two exact layer projections.** Put all links with the same time of
origin in one slice. A face uses either one slice or two consecutive
slices. Given the odd slices, the even slices are therefore independent
under the actual Gibbs law. Interchanging the parities gives the
other conditional independence. This includes the wraparound because
both $qL$ and $L$ are even. The seam multipliers change no incidence.

Let $P_{\rm e}$ average every even slice conditional on the odd ones,
and $P_{\rm o}$ average the odd slices conditional on the even ones.
They are orthogonal projections for the same $\pi$. Set
$K=P_{\rm e}P_{\rm o}P_{\rm e}$. It is a positive self-adjoint
contraction, since $K=(P_{\rm o}P_{\rm e})^*(P_{\rm o}P_{\rm e})$.
Its fixed vectors are constants, by equality in the two orthogonal
contractions and product equivalence. No uniform gap is needed.

A layer on a function of a set of times can be restricted to the
updated times in that set. Conditional factorization makes the other
integrals equal to one. Equivalently one averages just those times
given all other times. Its support expands by at most one time step
in either direction. As long as the incoming support avoids the middle
times, this restricted conditional projection fixes $G$, so it preserves
the pairing with $G$ exactly. Centering introduces only constants.
The cut and middle time supports have cyclic distance at least $h$.

Since $K^j$ uses $2j+1$ layers after adjacent equal projections collapse,
for every $0\le j\le d=\lfloor(h-1)/2\rfloor$ we have
$\langle K^jF,G\rangle=\langle F,G\rangle$. For $j=0$ this is the identity.
Thus for **every** polynomial $p_d$ of degree at most $d$,
$\langle p_d(K)F,G\rangle=p_d(1)\langle F,G\rangle$.

**Longer times by a bounded polynomial.** Let $n\ge1$. For $z\in[0,1]$
write $2z-1=\cos\theta$. With $S_{2n}$ the sum of $2n$ independent
fair signs, an auxiliary scalar expansion gives

$$
z^n=\cos^{2n}(\theta/2)
=\mathbb E\left[T_{|S_{2n}|/2}(2z-1)\right].
$$

This follows by multiplying the characteristic functions of the signs.
Keep only $|S_{2n}|\le 2d$ in this expectation to get $p_d(z)$.
Since the summands have absolute value at most one,
$\sup_{[0,1]}|z^n-p_d(z)|\le t$ and $|1-p_d(1)|=t$ where
$t=\Pr(|S_{2n}|\ge2(d+1))\le2\exp(-(d+1)^2/n)$.
For the tail use $\cosh v\le e^{v^2/2}$ by series, multiply $2n$
copies and optimize the exponential bound at $v=(d+1)/n$.
This calculation introduces no randomness into the Wilson history.
By the polynomial identity and the contraction functional calculus,

$$
|\langle K^n F,G\rangle-\langle F,G\rangle|
\le4e^{-(d+1)^2/n}\sqrt{V_fV_g}.
$$

Now (10) gives an integrated error of at most
$24Hx\,e^{-(d+1)^2/n}$ on the full seam square. The same bound holds
on any measurable subset. No region of weak contraction is removed.

**One common auxiliary time.** Set
$d_N=\lfloor(\lfloor N/2\rfloor-2)/2\rfloor$ and
$n_N=\lfloor(d_N+1)^2/(5\log N)\rfloor$ when this is at least one.
All four rows have $d\ge d_N$. Write

$$
B_N=\int_\Omega\sum_i a_i
       \langle K_i^{n_N} F_i,G_i\rangle_{\pi_i}.
$$

The signs stay inside the integral. By (13),

$$
\boxed{|\mathrm{weightedMove}-B_N|
\le 24(32x_C+256x_F)N^{-2}.} \tag{15}
$$

This uses $H/N^3=8,16,64,128$ and the absolute coefficients only for
the error. At fixed coupling and level $x_C,x_F$ are fixed, so the
error vanishes along the even sides. A lower bound on $B_N$ above
$-31/200$ by fixed positive slack along a cofinal subsequence suffices
for the signed step. In particular [failure of coldness](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L530)
for fundamental SU(2) would force some fixed level with
$\limsup_{N\to\infty,\ 2\mid N} B_N\le-31/200$.
The original finite signed sums differ from $B_N$ by at most the
right side of (15) plus $\sum_i |a_i|6H_i x_i\rho_i^R$ by (6) and
(10). The original $R$ is a free common late horizon. It is not
identified with $n_N$.

**An orbit-only sufficient condition.** Define
$D_f(n)=\int_\Omega\langle K^n F,F\rangle$ and
$D_g(n)=\int_\Omega\langle K^n G,G\rangle$ in each row.
Positivity followed by Cauchy–Schwarz gives
$|B_N|\le\sum_i |a_i|\sqrt{D_{f_i}(n_N)D_{g_i}(n_N)}$.
Only the autocorrelations at the one designated time are needed.
For example, if for some $s>3/2$ these two numbers are each bounded
by $C_{\beta,k}H(1+n_N)^{-s}$ in each row along common arbitrarily
large even sides, then the right side is
$O_{\beta,k}(N^{3-2s}(\log N)^s)=o(1)$.
This is an averaged condition on two specified functions. It requires
no estimate for all observables or for every time. The signed test
on $B_N$ can succeed with much larger individual autocorrelations.

The remaining all-coupling question is to control the adverse signed
part in (15), or the low singular contribution in (9) if using the
grouped route. The finite-volume estimates here do not supply those
uniform inputs. On a varying schedule all $x_i$, times and decay costs
must be evaluated at the actual settings and sides.

## 8. Reproducible checks

The three-sign example in §2 can be checked with integer arithmetic
by scaling the probability by 32 and all displayed functions by 20.
For each of the eight triples use weight
$(2+\xi_1\xi_2)(2+\xi_2\xi_3)$ and take the weighted mean over
each indicated sign in turn. The eight exact checks, including the
nonzero distant term, the endpoint and $T^2 F=0$, passed.

A separate numerical order check used a ten-sign periodic chain
with weight proportional to

$$
\exp\left(\sum_{i=0}^9
  \big((0.46+0.01i)\xi_i\xi_{i+1}+0.08\cos(i)\xi_i\big)\right)
$$

where the summation includes both terms at each $i$ and indices wrap.
Take the centered signs at 0 and 5. Enumerate all 1024 assignments.
Compute each $P_j$ by the weighted mean over the two values at $j$.
At each frozen exterior of a binary pair, project out the common
residual by weighted projection onto the one vector
$\xi_i\xi_j/\pi(\xi)$ on those four assignments. This gives $B_{ij}$
on the residual at $i$ since multiplying by the density turns both
zero-mean equations into unweighted zero sums.

Through rounds one to five, the direct-sum norm error in (3) was below
$7\cdot10^{-16}$ for each of the orders $0123456789$, $3574129086$
and $9876543210$. In the first round dropping the endpoint gave errors
above $0.27$ in all three, while reversing each intervening list gave
errors above $0.006$. For the auxiliary even-odd-even update, the scalar
difference from the original pairing was below $4\cdot10^{-17}$ for
powers one and two and above $0.010$ at power three. This last control
shows why the polynomial degree cutoff matters. These are checks of
algebra and order on finite models.

The spatial count in §5 was checked by enumerating one spatial origin
at every retained time and direction for $L=304,305,320,1024$.
Each of the six faces at a retained link was checked against both seam
origins, and the other three edges were counted when retained. The
integer comparison at the first side is
$3912804\cdot598=2339856792>2339843750=3906250\cdot599$.
The finite checks do not estimate an infinite-volume Wilson singular
value or certify the coupling-dependent decay of the signed response.
