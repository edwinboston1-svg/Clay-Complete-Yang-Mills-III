# Spatial propagation of signed returns in the Wilson seam series

Paper proof for III, checked against the definitions at 55460a0da3d3.
The estimates on this page are mathematical arguments. The linked Lean results
give the definitions, grouping, finite-box limit and final implication.

There are two ways to estimate the same middle energy. First, the best
single-update coefficients on a whole space of observables can be computed
as angles. On fundamental SU(2) a family of exterior fields forces their
row test to fail even on the gauge-invariant space. Second, finite propagation
of the actual cut holds without any smallness condition on those angles.
A separate time estimate on that one observable suffices for the late
common horizons. A stationary version below uses a spatial estimate on a
single solution of the sweep equation.

## 1. The quantity in root 2872

Use [the two seams and their density](Aperanton/CutSlabHeatBathCrossover4D.lean#L2291)
and [the two derivatives](Aperanton/SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D.lean#L251).
Fix the box, potential $s$, setting $y$, and $\tau,u\in[0,1]$ for the entire history.
With $q=1,2$ for half and full, the time length is $qL$, each spatial
length is $2L$, $L\ge6$, $H=q(2L)^3$, and $p=4LH$ is the number of links.
Use the real Hilbert space of the probability law

$$
d\pi=Z_\pi^{-1}\exp\!\left(y\sum_a c_a s(U_a)\right)d{\rm Haar}^{\otimes p},
\qquad c_a=\begin{cases}
\tau & a\text{ on the cut},\\
u & a\text{ in the middle},\\
1 & \text{otherwise}.
\end{cases}
$$

Here $a$ runs over plaquettes, $U_a$ is the holonomy and $K=\sup |s|$.
A constant shift of $s$ is harmless. Set

$$
f=y\sum_{\rm cut}s(U_a),\quad F=f-\pi f,\quad
g=y\sum_{\rm middle}s(U_a),\quad V=\|F\|^2.
$$

Each test is a sum with the full factor $y$. There is no remaining
seam multiplier in either derivative. The earlier one-parameter move
tilt has a different density.

Let $P_i$ be [conditional integration of link $i$](Aperanton/DobrushinMeasure.lean#L228)
under $\pi$, $D_i=I-P_i$. They are complementary orthogonal projections.
Relabel the [complete list](Aperanton/Dobrushin.lean#L631) in its actual order.
The [recursion](Aperanton/DobrushinMeasure.lean#L655) applies $P_1$ first,
so $T=P_p\cdots P_1$. At each visit let $v$ be the current function,
$x_{ti}=D_i v$ the removed vector in round $t$ and $v\gets P_i v=v-x_{ti}$.
Start at $F$. Centering changes no removed vector. Everything is computed
in the same probability space, including repeated visits.

Let $S,B$ be the links of the cut and middle plaquettes, respectively.
The [collected function and charge](Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean#L43)
and [box bound](Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean#L157)
are precisely

$$
X_i(R)=\sum_{t=1}^R x_{ti},\quad Q_B(R)=\sum_{i\in B}\|X_i(R)\|^2,\quad
J=\sum_{i\in B}\|D_i g\|^2,\qquad b(R)=\sqrt{J Q_B(R)}.
$$

The signed pairing is $\sum_{i\in B}\langle X_i(R),D_i g\rangle
=\langle F-T^R F,g\rangle$. This follows by telescoping and $D_i g=0$
off $B$. Every visit has coefficient one before the square. The static
test is charged once per link. There is no reversal or adjoint on the
cut history. No claim here uses a schedule selected by looking at the
sampled field. In general that selection changes the projection calculation.

Join distinct links in a graph if they share a plaquette. Its degree is
at most $\Delta=18$ by [incidence counting](Aperanton/OneLinkDobrushinColdWindow4D.lean#L259).
For nonneighbors the conditional two-link law given all the other links
factors, so $P_i P_j=P_j P_i$. Write $d_i$ for distance to $S$.
The cut starts at time $L-1$ modulo $L$, the middle at $\lfloor L/2\rfloor-1$.
A plaquette changes starting time by at most one. Thus

$$
d_i\ge h=\lfloor L/2\rfloor-1\quad(i\in B),\qquad
|B|=7H,\quad V\le9H^2 y^2 K^2,\quad J\le42H y^2 K^2.
$$

There are $3H$ faces per seam. The $H$ temporal links enter six middle
faces apiece and the $6H$ spatial links enter one apiece. A conditional
standard deviation is at most half the range. These counts give $36H+6H$
in $J$ and also $\|D_iF\|\le6|y|K$. Both zero-variance cases are included.

## 2. Exact residual coefficients and the ordered-influence test

The shared diagnostic `DOCS/ORDERED_INFLUENCE_RESOLVENT_2026-12-27_SKYDIVE.txt`
uses $z_e(v)=w_e\|D_e v\|$ with fixed positive weights. For nonnegative
$a_{ej}$ with zero diagonal suppose that at each actual update $j$,

$$
z_e(P_jv)\le z_e(v)+a_{ej}z_j(v)\quad(e\ne j).
$$

Let $S_e^*$ be the total pre-update $z_e$ spent at visits to $e$.
The own coordinate resets to zero, so summation over any finite list gives

$$
S_e^*+z_e(v_{\rm end})\le z_e(F)+\sum_j a_{ej}S_j^*.
$$

Consequently $c=\max_e\sum_j a_{ej}<1$ suffices for
$\|X_e\|\le A/((1-c)w_e)$ where $A=\max_e z_e(F)$.
This sharpens the prefix argument with $c<1/2$. More generally one has
$S^*\le (I-a)^{-1}z(F)$ whenever the nonnegative matrix has spectral
radius less than one, by iterating the inequality. The matrix prefix
comparison in the diagnostic is also valid because nonnegative matrices
preserve componentwise order. For the two-line test in order $2,1$ the
best unit coefficients are both $\cos\theta$, and the displayed product
has eigenvalues $0,\cos^2\theta$. The reset balance applies for every
fixed $0<\theta<\pi/2$. Its constant diverges at zero angle.

### The optimal coefficient on the entire space

For $e\ne j$, put $A_0=P_e$, $B_0=P_j$, and let $C$ be the projection
onto their common range. It is conditioning on all links except $e,j$.
Indeed $\pi$ is equivalent to product Haar with bounded density and bounded
inverse density, and the intersection consists of functions ignoring
both links, as follows by Fubini for the product measure. Put

$$
\alpha_{ej}=\|(A_0-C)(B_0-C)\|.
$$

The least coefficient multiplying $\|D_jv\|$ in
$\|D_eP_jv\|\le\|D_e v\|+\alpha_{ej}\|D_jv\|$ for every $v$
is exactly this number if $\alpha_{ej}<1$. The same proof applies
on the closed gauge-invariant subspace with the norm restricted to it.
The gauge action preserves $\pi$ and the complement of each link as a
coordinate sigma algebra, so it commutes with the conditional projections.

For the upper bound take $b=(B_0-C)v$, $a=A_0 b$, and
$z=(I-A_0)b=D_eP_jv$. When $b\ne0$,

$$
\|D_j z\|^2=\|a\|^2-\|B_0a\|^2
\le \|a\|^2-\|a\|^4/\|b\|^2\le\alpha_{ej}^2\|z\|^2 .
$$

Here $\langle B_0a,b\rangle=\|a\|^2$ and $\|a\|\le\alpha_{ej}\|b\|$.
Use $\|z\|^2=\langle z,D_ev\rangle-\langle D_jz,D_jv\rangle$.
The zero cases follow directly.

For sharpness, on the range of $A_0-C$ set $M=A_0 B_0 A_0$.
Then $0\le M\le\alpha_{ej}^2 I$ and $\|M\|=\alpha_{ej}^2$.
For unit $v$ there, write $m=\langle v,Mv\rangle$. The squared
ratio when $D_ev=0$ is

$$
\frac{\|D_eP_jv\|^2}{\|D_jv\|^2}
=\frac{m-\|Mv\|^2}{1-m}
\ge\frac{(1-\alpha_{ej}^2)m}{1-m}.
$$

Take $m$ approaching $\alpha_{ej}^2$. If the angle coefficient is
zero, zero already works. With weights the least coefficient is
$(w_e/w_j)\alpha_{ej}$.

There is a second exact expression for the same optimal constant.
Write $A=I-A_0$, $Q=B_0$, $\mathcal S=\overline{{\rm ran}(AQ)}$ and
$\Pi$ for projection onto $\mathcal S$. Then it is
$\|\Pi A(I-Q)\|$. For $x=Qv$, $y'=(I-Q)v$, projecting $Av$ gives
$\|Ax\|\le\|Av\|+\|\Pi A y'\|$. Conversely hold $y'\in\ker Q$ fixed,
put $d=\Pi A y'$ and choose $x_t\in{\rm ran}\,Q$ with
$\|Ax_t+t d\|<1/t$. If $d\ne0$, orthogonality of $Ay'-d$ to $d$ gives

$$
\lim_{t\to\infty}\big(\|Ax_t\|-\|Ax_t+Ay'\|\big)=\|d\|.
$$

Indeed the two norms differ from $t\|d\|$ and
$\sqrt{(t-1)^2\|d\|^2+\|Ay'-d\|^2}$ by at most $1/t$ each.
This proves sharpness, including the trivial zero case by nonnegativity.
Both expressions compute the least coefficient, so agree here.
For the invariant version take the range, closure, projection and norm
inside that subspace. The variance comparison below gives an upper
bound on the optimum, with no assertion of equality to that upper bound.

### Uniform upper estimate from the Wilson density

Condition on all other links. Absorb the terms involving only one of
the two links into a product probability $\nu$. The remaining factor
is $\exp U$ with $|U|\le a=|y|K\sum_{p'\ni e,j}c_{p'}$.
For any real function its two-link conditional variance lies between
$e^{-a}/\nu(e^U)$ and $e^a/\nu(e^U)$ times the variance under $\nu$,
by minimizing the squared distance to constants. For a function of each
link separately, normalized to have conditional variance one each, the
sum and difference have equal variance under $\nu$. The ratio of their
conditional variances, in either order, is at most $e^{2a}$. Hence
their absolute conditional correlation is at most $\tanh a$.

Subtract the common conditional means and integrate this inequality by
Cauchy–Schwarz over the exterior. It bounds the inner products of unit
vectors in the ranges of $A_0-C,B_0-C$, proving

$$
\alpha_{ej}\le\tanh\!\left(|y|K\sum_{p'\ni e,j}c_{p'}\right)<1 .
$$

This is zero off the graph. With $w_e=\exp(\lambda d_e)$, $\lambda>0$,
we may take $c\le18e^\lambda\tanh(|y|K)$ by subadditivity of $\tanh$
on nonnegative inputs. Since $D_e F=0$ off the cut, $A\le6|y|K$.
Whenever this row estimate is strictly below one it gives, on the
actual law uniformly in the seams and in every horizon,

$$
b(R)\le \sqrt{7HJ}\ \frac{6|y|K\,e^{-\lambda h}}
 {1-18e^\lambda\tanh(|y|K)}.
$$

For comparison, if the coefficient is sought only along the original
cut orbit, the least entry is the supremum over the pre-update functions
$v$ at that $j$ of

$$
\frac{w_e}{w_j}
\frac{(\|D_eP_j v\|-\|D_ev\|)_+}{\|D_jv\|}.
$$

Use zero when the denominator vanishes, as then $P_jv=v$. This supremum
can be strictly smaller than the whole-space coefficient. A single list
of comparison constants for all seam parameters would require taking
the supremum over them too. Separate matrices with a uniform row margin
also suffice.

**Check via the two true marginals.** If the two-link interaction
has oscillation at most $D$, shift it to $0\le U\le D$ and put
$k=e^U$. With $\nu=\nu_X\otimes\nu_Y$ as before, the exact density
ratio to the product of the *true* marginals is

$$
\frac{k(X,Y)\,\nu k}{(\int k(X,y)d\nu_Y(y))(\int k(x,Y)d\nu_X(x))}
\ge e^{-2D}=\epsilon.
$$

The quotient has both marginal integrals one against those true
marginals. If $\epsilon<1$, subtract $\epsilon$ and divide by
$1-\epsilon$ to get a nonnegative kernel with the same property.
Jensen then bounds the original conditional map on centered functions
by $1-\epsilon$ in $L^2$. When $\epsilon=1$ the law is a product and
the centered map vanishes. One can take $D=2a$ above, bounded by
$2|y|K$ for the unique shared face, independently of the exterior and
the seam parameters. This gives the more conservative
$1-e^{-4a}$ versus $\tanh a$. At level zero $D\le4\beta$, giving
$18(1-e^{-8\beta})<1$ when $\beta<\log(18/17)/8$.

The two-projection check gives the same passage to residual norms.
With $P=P_e$, $Q=P_j$ and $B'=QPQ$ on the range of $Q$, the common
range is the exterior as above, where $B'=I$. On its orthogonal
complement in that range $0\le B'\le\rho^2 I$ for any valid upper
bound $\rho$ on the conditional correlation, uniform over the exterior.
Therefore $B'-(B')^2\le\rho^2(I-B')$, including the common space.
For $q'\in{\rm ran}\,Q$ the two quadratic forms before multiplication
by $\rho^2$ are exactly $\|(I-Q)(I-P)q'\|^2$ and $\|(I-P)q'\|^2$.
By closure and the adjoint of the projection formula this gives the
same coefficient bound on either reducing space. The adjusted product
measure used for SU(2) below is different from the product of the true
marginals. Its normalization is accounted for separately.

### Range-one propagation and the exact area cost

For unit weights take the nonnegative coefficient matrix $C$ supported
on the graph, with row sums bounded by $c<1$. The source $z(F)$
vanishes off $S$ since the cut is a function of those links alone.
Consequently $(C^n z(F))_i=0$ for $n<d_i$ and is at most
$c^n A$ otherwise, $A=\max_i\|D_iF\|$. This proves the range-one
version of the path test by summing the powers. The same support property
holds for the orbit coefficient in §2, since when $e,j$ share no plaquette,
$\|D_eP_jv\|=\|P_jD_ev\|\le\|D_ev\|$. For range $r_0>0$
replace $d_i$ in the exponent by $\lceil d_i/r_0\rceil$.
In the actual range-one case, for every finite horizon,

$$
\begin{aligned}
\|X_i(R)\| &\le A\,c^{d_i}/(1-c),\\
Q_B(R)&\le 7H A^2 c^{2h}/(1-c)^2,\\
b(R)&\le\sqrt{7HJ}\,A\, c^h/(1-c)
     \le42\sqrt6\, H (|y|K)^2 c^h/(1-c).
\end{aligned} \tag{P}
$$

When $c=0$, use the identity matrix for the zeroth power and zero for
all positive powers. This improves the exponentially weighted estimate
without paying a margin in the exponent. One uniform choice is
$c=18\tanh(|y|K)$, with the strict requirement
$|y|K<\operatorname{arctanh}(1/18)=\tfrac12\log(19/17)$.
Here and below $K=(\sup s-\inf s)/2$ after subtracting the midpoint
of the range, which changes only the normalization and the constant
parts of the two tests. For the fundamental character $K=2$, giving
$\beta<\tfrac14\log(19/17)$ by this elementary test at level zero.
The next estimate improves this for SU(2).

**Logarithmic distance check.** Fix a uniform $0<c_*\!<1$,
$\mu_*=\log(1/c_*)$ and bounded $A$ with $c\le c_*$, range one.
The actual $Q_B$ in (P) is bounded by
$7q(2L)^3 A^2 e^{-2\mu_* h}/(1-c_*)^2$. Counting all links would
give order $L^4$ and require $(7+\eta)\log L/(2\mu_*)$ for the same
power target. Here the sufficient distance for $Q_B=O(L^{-3-\eta})$ is

$$
h\ge\frac{(6+\eta)\log L}{2\mu_*},\qquad \eta>0 .
$$

The actual $h$ grows linearly. With bounded $|y|K$, $J=O(L^3)$
and $b(R)=O(L^{-\eta/2})$ at every horizon. For variable $c$ and
positive $A$ the same power target requires tracking the prefactor
$A^2/(1-c)^2$ in this estimate. For example
$2h\log(1/c)-6\log L-2\log A+2\log(1-c)\to+\infty$ suffices for
$Q_B=o(L^{-3})$. A varying $J$ must still be included in $b(R)$.

### Stronger two-link estimate for fundamental SU(2)

For the fundamental character at $0\le\beta\le19/200$, a uniform
level-zero row bound is

$$
c\ \le\ 18\left(\frac{19}{400}+\frac1{132}+\frac1{132^2}\right)
<\frac{993}{1000}. \tag{W}
$$

Here is an $L^2$ calculation retaining the normalization.

On the unit sphere in $\mathbb R^4$ write $L(b)=\log\int e^{b\cdot X}d\sigma(X)$
for uniform probability $\sigma$. The tilted mean is $\nabla L$ and
the covariance matrix is $\nabla^2 L$. We need

$$
0\le\nabla^2 L(b)\le I/4 .
$$

To see this, the first coordinate has density proportional to
$\sqrt{1-z^2}$ on $[-1,1]$ by spherical coordinates. Integrating
the derivative of $z^{2k-1}(1-z^2)^{3/2}$ gives the even-moment
ratio $(2k-1)/(2k+2)$ for $k\ge1$. Thus at radius $r$ the partition
function is $M(r)=\sum_{k\ge0} r^{2k}/(4^k k!(k+1)!)$.
The transverse eigenvalue $M'(r)/(rM(r))$ is the average of
$1/(2k+4)$ under these normalized summands. It decreases with $r$,
since its derivative for $r>0$ is $2/r$ times the covariance of
$k$ with the decreasing sequence $1/(2k+4)$, nonpositive by pairing
independent copies. Its value at zero is $1/4$. The radial eigenvalue
is $(r\,M'(r)/(rM(r)))'$, at most the transverse eigenvalue by
the same monotonicity. Positivity follows from the covariance formula. In particular
$\|\nabla L(b)\|\le |b|/4$ and under any linear tilt the centered
exponential moment in direction $d$ is at most $\exp(|d|^2/8)$ by
Taylor's formula with the Hessian bound.

At a fixed exterior the two adjacent unit quaternions can be written,
after an orthogonal change, with density proportional to

$$
\exp(a\cdot X+b\cdot Y+\lambda X\cdot Y),\qquad
|a|,|b|\le10\beta,\quad 0\le\lambda\le2\beta .
$$

Indeed there is one common face and five other faces for each link.
The character of a product is twice a Euclidean pairing after multiplying
by fixed unit quaternions and possibly inverting a variable. The
[formula for two factors](Aperanton/BilinearCurvatureOfSU2AsTheDotProductOfThePauliReadingsOfItsTwoPlaquettes4D.lean#L100)
fixes the factor two. Haar is spherical probability by invariance.
These bounds hold for every exterior and all $\tau,u\in[0,1]$.

Use adjusted independent tilts $a+\lambda n,b+\lambda m$ with means
$m,n$ respectively. These exist by iterating the simultaneous mean
map on the two closed unit balls. It contracts the maximum distance
by at most $\lambda/4<1$, so the successive differences form a
geometric bound and the limit is fixed. Both means have norm at most
$3\beta$. Call the resulting product probability $\nu$.
The actual two-link law is $D\,d\nu/Z_0$ where

$$
D=\exp\big(\lambda (X-m)\cdot(Y-n)\big)=1+U+R,\quad
U=\lambda (X-m)\cdot(Y-n),\quad R\ge0,\quad Z_0=\nu D.
$$

Both one-variable integrals of $U$ vanish. The two one-variable
integrals of $R$ are each bounded by

$$
\eta=\exp\!\left((2\beta)^2(1+3\beta)^2/8\right)-1
\le 1/132
$$

by the centered exponential moment just proved. The exponent at
$19/200$ is below $1/133$, and $e^x\le1/(1-x)$ there.
In particular $Z_0\ge1$, and the two true marginal densities relative
to the adjusted factors are at least $1/Z_0$.

Take real functions $\phi(X),\psi(Y)$ centered separately in $\nu$
and of unit norm in $\nu$. This centering and scaling preserves absolute
correlation in the true law. Then
$|\nu(U\phi\psi)|\le\lambda/4$ because both vectors
$\nu((X-m)\phi)$ and $\nu((Y-n)\psi)$ have norm at most $1/2$.
For example, pairing the first with any unit direction costs at most
the standard deviation in that direction by Cauchy–Schwarz.
Also $|\nu(R\phi\psi)|\le\eta$ by Cauchy–Schwarz with weight $R$,
and $|\nu(D\phi)|,|\nu(D\psi)|\le\eta$. Therefore the absolute
true covariance is at most $(\lambda/4+\eta)/Z_0+\eta^2/Z_0^2$.
Each true variance is at least $1/Z_0$ by minimizing over constants.
The absolute correlation is bounded by $\lambda/4+\eta+\eta^2$.
Integration over the exterior gives (W) by the angle argument.
Constant functions cause no exceptional case.

### The same window at every subsequent level

Write $x_j$ for $|y_j|$ times the half oscillation of the level potential.
The [level recursion](Aperanton/ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D.lean#L118)
and [fourfold convolution](Aperanton/FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D.lean#L963)
give the next potential up to constants by taking the log of the
fourfold convolution of $w=e^{4y_j s_j}/\int e^{4y_j s_j}$ under Haar.
Let $v=\int(w-1)^2$. The convolution of two copies of $w-1$ is
bounded by $v$ in absolute value by Cauchy–Schwarz and Haar invariance.
The fourfold convolution of $w$ is one plus the fourfold convolution
of $w-1$, so it differs from one by at most $v^2$.
When $v^2<1$ this yields $x_{j+1}\le\operatorname{arctanh}(v^2)$.

At level zero put $p_0=4\beta$ and $z=2p_0^2\le361/1250$.
For $\chi=2X_1$, the Hessian bound and the first two terms of $M$ give

$$
1+v=\frac{M(4p_0)}{M(2p_0)^2}
\le\frac{e^z}{(1+z/4)^2}<\frac76 .
$$

The middle bound increases with $z$. At the right endpoint use
$e^z\le1+z+z^2/(2(1-z/3))$ by bounding consecutive terms of the
tail. Hence $x_1\le\operatorname{arctanh}(1/36)<1/32$.
For later levels, if $x_j\le1/32$ then, after shifting by a constant,
the unnormalized weight lies in $[a,b]=[e^{-4x_j},e^{4x_j}]$.
For its mean $m'$ the variance is at most $(b-m')(m'-a)$ by integrating
the nonnegative product of the distances to the endpoints. Dividing by
$(m')^2$ and maximizing gives $v\le(b-a)^2/(4ab)=\sinh^2(4x_j)$.
As $\sinh(1/8)<1/7$, this keeps $x_{j+1}<1/32$. This proves by induction
that all positive levels admit $c\le18\tanh(1/32)<9/16$.
Together with (W), (P) now applies simultaneously throughout this
small-coupling SU(2) hierarchy.

## 3. A Wilson obstruction to the whole-space row test

Take level zero, $s=\chi$ the fundamental SU(2) character, $y=\beta$,
$\beta\ge1/8$, and $\tau,u\ge24/25$. These include interior seam pairs.
On either torus, **every adjacent ordered pair** requires an unweighted
coefficient at least

$$
m_0=\frac{3}{50}\frac{607}{625},\qquad 18m_0=\frac{32778}{31250}>1.
$$

This holds even if the test class consists of continuous gauge-invariant
functions. It is a statement about coefficients required to work for all
such functions at an update.

**Exterior construction.** The two links $e,j$ share one face. Each
has five other faces. In each of these ten faces the edge parallel and
opposite to its selected link can be varied independently without changing
any other of the eleven faces. For parallel links, these opposite edges
are the other nearest neighbors of two adjacent sites in the transverse
lattice. The two lists are disjoint since no triangle occurs. For
perpendicular links orient both out of the common vertex, with axes $a,b$.
The opposite $a$-edges are shifted by $-b$ or by either sign of the
other two axes. The only other $j$-face in the $a,b$ plane extends
toward $-a$ and its $a$-edges meet the $a=0$ hyperplane from $a=-1$.
They differ from the selected opposite edges. Interchanging $a,b$
gives the other list. Reorienting a link just inverts its variable.
All lengths are at least six, so these local distinctions persist on the torus.

Set the other exterior links to the unit. In the unit-quaternion model
the character is twice the real part, as in the
[fundamental product formula](Aperanton/BilinearCurvatureOfSU2AsTheDotProductOfThePauliReadingsOfItsTwoPlaquettes4D.lean#L100).
Each of the five individual faces contributes twice a linear form in
the selected unit vector with freely chosen unit direction and length
$c_a$ before the factor $\beta$. Inversion and multiplication by fixed
unit quaternions are orthogonal. Five lengths in $[24/25,1]$ can have
zero vector sum. For example, group them into two pairs and a singleton.
Each pair can have resultant length one by varying its angle, and two
unit resultants can sum to the negative of the singleton. Do this for
both links. The only surviving interaction in the conditional law,
after an orthogonal change of one variable, is

$$
d\pi_{e,j}\ \propto\ \exp(2t X\cdot Y)\,d\sigma(X)d\sigma(Y),\qquad
t=\beta c_{\rm shared}\ge 3/25,
$$

where $\sigma$ is uniform on the unit three-sphere. Indeed left and
right multiplication preserve spherical measure, giving Haar measure.
The two marginals are uniform by rotation invariance. Conditional means
are $\mathbb E(Y\mid X)=m(t)X$ and $\mathbb E(X\mid Y)=m(t)Y$, where

$$
m(t)=\frac{\mathbb E[Z e^{2tZ}]}{\mathbb E[e^{2tZ}]}
$$

for one coordinate $Z$ of the uniform sphere. This increases with $t$,
since its derivative is twice the tilted variance. By symmetry and
$\mathbb E Z^2=1/4$ the numerator is at least $t/2$. The denominator
is at most $\cosh(2t)\le(1-2t^2)^{-1}$ when $2t^2<1$, using
$(2n)!\ge2^n$. Evaluating at $3/25$ gives $m(t)\ge m_0$ for all
the settings claimed.

**Positive-measure test.** Choose as $v$ half the character around any
one of the five exclusive faces of $j$. It is independent of $e$ and
gauge invariant. On the displayed fiber it is a unit linear coordinate
of $Y$ (use $X$ for $e$). Thus $D_e v=0$ and the two conditional squared
norms of $D_eP_j v,D_jv$ are respectively $m(t)^2(1-m(t)^2)/4$ and
$(1-m(t)^2)/4$. The latter is positive for every finite coupling.

For any proposed unweighted coefficient $0\le a<m(t)$ let $b$ be the
conditional mean given the exterior of
$|D_eP_jv|^2-a^2|D_jv|^2$. It is continuous, by compactness and positive
continuous denominators, and gauge invariant by change of variables.
It is positive on a nonempty open exterior set. Product Haar gives
that set positive measure, as does the strictly positive Wilson density.
Multiply $v$ by $b_+$, a function of the exterior only. It pulls through
both projections. The integrated difference for this new continuous
gauge-invariant test is $\int b_+^2 b\,d\pi>0$, and its $D_e$ residual
is still zero. Letting $a$ approach $m(t)$ from below proves the lower
bound. No mass at a single configuration, uniform lower probability of
the neighborhood, or exchange of volume and coupling limits is used.

**Weights and ordered products.** In these boxes the six incident faces
give eighteen distinct neighbors. In a row with largest $w_e$, all
$w_e/w_j\ge1$, so $c\ge18m_0$. Even the product of the specific reset
and addition comparison matrices fails to contract. Divide the residual
coordinates by their weights. Each update removes one entry and adds
at least $m_0$ times it to each of eighteen others. For nonnegative
inputs total mass increases by at least $(18m_0-1)$ times the spent entry.
A full sweep spends at least the initial mass, since each initial entry
survives until its update. Every complete product therefore multiplies
mass by at least $18m_0$, regardless of order. Iteration gives spectral
radius at least $18m_0$ for the fixed complete product.

**Interior pairs closer to the endpoint.** More generally, for every
$\beta>14/125$ take any common $\tau,u$ strictly between
$\max(24/25,(14/125)/\beta)$ and one. The exterior construction is
unchanged. Using $M(2t)\le e^{t^2/2}$ from §2 instead of the hyperbolic
cosine at $t_0=14/125$ gives

$$
18m(t)\ge18m(t_0)\ge9t_0(1-t_0^2/2)
=\frac{3912804}{3906250}>1 .
$$

Thus even one required interior pair at level zero excludes the strict
whole-space test throughout this larger range of couplings.

The exterior and test may depend on the ordered pair. This is legitimate
for a uniform coefficient required for every observable. These tests
have not been shown to occur in the single orbit of $F$. The obstruction
therefore rules out this particular whole-space comparison, leaving
orbit-specific estimates, other matrices and signed propagation open.

## 4. Unconditional finite-time localization in the interacting law

This part uses the graph commutations and orthogonality only. It works
for every finite coupling, including the entire range in §3, for every
seam pair and for any deterministic ordering of each complete round.
No locality of the complete product is presumed. A chain of updates
can traverse many graph edges in one round.

Let $\delta_{ti}=\|x_{ti}\|$, and for a positive number $r$ of rounds set

$$
E_\ell=\sum_{t=1}^r\sum_{d_i\ge\ell}\delta_{ti}^2,\qquad
m=\lceil\log_2 p\rceil,\qquad C_s=1+\Delta+4\Delta^2=1315,
$$

$$
K_r=C_s\left(\sqrt r+m\sqrt{8(\Delta+1)}\right)^2,\quad
\theta_r=\frac{K_r}{1+K_r},\qquad n_h=\lfloor h/3\rfloor .
$$

**Finite-time estimate.** For the actual cut and middle,

$$
Q_B(r)\le r E_h\le r\,\theta_r^{n_h} V
\le r\exp\!\left(-\frac{n_h}{1+K_r}\right)V. \tag{1}
$$

Only the first $r$ rounds incur the explicit factor $r$.
Here is a proof with the dependence on the order made explicit.

### Boundary sums

Fix $\ell\ge2$, let $U=\{i:d_i\ge\ell\}$, $K_\partial=\{i:d_i=\ell-1\}$,
and $S_\ell=E_{\ell-2}-E_{\ell+1}$. Let $\Lambda$ be the orthogonal
projection off functions ignoring the links of $U$, that is,
$I-\mathbb E_\pi[\,\cdot\mid U^c]$. For $i\in U$, $\Lambda$ commutes
with $P_i$ and $D_i\Lambda=D_i$. For $d_i\le\ell-2$, $P_i$ commutes
with every $P_j$ in $U$, hence preserves their common fixed space and
its orthogonal complement. The common fixed space consists of functions
ignoring $U$ by product equivalence and finite Fubini. Thus $\Lambda$
commutes with every update outside $K_\partial$.

For any disjoint sets $I$ of boundary occurrences, each set contained
in one round, put $w_{ti}'=\Lambda x_{ti}$. We claim

$$
\sum_I\left\|\sum_{(t,i)\in I} w_{ti}'\right\|^2\le C_s S_\ell . \tag{2}
$$

First drop $\Lambda$ from each sum by contraction. In the expanded
squares the diagonal and the ordered adjacent terms cost at most
$(1+\Delta)\sum_{t,i\in K_\partial}\delta_{ti}^2$, by twice the
product bound. Suppress $t$ within one round. For distinct nonneighbors,

$$
\langle x_i,x_j\rangle=\langle D_jx_i,D_i x_j\rangle .
$$

Indeed $D_i x_i=x_i$, $D_j x_j=x_j$ and the two projections commute.
So the remaining ordered pairs cost at most the sum of $\|D_i x_j\|^2$
over the same ordered pairs.

Fix $i\in K_\partial$. During a nonneighbor update $j\ne i$ the vector
$D_i v$ changes to $P_jD_i v$, losing exactly $\|D_i x_j\|^2$ in squared
norm. Its own update resets it to zero. A neighbor changes it by a vector
of norm at most $\delta_{tj}$. Track the norm of the direct sum of the
current $D_i v$ and the list of removed remote components. The norm can
increase only at neighbors and then by at most $\delta_{tj}$. Its initial
value at the first round is zero since $D_iF=0$. At the start of any
later round it is at most $\sum_{j\sim i}\delta_{t-1,j}$, with the list
cleared for that round, because $i$ was reset in the preceding round.
Consequently, with $\delta_{0,j}=0$,

$$
\sum_{j\ne i,\ j\not\sim i}\|D_i x_{tj}\|^2
\le 2\Delta\sum_{j\sim i}(\delta_{tj}^2+\delta_{t-1,j}^2).
$$

Each $(t,i)$ belongs to at most one set $I$. Every neighbor has distance
between $\ell-2$ and $\ell$, and appears at most $\Delta$ times per
round and twice in time. This adds $4\Delta^2 S_\ell$, proving (2).

### Transmission from the boundary

Track $a=\Lambda v$. At a nonboundary visit update $a\gets P_i a$
and record $D_i a$ using the pre-update value. At a boundary visit
update $a\gets a-w_{ti}'$. This is an identity even though the inputs
$w_{ti}'$ arose from the actual history. The output $Y$ is the direct
sum of the final $a$ and all recorded removals. The latter include the
original $x_{ti}$ for every $i\in U$. With zero starting $a$,

$$
\|Y\|\le\sqrt{C_s S_\ell}
  \left(\sqrt r+m\sqrt{8(\Delta+1)}\right). \tag{3}
$$

To prove (3), pair the output with a test vector $y$ in this direct sum.
In reverse time start $b$ at the final component of $y$. At boundary
visits carry $b$ unchanged and pair $-w_{ti}'$ with $b$. At each other
visit replace $b$ by $P_i b+D_i y_{ti}$, where $y_{ti}$ is the test
for that removal. This is the adjoint of the recorded linear operation.
The resulting sum of boundary pairings equals $\langle Y,y\rangle$.
The reversal is confined to this dual calculation.

At each nonboundary step of the reverse traversal write
$z_i=D_i b_{\rm before}$ and $u_i=D_i y_{ti}$. Orthogonality gives

$$
\|b_{\rm after}\|^2=\|b_{\rm before}\|^2-\|z_i\|^2+\|u_i\|^2.
$$

Thus $\sup\|b\|\le\|y\|$, $\sum\|z_i\|^2\le\|y\|^2$ and
$\sum\|u_i\|^2\le\|y\|^2$, summing over the complete reverse traversal.
For disjoint intervals within individual rounds one has

$$
\sum_{\rm intervals}\|b_{\rm end}-b_{\rm start}\|^2
\le 8(\Delta+1)\|y\|^2. \tag{4}
$$

Indeed, in one such interval skip the unchanged boundary steps. No link
is repeated. Write $t_i=z_i-u_i$, $L_0=\sum\|z_i\|^2$,
$R_0=\sum\|u_i\|^2$, $Z_0=\sum\|t_i\|^2\le2(L_0+R_0)$.
Immediately after $i$ its residual is $u_i$. A later nonneighbor can
only reduce its norm and a later neighbor can increase it by at most
$\|t_j\|$. Hence, summing over the visited links only,

$$
\left(\sum_i\|D_i b_{\rm end}\|^2\right)^{1/2}
\le\sqrt{R_0}+\Delta\sqrt{Z_0}.
$$

The adjacency matrix with only later neighbors has row and column
sums at most $\Delta$, giving the factor $\Delta$ by Cauchy–Schwarz.
Since $b_{\rm start}-b_{\rm end}=\sum_i t_i$ and $D_i t_i=t_i$,

$$
\begin{aligned}
\|b_{\rm start}-b_{\rm end}\|^2
 &= L_0-R_0-2\sum_i\langle t_i,D_i b_{\rm end}\rangle\\
 &\le L_0+2\sqrt{Z_0}(\sqrt{R_0}+\Delta\sqrt{Z_0})\\
 &\le4(\Delta+1)(L_0+R_0).
\end{aligned}
$$

Summing proves (4).

Pad each reverse round with identities to $2^m$ steps. At every boundary
position expand the incoming $b$ into the round's initial $b$ plus
increments across left children of dyadic intervals for which the position
lies in the right child. These left children partition the preceding
prefix exactly. The initial term in the pairing costs at most
$\sqrt{C_sS_\ell}\sqrt r\|y\|$ by (2), grouping once per round.
At any fixed depth the right children are disjoint sets for grouping
boundary inputs and the corresponding left children are disjoint
intervals for (4). The cost at that depth is at most
$\sqrt{C_s S_\ell}\sqrt{8(\Delta+1)}\|y\|$ by Cauchy–Schwarz.
There are $m$ depths. Duality now gives (3).

### Iteration in space

Here $\Lambda F=0$. Thus $E_{\ell+1}\le E_\ell\le\|Y\|^2\le
K_r(E_{\ell-2}-E_{\ell+1})$. Rearrange and apply this at
$\ell=2,5,8,\ldots$ to obtain $E_h\le\theta_r^{n_h}E_0$.
The full squared loss $E_0$ telescopes to $V-\|T^rF\|^2$ for the fixed
repeated order, and is always at most $V$. Cauchy–Schwarz over $r$
visits at each middle link gives (1). In particular no independence,
sign condition on the returns or uniform bound on an individual path
product is used.

## 5. Common late horizons and the time scale

Let $\mathcal A v$ be the vector of removed functions across one full
round on $v$, one component per link. The order is the same in every
round. The [complete sweep energy](Aperanton/EnergyOfAllSignedWilsonReturnsThroughACompleteSweep4D.lean#L114)
uses

$$
\|\mathcal A v\|^2=\|v\|^2-\|Tv\|^2,\qquad
X(R)=\mathcal A\sum_{j=0}^{R-1}T^jF.
$$

For every $R\ge r\ge1$,

$$
b(R)\le\sqrt J\left(\sqrt{rV}\,\theta_r^{n_h/2}
        +\mathcal T_r\right). \tag{5}
$$

One may use **any** of the following bounds on the tail in (5).

* **A single cut orbit.** Without any geometric rate, take
  $\mathcal T_r=\sum_{n\ge0}\sqrt{2^n r}\,\|T^{2^n r}F\|$.
  Split $[r,R)$ into successive dyadic blocks beginning at $2^n r$.
  Cauchy–Schwarz and the telescoping squared losses bound each block,
  even the last partial block, by its displayed term.
* **Geometric decay.** Suppose only that
  $\|T^{j+1}F\|\le\rho\|T^jF\|$ on this orbit for every $j\ge0$,
  $0\le\rho<1$. Take
  $\mathcal T_r=\sqrt{(1+\rho)/(1-\rho)}\,\rho^r\sqrt V$.
  Indeed, for $a_j=\mathcal A T^jF$ the sum of squares on $[r,R)$
  is $L_r=\|T^rF\|^2-\|T^RF\|^2$. Its part on $[r+n,R)$ is at most
  $\rho^{2n}L_r$ for $0<n<R-r$. The two sequences in the lag-$n$
  pairing therefore contribute at most $\rho^n L_r$ in absolute value.
  Expand the grouped square and sum the geometric series. This argument
  bounds the full vector of tail returns before restricting to $B$.

The first term of (5) is (1). The two pieces are joined by the triangle
inequality on the middle direct sum. These are deterministic Hilbert
space estimates. Neither uses reversibility of $T$.

**A genuine fixed-box rate for every coupling.** At each link the
conditional log weight after removing constants has absolute value
at most $6|y|K$. Its normalized density is at least $e^{-12|y|K}$
relative to probability Haar. The Markov kernel of a full round thus
dominates $\kappa$ times product Haar with $\kappa=e^{-12|y|Kp}$.
The integration order for the kernel is the reverse of the function
update order and visits every link once. For $\kappa<1$ subtract this
constant kernel and divide by $1-\kappa$ to obtain a Markov kernel $R'$.
Since $\pi T=\pi$, Jensen gives for centered $v$

$$
\|Tv\|^2=(1-\kappa)^2{\rm Var}_\pi(R'v)
\le(1-\kappa)^2\pi R'(v^2)\le(1-\kappa)\|v\|^2.
$$

If $\kappa=1$ the centered output is zero. This gives
$\rho=\sqrt{1-\kappa}$ uniformly on the entire seam square at fixed
box and coupling. In particular the constant functions are the only
fixed vectors. All $\sum_j T^jF$ below converge in norm at fixed box.
The resulting uniform rate in the seams can be exponentially poor in
the volume. Substitution of this rate does not give the required large-side
bound at fixed positive $|y|K$.

**What a gap would supply.** For any input $v$, immediately after the
update at $i$ its residual $D_i$ is zero. Only later neighbors can
increase that norm. Therefore
$\sum_i\|D_i Tv\|^2\le\Delta^2\|\mathcal A v\|^2$.
If the unnormalized Dirichlet inequality
$\gamma\|Tv\|^2\le\sum_i\|D_i Tv\|^2$ holds on the centered outputs of
this cut orbit, then $\rho=\Delta/\sqrt{\Delta^2+\gamma}$ works.
This is a singular norm estimate along the orbit. A spectral radius
alone would not justify it. The uniform inequality on all gauge-invariant
observables is stronger. The existing [gap-to-defect theorem](Aperanton/CutSlabHeatBathCrossover4D.lean#L4559)
already uses that stronger hypothesis directly for the defect.
The [small-setting result](Aperanton/CutSlabHeatBathCrossover4D.lean#L4828)
requires $18K y\le1-\gamma_0$ for nonnegative $y$.
Neither theorem supplies a large-setting cut rate here.

## 6. A stationary test with signed returns already summed

The finite-box rate makes the centered solution
$Z=\sum_{j\ge0}T^jF$ of $(I-T)Z=F$ well defined. Run **one** sweep
on $Z$. Its removed vectors $x_i=(\mathcal A Z)_i$ are precisely the
limits of the signed grouped vectors. Write
$E_\ell^*=\sum_{d_i\ge\ell}\|x_i\|^2$ and
$S_\ell^*=E_{\ell-2}^*-E_{\ell+1}^*$. In particular

$$
E_0^*=2\langle Z,F\rangle-V,\quad Q_B(\infty)\le E_h^*,\qquad
\left|\sqrt{Q_B(R)}-\sqrt{Q_B(\infty)}\right|\le\|T^R Z\|.
\tag{6}
$$

The last estimate uses $X(R)=\mathcal A(Z-T^R Z)$ and
$\|\mathcal A\|\le1$. In this section $S_\ell^*$ denotes a shell
energy, distinct from the spent residual of §2.

For $\ell\ge2$ use the same $\Lambda$ as in §4. Now
$\Lambda Z=\Lambda TZ$ since $\Lambda F=0$.
The boundary synthesis estimate (2) holds in this one sweep, with
$S_\ell^*$ in place of $S_\ell$. In fact $D_i Z=D_i TZ$ on the
boundary, so the starting residual is bounded by the sum of the later
neighbor losses in norm during this very sweep. The bound on the
remote removals is therefore $4\Delta\sum_{j\sim i}\|x_j\|^2$ per
boundary site, with the same $C_s$.

With nonzero initial $\Lambda Z$ the output of the transmission calculation
is the sum of the homogeneous output and the output forced by the actual
boundary vectors with zero start. The homogeneous output has norm
$\|\Lambda Z\|$ by orthogonality at nonboundary updates and identity
at boundary updates. The forced output has norm at most
$\sqrt{K_1 S_\ell^*}$ by (3). The final component of their sum equals
$\Lambda Z$ again. Comparing squared norms gives the unconditional estimate

$$
E_{\ell+1}^*\le E_\ell^*
\le K_1 S_\ell^*+2\sqrt{K_1 S_\ell^*}\,\|\Lambda Z\| . \tag{7}
$$

Only the part of the solution depending on the distant links enters
the cross term. A large function of the cut alone contributes zero.

**A sufficient local input.** At each selected $\ell=2,5,8,\ldots$ up
to $3n_h-1$, suppose one can bound

$$
\|\Lambda Z\|^2
=\mathbb E_\pi{\rm Var}(Z\mid U^c)
\le \gamma_\ell^{-1}\sum_{i\in U}\|D_i Z\|^2,\qquad \gamma_\ell>0 .
\tag{8}
$$

This is one conditional variance comparison for this solution, averaged
over the exterior. A conditional Poincaré inequality on $U$ at each
exterior would suffice. A global Poincaré inequality with all links on
its right side does not directly give (8). At fixed box (8) always has
a crude constant. Relative to Haar on $U$, the ratio of maximum to
minimum conditional density is at most $\exp(12|y|K |U|)$ by counting
incident plaquettes. For a product measure the variance is bounded
by the sum of one-coordinate conditional variances, by expanding in
the commuting coordinate mean and residual projections. Comparing the
variance and each such squared distance to its minimizing subspace gives
$\gamma_\ell=\exp(-12|y|K |U|)$, uniformly in the exterior.

For $i\in U$, $D_iZ=D_iTZ$. The same later-neighbor estimate as in
§5 gives $\sum_{i\in U}\|D_iZ\|^2\le\Delta^2 E_{\ell-1}^*$.
Define

$$
A_\ell=\Delta/\sqrt{\gamma_\ell},\qquad
D_\ell^*=\left(A_\ell\sqrt{K_1}
              +\sqrt{1+K_1(1+A_\ell^2)}\right)^2 .
$$

Adding $S_\ell^*$ to (7) bounds $E_{\ell-2}^*$ by
$(1+K_1)S_\ell^*+2A_\ell\sqrt{K_1 S_\ell^* E_{\ell-2}^*}$.
Solving the quadratic gives $E_{\ell-2}^*\le D_\ell^* S_\ell^*$,
also valid for $S_\ell^*=0$. Therefore

$$
Q_B(\infty)\le E_0^*
\prod_{j=0}^{n_h-1}\left(1-\frac1{D_{2+3j}^*}\right)
\le E_0^*\exp\left(-\sum_{j=0}^{n_h-1}\frac1{D_{2+3j}^*}\right).
\tag{9}
$$

One can omit any shells for which only monotonicity is useful. This test
retains the sign cancellations in $\mathcal A Z$ before estimating the
energy. The costs are the total integrated cut correlation $E_0^*$ and
the conditional comparison on the same resolvent vector. The crude
finite-box constants above do not provide enough attenuation in (9).

## 7. Size and quantifiers at the four boxes

Use the [level potential and setting](Aperanton/ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D.lean#L101)
of each row. The setting is $\beta$ at level zero and one at later
levels. The later potentials still depend on $\beta$. Root 2872 uses
the following coefficients.

| Box | Level | $L$ | $q$ | $H/N^3$ | Signed | Bound |
|---|---:|---:|---:|---:|---:|---:|
| Coarse half | $k+1$ | $N$ | 1 | 8 | $+2$ | 2 |
| Coarse full | $k+1$ | $N$ | 2 | 16 | $-1$ | 1 |
| Fine half | $k$ | $2N$ | 1 | 64 | $-2$ | 2 |
| Fine full | $k$ | $2N$ | 2 | 128 | $+1$ | 1 |

For fixed $\beta\ge0$, $k$, $N\ge6$, the sufficient hypothesis in
[weightedMove_of_returns](Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean#L201)
asks for every common $(\tau,u)\in(0,1)^2$ and every $R_0$ some **single**
$R\ge R_0$ with

$$
2b_1(R)+b_2(R)+2b_3(R)+b_4(R)\le 3/20. \tag{10}
$$

At that side it gives $\mathrm{weightedMove}\ge-3/20$. For the
arbitrarily-large-side objective one needs
$\forall\beta\ge0,\ \forall k,\ \forall N_0,\ \exists N\ge\max(6,N_0)$
before the seam and horizon quantifiers. The four expectations are
taken under their own four laws with a common seam pair. Root 2872
spends the absolute values of the four coefficients. Its estimate
can fail even when the signed four-box difference is favorable.

**Explicit four-box window from (P).** Write
$x_i=|y_i|(\sup s_i-\inf s_i)/2$ for row $i$ here, and $c_i$ for its
strict row bound. Set $d_i'=x_i^2 c_i^{h_i}/(1-c_i)$.
A sufficient inequality for every finite $R$ is

$$
42\sqrt6\, N^3(16d_1'+16d_2'+128d_3'+128d_4')\le 3/20. \tag{13}
$$

In particular for fundamental SU(2), **every** $0\le\beta\le19/200$,
every $k\ge0$, every $N\ge16000$, every pair in $[0,1]^2$ and
every $R\ge0$ satisfy (10). Indeed $x_i\le19/100$, $c_i\le993/1000$,
and $h_i\ge N/2-2$, so the left side of (13) is at most

$$
42\sqrt6\cdot288 N^3(19/100)^2(1000/7)
  \exp(-(7/1000)(N/2-2)).
$$

This decreases from $N=16000$ onward by logarithmic differentiation.
At that endpoint replace $\sqrt6$ by $3$ and the exponential by
$(2/5)^{55}$, using $e>5/2$. The resulting rational number is below
$3/20$. These conservative constants give a common side before the
seams and a bound for all common horizons. No claim of optimality of
this coupling interval or side is needed. The generic strict test,
the SU(2) sufficient window, and the obstruction in §3 give no verdict
on the optimal row threshold between these ranges.

**Finite test.** Put $a=(2,1,2,1)$. Choose positive cutoffs $r_i$
for the four rows. With row subscripts understood in the factors, test

$$
\sum_{i=1}^4 a_i \sqrt{J_i}
  \left(\sqrt{r_i V_i}\,\theta_{r_i}^{n_{h_i}/2}
               +\mathcal T_{r_i}\right)\le 3/20 . \tag{11}
$$

By (5), every $R\ge\max_i r_i$ then works. No common cutoff, common
law, variance floor or simultaneous limit in $N$ and $R$ is needed.

**Stationary test.** Use the product or the exponential in (9) as
$P_i^*$ for row $i$. A sufficient condition at the given seam pair is

$$
\sum_{i=1}^4 a_i\sqrt{J_i E_{0,i}^* P_i^*}<3/20. \tag{12}
$$

For slack $\varepsilon>0$ equal to the difference, (6) gives (10) as
soon as $\sum_i a_i\sqrt{J_i}\|T_i^R Z_i\|\le\varepsilon$.
With $\kappa_i$ from §5 one can use
$\rho_i=\sqrt{1-\kappa_i}$ and $\|T_i^R Z_i\|\le
\rho_i^R\sqrt{V_i}/(1-\rho_i)$. This is where a poor but positive
fixed-box rate is enough. A uniform slack gives a common late threshold
even across seam pairs at that fixed side. Pointwise strict slack suffices
for the actual quantifiers. Equality in the limiting test alone would
not imply cofinally many finite non-strict inequalities.

### Explicit scale comparisons

The following examples are sufficient inputs to the tests. They describe
the missing uniformity for the large-coupling Wilson orbit.

1. **Geometric time decay.** At fixed $\beta,k$, the crude bound is
   $\sqrt{J_i V_i}\le3\sqrt{42}\,H_i^{3/2} |y_i|^2 K_i^2=O(N^{9/2})$.
   Suppose $\delta_N$ is a common positive lower bound for $1-\rho_i$
   in the orbit estimate of §5 over all rows and seam pairs. If
   $N\delta_N/(\log N)^2\to\infty$ along a common unbounded set of sides,
   take $r=\lceil8\log N/\delta_N\rceil$. Then $r=o(N/\log N)$,
   $m=O(\log N)$ and $1+K_r=o(N/\log N)$ in each row. The first
   factor $\sqrt r\,\theta_r^{n_h/2}$ beats every inverse power of $N$.
   The time factor is at most $\sqrt{2/\delta_N}\,N^{-8}$.
   Thus (11) holds eventually on those sides.
2. **Polynomial time decay on the cut alone.** Suppose
   $\|T^jF\|\le C(1+j)^{-s_0}\sqrt V$ uniformly on the same family,
   with $s_0>7/2$. This premise itself improves the variance estimate.
   Choose fixed $j_0$ giving $\|T^{j_0}F\|^2\le V/2$, and write
   $L'=V-\|T^{j_0}F\|^2$. Then
   $L'\le2\langle F,F-T^{j_0}F\rangle\le
   2\sqrt{j_0 L'\sum_i\|D_iF\|^2}$ by pairing every innovation with
   $D_i F$. Thus $V\le8j_0\sum_i\|D_iF\|^2\le336 j_0 H y^2K^2$,
   by the cut version of the counting in §1. Now $\sqrt{JV}=O(N^3)$.
   With $r=\lfloor N/(\log N)^2\rfloor$ on large sides, the spatial
   term again beats all powers and the dyadic tail divided by $\sqrt V$
   is at most $C r^{1/2-s_0}/(1-2^{1/2-s_0})$ when $V>0$.
   This suffices for (11). The case $V=0$ contributes zero.
3. **Stationary spatial decay.** If the total energy is at most
   $C N^b$ and $J=O(N^3)$, a sum of reciprocal $D_\ell^*$ exceeding
   $(3+b)\log N$ by an amount tending to infinity suffices in each
   row of (12). For instance the constants of §6 would suffice with a
   common lower bound $\gamma_N\le1$ in (8) on a positive fraction
   of the selected shells and $N\gamma_N/(\log N)^3\to\infty$,
   together with the polynomial total-energy bound. This follows from
   $K_1=O((\log N)^2)$ and $D_\ell^*=O(K_1/\gamma_N)$ there.

No inference to a varying two-loop schedule follows from a threshold
depending on fixed $\beta,k$. Insert the actual settings, potentials,
variances and times in (11) or (12) at its prescribed sides. The missing
estimate by the time route is quantitative relaxation of the cut orbit
on the spatial time scale of (11). The stationary alternative needs the
balance in (12). The whole-space coefficients of §3 cannot supply either
by the proposed nonnegative reset comparison.

### Integration with root 2878

The following use of a later import is pinned to 6c4c545e2516.
[The integrated return theorem](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L320)
allows a continuous majorant $w(\tau,u)$ for (10) in place of the constant.
The strongest limiting budget from these particular four nonnegative
terms is explicit. At fixed $\beta,k,N$ put

$$
\Phi_R=\sum_i a_i b_i(R),\qquad
\Phi_\infty=\sum_i a_i\sqrt{J_i Q_{B_i}(\infty)},\qquad
I_N=\int_0^1\!\int_0^1\Phi_\infty(\tau,u)\,du\,d\tau .
$$

For a continuous potential the finite $\Phi_R$ are continuous in the
two seam parameters. The single-coordinate integrals have positive
continuous denominators on the compact product. Induction along each
finite list and integration prove continuity, including at zero charges.
By (6), the bound $\sum_i a_i\sqrt{J_i}\rho_i^R\sqrt{V_i}/(1-\rho_i)$
on the difference tends uniformly to zero on the square at this fixed
side. Use the crude uniform $V_i,J_i$ and the fixed-box rates in §5.
Thus $\Phi_\infty$ is continuous. No density or Hilbert space has to be
identified across different parameters for this argument.

Every continuous $w$ satisfying the cofinal condition dominates
$\Phi_\infty$ in the interior by pointwise convergence and on the closed
square by continuity. Conversely for any $\varepsilon>0$,
$w=\Phi_\infty+\varepsilon$ works for all sufficiently late common
horizons. Extend it continuously to the plane by clamping each argument
to $[0,1]$. The infimum of the allowed integrals is therefore $I_N$,
even when the infimum is not attained at a finite horizon. Letting the
slack decrease to zero gives $\mathrm{weightedMove}\ge-I_N$.

In particular [the one-box premise](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L380)
can be met whenever the level $k+1$ defect at $N$ plus $I_N$ is
strictly below $31/200$, under its stated continuity, class-function,
setting and reached-weight hypotheses. For each fixed level in
[the Wilson descent](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L490)
the required existence of a common $\ell<31/200$ and cofinally many
sides with an admissible $w$ of integral at most $\ell$ is equivalent to
$\liminf_{N\to\infty} I_N<31/200$. One direction follows by domination.
For the other choose two intermediate constants strictly between the
liminf and the bar. Take cofinally many sides below the smaller constant
and spend their common difference on the continuous slack. The side
still precedes the seam parameters. This permits a large estimate on
small sets of seam pairs if the integral pays for them.

In the explicit SU(2) window (13), $I_N\le3/20$ at every level for
$N\ge16000$. Equivalently, applying
[returns_stay_large](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L548)
with the constant $w=3/20$ and $\varepsilon=1/400$ contradicts a failure
of coldness, since $31/200-1/400>3/20$. The
[fundamental representation](Aperanton/LatticeGaugeModel4D.lean#L334)
is injective by its matrix definition and SU(2) is connected as the
unit three-sphere. This application is confined to the window proved
above. At other couplings (9) can be integrated against the actual
$J_i$ before comparing the result to the bar.

## 8. Reproduction of the geometry check

The argument for arbitrary boxes is in §§1 and 3. As a finite check
at $N=6,\ldots,13$, take all four rows, all time residues and all
four link directions at spatial origin. Spatial translation gives
the same incidence list elsewhere. For a link $(x,a)$ construct its
six faces with $b\ne a$ and $z=x$ or $x-\hat b$ using

$$
(z,a),\quad(z+\hat b,a),\quad(z,b),\quad(z+\hat a,b)
$$

with all coordinates reduced modulo the corresponding side. The
opposite edge is the other $a$-edge. For each of the eighteen distinct
neighbors append its five faces avoiding the first link. Check that
the opposite edge of each of the ten exclusive faces occurs in just
one of the eleven faces. Count incident temporal faces at the two
specified residues for both seams. Per spatial origin each support
has $7q$ links, the sum of squared incidence counts is $42q$, and
the two time supports have cyclic distance at least $h$.
This check passed on 32 boxes and 49,248 ordered neighboring pairs
with spatial origins fixed. These are finite enumeration checks.
No Lean build, new import or axiom check is claimed for this page.
