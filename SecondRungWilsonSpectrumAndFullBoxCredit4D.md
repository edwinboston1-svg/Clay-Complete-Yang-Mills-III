# The second SU(2) rung with the full periodic trace retained

Paper calculation for III/master, based on 60432445ca85. All bounds below
hold on the **closed** interval $I=[48890/100000,48892/100000]$.
It contains the [second iterate from $1/10$](Aperanton/SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D.lean#L106).
The finite arithmetic is reproducible in §9. No new Lean declarations.

* **The half-period $L=1$ fails for both actual transfers.**
  $A_1(1)>31/200$ and $A_0(1)>31/200$, including the full-box term.
* At **every** $L$, replacing the excited power sum by the $L$th
  power of the diagonal trace minus the constant sector fails even
  with exact full-box credit. This includes averaging that diagonal
  in the true interacting spatial law.
* At $L=2$ the first blocked layer has four-link covariance norm
  at most $0.0215$ and mean kernel at least $1.026$. For the original
  Wilson layer the corresponding bounds are $0.0782$ and $1.130$.
  Sufficient remaining covariance norms are respectively $0.269$
  and $0.242$. Section 5 gives the exact test with both credits.
  The remaining norms are open.
* **Two consecutive sides of a square at level zero have conditional
  mean word of norm below $0.4769$ at every exterior.** At the
  upper endpoint the unit exterior gives more than $0.47688$. Section 8
  proves this bound and the run product rule. It bounds all near pairs
  of six- and eight-cycles and gives the remaining numerical tests.

## 1. Two actual transfer spectra

Write $\chi=\chi_1=\Re\operatorname{tr}$ and $\chi_m$ for the SU(2)
character of dimension $m+1$. All single-link integrals use probability
Haar. The [actual first block and level normalization](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L143)
give
$$
 v_t=\exp(t\chi)/Z(t),\quad w_0=v_\beta,\qquad
 w_1=(w_0^4/\!\int w_0^4)^{*4}=v_{4\beta}^{*4}.
$$
Here the inner power is pointwise and the outer power is convolution.
Put $r_m(w)=\int w\chi_m/(m+1)$, $r=r_1(w)$,
$\Phi_m(q)=\sum_{j\ge0}q^j/(j!(j+m+1)!)$,
$Z(t)=\Phi_0(t^2)$, $R_m(t)=t^m\Phi_m(t^2)/Z(t)$.
By the [series and monotonicity proof](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L296),
$$
\begin{array}{c|c|c|c}
 k&r_m(w_k)&r\text{ lies in}&\text{coefficient majorant}\\ \hline
 1&R_m(4\beta)^4&(0.18000,0.18010)&v_{0.4}\\
 0&R_m(\beta)&(0.23525,0.23527)&v_{0.49}
\end{array}
$$
For the first majorant use [all spins through $\beta=1/2$](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L348).
The majorants are used only to bound the center-invariant diagonal in §3.

For each $k,L$, let $\pi$ be the probability on spatial links of
$(\mathbb Z/(2L))^3$ proportional to $\prod_{p\ {\rm spatial}}w_k(U_p)$.
On $L^2(\pi)$ use the positive trace-class transfer $T$ with kernel
$$
 J(X,Y)=\int\prod_{e=(i,j)} w_k(X_e g_j Y_e^{-1}g_i^{-1})\prod_i dg_i .
$$
For $L=1$ keep both directed bonds joining a pair. The
[spin expansion](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L177)
is an absolutely summable sum of positive kernels, one for each
spin assignment, including the constant kernel one. Consequently
$\lambda_0=\max\operatorname{spec}T\ge1$. For its eigenvalues in
decreasing order, repeated with multiplicity, set
$$
 R_L^*=\sum_{i>0}(\lambda_i/\lambda_0)^L,\qquad
 P_L=\sum_{i>0}(\lambda_i/\lambda_0)^{2L}.
$$
Multiplying successive kernels with one spatial density per time
slice gives the exact defect for periods $L$ and $2L$,
$$
 e^{A_k(L)}=\frac{(\operatorname{Tr}T^L)^2}{\operatorname{Tr}T^{2L}}
 =\frac{(1+R_L^*)^2}{1+P_L},\qquad
 P_L\le\min(R_L^*,(R_L^*)^2).                                      \tag{1}
$$
Thus $e^{A_k(L)}\ge g(R_L^*)$ where
$g(x)=(1+x)^2/(1+\min(x,x^2))$ increases on $[0,\infty)$.
We will use $g(0.087)>1.168>e^{31/200}$.
This test allows even the largest possible full-box credit at the given mass.

## 2. Actual loop contributions in the spatial law

Each simple cycle $C$ of length $n$, carrying fundamental spins
on exactly those bonds, contributes the kernel
$r^n\chi_C(X)\chi_C(Y)$, with $\chi_C$ the trace of its holonomy.
Indeed orient all links around the cycle, inverting where needed
using trace symmetry. At each bivalent vertex the Haar integral
pairs the incoming and outgoing matrix entries with factor $1/2$,
leaving the two traces and cancelling the dimensions in $(2r)^n$.
This works also for two distinct bonds forming a winding cycle of length
two. Different edge sets contribute separately even when the functions
are correlated.

**Two positivity tests.** For an elementary square or a straight
winding cycle $\mathbb E_\pi\chi_C^2\ge1$. For an elementary square
$\mathbb E_\pi\chi_C\ge2r$ as well. Here are details of the spatial
trace argument, since these inequalities need the actual spatial law.

Use one direction of $C$ as time on the three-torus. On the remaining
two-dimensional slices let $W$ be the product convolution with factors
$w_k$ and $M$ multiplication by the square root of the in-slice
density. Let $U_g f(X)=f(g^{-1}\cdot X)$ under vertex gauge action
$(g\cdot X)_{ij}=g_i X_{ij}g_j^{-1}$ and $\Pi=\int U_g\,dg$.
Then $W$ is positive by its nonnegative spin multipliers and commutes
with every $U_g$ by centrality. The partition integral is the trace of
$(MW\Pi M)^{2L}$. The kernel of $WU_g$ is the product convolution
kernel evaluated at $(X,g\cdot Y)$, giving the required plaquettes.

For a square, insertion of $\chi_2$ into one face changes just one
link factor in one copy of $W$ to $\chi_2 w_k$. Its coefficients
are nonnegative by $\chi_i\chi_j=\sum_{h=0}^{\min(i,j)}\chi_{i+j-2h}$.
The changed transfer is positive, so its trace against the positive
power of the unchanged transfer is nonnegative. For a straight winding
through site $x$ replace $\Pi$ throughout by the orthogonal projection
$\int U_g\otimes\rho_2(g_x)\,dg$, with $M,W$ tensored by identity.
This commutes with $W\otimes I$. The auxiliary trace in time order
inserts $\chi_2(\prod_t g_{x,t})$. Again the trace is nonnegative.
Use $\chi^2=1+\chi_2$. All traces converge by the summable spin
expansions and bounded multipliers.

For the square mean use $(\chi-2r)w_k$ in that one link factor.
With $c_m=(m+1)r_m$ its constant term vanishes and its coefficient
at $m\ge1$ is $c_{m-1}+c_{m+1}-2r c_m\ge0$. Indeed $c_1=2r<1$.
For $k=1,m\ge2$, the ratio $c_m/c_{m-1}$ is at most
$((m+1)/m)(2/(m+1))^4<1$. For $k=0$ the ratio is at most $\beta/m$.
These bounds follow from the series ratio in §1.

**Other simple cycles.** Whenever one link occurs exactly once,
$$
 \mathbb E_\pi\chi_C^2\ge\frac{4}{4+8\beta}>\frac12 .                 \tag{2}
$$
On every unit-speed great circle the log of $w_0$ has second
derivative at least $-2\beta$. For $w_1$ write the four-step convolution
using $h_0=1,h_4=g$ and three internal Haar variables. On replacing
$g$ by $g\exp(sA)$, with $A$ a unit imaginary quaternion, translate
$h_j$ by $\exp(jsA/4)$ on the right. Cyclicity makes each character
$\chi(h_{j-1}^{-1}h_j\exp(sA/4))$. Its second derivative is at least
$-2/16$. Multiplying by $4\beta$ and summing four terms gives the same
lower bound $-2\beta$. Taking the log of the integral adds a nonnegative
variance to the mean second derivative. Compactness justifies differentiation.

Condition on every other link. The chosen link occurs in four spatial
faces, so its conditional log density has second derivative at least
$-D=-8\beta$. After a fixed isometry write $z=\chi_C/2=\sin\theta$.
On $0\le\theta\le\pi/2$ the folded meridian law has density proportional
to $\cos^2\theta\, f(\theta)$, where $f$ averages the density over
transverse directions and both signs. By the same variance argument
$(\log f)''\ge-D$ and evenness gives $(\log f)'\ge-D\theta$.
Integrating the derivative of $\sin\theta\cos^3\theta f$ gives
$\mathbb E(1-4z^2)=-\mathbb E[\sin\theta\cos\theta(\log f)']\le
 D\mathbb E z^2$, using $\theta\cos\theta\le\sin\theta$.
This proves (2).

## 3. A matched obstruction on the smallest box

Here $L=1$, the spatial torus is $2^3$ and there are 24 spatial bonds.
Flip the sign of every wrap bond in a given spatial direction. The three
commuting flips preserve $\pi$ and commute with $T$, since the square
signs and the simultaneous signs on the kernel's two slots cancel.
There is a top eigenvector invariant under all flips. Indeed taking
absolute value cannot decrease its Rayleigh quotient by pointwise
positivity of $J$, and the group average of a nonnegative top eigenvector
is nonzero. Choose this eigenvector first. Each of the twelve straight
two-link winding cycles belongs to a nontrivial parity sector. Hence
the trace outside the invariant sector is at least $12r^2$ by §2.

Bound $\lambda_0$ by the trace in the invariant sector, then by the
supremum of its diagonal. The projection keeps precisely the spin
assignments of even total wrap spin in each direction, since
$\chi_m(-g)=(-1)^m\chi_m(g)$. Positivity on the diagonal gives the
same upper comparison with $v_t$ as in §1, now after this restriction.

For $v_t$ the projected diagonal is maximal at $X=1$. To see this,
average the second kernel slot over the eight twists. Expand each
exponential of $2t\,g_i^\top O_e g_j$ in its power series, where $O_e$
is orthogonal conjugation by the background link or its transpose.
A twist multiplies the corresponding bilinear form by its sign.
The average kills odd wrap powers and keeps the other terms with
nonnegative scalar coefficients. At each vertex the even spherical
moments are sums of pairings with the same positive coefficient.
This follows by writing a four-dimensional standard Gaussian in polar
coordinates and dividing its moment, obtained by expanding
$\exp(\|z\|^2/2)$, by the positive radial moment. Odd moments vanish.
Each pairing contracts the matrices into closed strings. Each string
has trace bounded above in absolute value by four, attained when all
matrices are identities. Absolute convergence permits this termwise
comparison.

At $X=1$ the paired bonds of a twisted axis cancel in the exponent.
In an untwisted axis they double. All 24 normalization factors stay
present for **every** twist. By permuting axes the upper bound becomes
$$
 \lambda_0\le 2^{-3}\sum_{a=0}^3 {3\choose a} J_a(t),\qquad
 J_a(t)=Z(t)^{-24}\int\exp\left(4t\!\!\sum_{\{i,j\}\in E_a}
       g_i^\top g_j\right)\prod_{i=0}^7 dg_i,
$$
where $E_a$ is the set of unordered cube edges in the first $a$
directions. For each $a$ use the [spherical tangent bound](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L242)
in vertex order $0,\ldots,7$ with bond bounds $2t$ there. At vertex
$i$ take $q_i$ rounded up from $\sum_{j>i}a_{ij}^2$, multiply by
$\Phi_0(q_i)$ and add upper bounds for
$(\Phi_1(q_i)/\Phi_0(q_i))a_{ij}a_{ih}$ to $a_{jh}$ for $i<j<h$.
The tangent is taken at that rounded $q_i$ before estimating norms.
Section 9 gives these strict upper bounds.

| $k$ | $t$ | $J_0$ | $J_1$ | $J_2$ | $J_3$ | $\lambda_0$ |
|---|---|---|---|---|---|---|
| 1 | .40 | .15031 | .50821 | 2.01705 | 11.16250 | 2.37 |
| 0 | .49 | .05927 | .35417 | 2.86580 | 47.89266 | 7.21 |

Thus $R_1^*\ge12r^2/\lambda_0$ exceeds $0.164$ for $k=1$ and
$0.092$ for $k=0$. By (1) **both defects exceed $31/200$**.
This is a direct periodic-box test. No two-seam representation at
half-period one is needed.

## 4. Which diagonal estimate fails on every box

Let $U_L=(\operatorname{Tr}T-1)^L$. Positivity and $\lambda_0\ge1$
give $R_L^*\le U_L$. The earlier side-two diagonal estimate uses this
relaxation. Even if the *true* $P_L$ is available,
$$
 \frac{(1+U_L)^2}{1+P_L}\ge g(U_L).
$$
For $L=1$ use §3. For $L=2$ there are 192 squares, 48 windings
and 2560 simple six-cycles. Sections 1–2 give, for both levels,
$$
 U_2\ge (240\cdot0.18^4+1280\cdot0.18^6)^2
       >0.08730 .
$$
For $L=3$ the squares alone give $(648\cdot0.18^4)^3>0.31$.
For $L\ge4$ already $24L^3\cdot0.18^4>1$.
Thus even the exact *averaged* diagonal with this power relaxation
cannot certify the bar at any side. The result at $L\ge2$ concerns
the relaxation. The true ratio in (1) can be much smaller.

## 5. A side-two test with both spectral credits

Now $L=2$. Use the direct sum of the weighted spin features
$J(X,Y)=\langle\Psi(X),\Psi(Y)\rangle$ in real Hilbert space.
Write $v=\mathbb E_\pi\Psi$, $a=\|v\|^2$ and $C=\operatorname{Cov}_\pi\Psi$.
The constant and 192 square coordinates alone give
$$
 a\ge 1+192 r^4(2r)^2=1+768r^6
 \ \ge\ \begin{cases}1.026&k=1,\\1.130&k=0.\end{cases}             \tag{3}
$$
Here the square coordinate is $r^2\chi_C$ by §2. Centering uses
the interacting spatial probability separately for each level.
The nonzero spectra of $T$ and $vv^*+C$ agree by the two products
of the feature map and its adjoint. Testing on $v/\sqrt a$ gives
$\lambda_0\ge a+\langle v,Cv\rangle/a$.

Split features into the 240 four-cycles and everything else.
Put $l=\|C_{44}\|_{\rm HS}$, $h=\|C_{rr}\|_{\rm HS}$ for the rest,
$u=\|C_{4r}\|_{\rm HS}^2$ and
$V=\lambda_0^2-a^2-2\langle v,Cv\rangle\ge0$.
Expanding the trace of the square gives the exact criterion
$$
 A_k(2)<31/200\quad\Longleftrightarrow\quad
 l^2+2u+h^2-V
 <\lambda_0^2\big(\exp(31/400)\sqrt{1+P_2}-1\big).                \tag{4}
$$
In particular $P_2$ uses the **fourth** powers of eigenvalue ratios.
The term $V$ removes the part absorbed in the top eigenvalue.
Neither credit is counted twice. The mixed term $u\le lh$ by
Cauchy–Schwarz on the two centered Gram kernels in $L^2(\pi\otimes\pi)$.
Consequently $R_2^*\le(l+h)^2/a^2$.

| level | proved $l$ upper bound | sufficient $h$ upper bound | upper bound on $R_2^*$ if it holds |
|---|---|---|---|
| 1 |  .0215 by §6 | .269 | $(.2905/1.026)^2<.0804$ |
| 0 | .0782 by the four-walk estimate | .242 | $(.3202/1.130)^2<.0804$ |

Here $.0804<\exp(31/400)-1$ by three positive Taylor terms.
For $k=0$ use [sum_pairs_four_link_walks_le_classes](Aperanton/ClassesOfThePairsOfSquaresOfTheSliceOfSideFourAndTheSharperSumOverThePairs4D.lean#L473).
Divide by the fourth power of the spatial partition integral.
Its [walk coefficient](Aperanton/SumOverThePairsOfTheFourLinkWalksOfTheSliceOfSideFourAtTheSecondWindow4D.lean#L582)
is $r^4$, so $l^2\le .0061$. The stronger allowances in the table
already follow from (3) with $V,P_2$ dropped. For data near the
boundary one can use (4) itself.

## 6. The first blocked covariance on all 240 four-link walks

### The conditional law

Fix the other links. After orienting staples the density on one
unit quaternion $u$ is proportional to
$F(u)=\prod_{i=1}^d w_1(a_i^{-1}u)$ with $a_i\in S^3$.
We need $d=4$ in the spatial law and $d=3$ after deleting one square.
Write $D=\int F$, $x=\|\sum_i a_i\|$ and
$L_{dm}=\int w_1^d\chi_m/(m+1)$.

For each choice of spins in this product the operator norm of its
unnormalized matrix Fourier coefficient is at most its contribution
to $L_{dm}$ with all staples aligned. Indeed the product of translated
characters is $\operatorname{tr}(U\rho(u))$ for a unitary $U$ and
a tensor representation $\rho$. Orthogonally decompose $\rho$ into
irreducibles. Integration against $\rho_m(u)^*$ gives the sum of
the diagonal $m$-blocks of $U$ divided by $m+1$, by matrix
orthogonality. Each compression has norm at most one, and identity
attains the multiplicity bound. Multiply by the nonnegative character
coefficients. This estimate applies separately to the omitted terms
after any exact partial sum.

By §9, in order starting from $m=0$,
$$
 (L_{3m})_{m=0}^4 < (1.409,.630,.180,.035,.0046),\qquad
 (L_{4m})_{m=0}^2 < (1.881400,1.005941,.373)
$$
componentwise. In $D$ keep the constant and exactly two fundamental
factors. Their sum is $1+2r^2(x^2-d)$ since
$\int\chi(a^{-1}u)\chi(b^{-1}u)=a\cdot b$.
Subtracting the aligned remainder costs at most
$L_{d0}-1-2r^2d(d-1)$. This gives
$$
 D\ge\begin{cases}.785+.0648x^2&d=3,\\ .6373+.06484x^2&d=4.\end{cases}    \tag{5}
$$
For the second line use $.180063<r<.180077$ throughout $I$.
The fundamental matrix norm is the quaternion norm of the mean.
For $d=3$, the terms with a single fundamental contribute $r\sum_i a_i$.
The rest have norm at most $L_{31}-3r$. Thus the numerator is
at most $.1801x+.090$, less than $.47(.785+.0648x^2)$ by the
negative discriminant. For spins $2,3,4$ divide the aligned bounds
by $.785$. Valid bounds on the **normalized** matrix norms are
$$
 b_1=.47,\qquad b_2=.24,\qquad b_3=.05,\qquad b_4=.01,\qquad b_{m>4}=1 .
$$

### Four staples with the signs kept

For $d=4$ let $S=\sum_i a_i$, $M=\sum_i a_i a_i^\top$,
$z_{ij}=a_i\cdot a_j$, $t=\sum_{i<j}z_{ij}=(x^2-4)/2$.
Keep the single and triple fundamental contributions to $\int u F(u)$.
The second and fourth moments of uniform $u$ give exactly
$$
 rS+\gamma[(t+1)I-M]S,\qquad \gamma=8r^3/3.
$$
Indeed a triple gives $\gamma(z_{ij}a_h+z_{ih}a_j+z_{jh}a_i)$.
The aligned contribution of the kept terms is $4r+12\gamma$.
To estimate the vector use $0\le M\le4I$ and
$S^\top MS\ge x^4/4$ by Cauchy–Schwarz. **For a norm estimate the
Rayleigh quotient alone is insufficient.** Put $b=r+\gamma(t+1)$.
Then
$$
 \|(bI-\gamma M)S\|^2
 \le b^2x^2-(2b\gamma-4\gamma^2)x^4/4 .                           \tag{6}
$$
This follows from $M^2\le4M$, with $b>2\gamma$.

The omitted fundamental numerator terms have norm at most
$L_{41}-4r-12\gamma<.0989$. To lower bound the denominator improve
(5) by replacing three more negative aligned bounds by the corresponding
actual terms. With $c_2=3r_2>.0372$, the following are lower bounds
on the resulting **increments**, grouped by their nonzero spins.

| spins | lower bound on increment |
|---|---|
| $2,1,1$ | $c_2(2r)^2[4+2(t^2-t)/3]$ |
| $1,1,1,1$ | $(256r^4/24)|t|$ |
| $2,2$ | $c_2^2(4+2t^2/9)$ |

For the first row, the three characters with spin two at $i$ integrate
to $(4z_{ij}z_{ih}-z_{jh})/3$ by the spherical fourth moment.
Use $\sum_i(\sum_{j\ne i}z_{ij})^2\ge t^2$ and
$\sum_{i,j\ne i} z_{ij}^2\le12$, then add back the twelve aligned
terms. For the second row, the three pairings give three products of
opposite $z$'s. Their sum plus three is at least $|t|$ since
$1+ab\ge |a+b|$ for $a,b\in[-1,1]$. For the last row use
$(4z_{ij}^2-1)/3$ and $\sum_{i<j}z_{ij}^2\ge t^2/6$ plus six
aligned terms. Each increment displayed is nonnegative.

The three prefactors exceed $.00482,.0112,.00138$ respectively.
On each closed subinterval $x\in[x_-,x_+]$ of width $.001$ in
$[0,4]$, use the smallest $|t|$, the largest $t$ in the negative
term, and $x_-^2$ in (5). For (6) take
$b_+=.16451+.00779x_+^2$, $\gamma_- =.015568$.
Its right side increases in $b$ and $\gamma$ on these ranges
($b\ge .1644$, $\gamma\le .01558$, $x\le4$).
After those substitutions use $x_+^2$ in the positive term and
$x_-^4$ in the negative one. Section 9 checks $D>.7$ and
the bound in (6) below $(.55D-.0989)^2$ with positive room.
Thus for **every** four-staple configuration in the first blocked law,
$$
 \|\mathbb E\rho_1(u)\|_{\rm op}\le.55,\qquad
 \|\mathbb E\rho_2(u)\|_{\rm op}\le .373/.7<.54.                    \tag{7}
$$

### Squares and windings

Condition on the outside of $n=3$ or $4$ links of a square. Remove its
own weight temporarily. No other square contains two of those links,
so they are independent three-staple links. For its holonomy $H$ this
gives $|\mathbb E_{\rm del}\chi_m(H)|\le(m+1)b_m^n$ by multiplying
the mean matrices, with adjoints for reversed links. Restore the face
by multiplying by $w_1(H)$ and dividing by its conditional mean.

For reproduction take upper coefficients
$C=(1,.3602,.0373,.00151,.000029,.00000028)$ through spin five,
zero outside that range, with uniform tail at most $10^{-7}$ by
the [series ratio](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L357).
Write $y_m=(m+1)b_m^n$. The restoring denominator is at least
$D_n=1-10^{-7}-\sum_{m=1}^5 C_m y_m$. The absolute numerator for
$\chi-.36$ is at most
$$
 .0002003+\sum_{m=1}^6
 (C_{m-1}+C_{m+1}-.36^2\,{\bf1}_{m=1})y_m.
$$
Indeed $0<c_1-.36<.0002$ and the remaining coefficients of
$(\chi-.36)w_1$ through the truncation are nonnegative by the ratio
test in §2. For $\chi_2$ the upper bound is
$C_2+3\cdot10^{-7}+\sum_{m=1}^7(C_{m-2}+C_m+C_{m+2})y_m$ by the
character product rule. Dividing yields deviations of the conditional
mean of $\chi$ from $.36$ below $.221$ for $n=3$ and $.096$ for
$n=4$. The conditional mean of $\chi_2$ for $n=4$ is below $.096$.
Hence the unconditional square variance is at most
$1.096-.36^2<.967$ by §2.

Let $S_4$ be the unweighted Hilbert–Schmidt norm of the covariance
matrix of the 192 square traces. Each square has twelve others
sharing an edge, so
$$
 S_4^2\le192(.967)^2+2304(.221)^2(.967)+192(.096)^2 S_4 .
$$
For shared-edge pairs condition on the outside of the other three
links and use Cauchy–Schwarz. For disjoint pairs replace the first
trace by its conditional mean given the outside of all four links.
The sum of squared covariances in one such row is bounded by the
variance of that conditional mean times the operator norm of the
square covariance matrix, at most $S_4$. This follows by taking the
supremum over unit linear combinations of the other traces.
Thus $S_4<17.9$.

Windings are centered and orthogonal to squares and to windings of
other directions by the three center flips. The four links on a line
are conditionally independent given the rest. By (7) the conditional
mean has magnitude below $2(.55)^4<.184$ and the second moment is
at most $1+3(.54)^4<1.26$. Each line has four neighboring parallel
lines and eleven other parallels. For the four, condition on one
line's exterior. For the eleven, no square meets both lines, so
condition jointly and use both mean bounds. The unweighted winding
covariance has squared Hilbert–Schmidt norm at most
$48(1.26^2+4(.184)^2(1.26)+11(.184)^4)<86$. Therefore
$$
 l\le .1801^4\sqrt{17.9^2+86}<.0215 .
$$

## 7. Keeping full-box credit in the remaining pair estimate

Write $m$ for an upper bound on the squared weighted covariances
of ordered pairs in the rest sharing at least one occupied link.
Write $s$ for an upper bound on the sum, **excluding** the simple
fundamental six- and eight-cycles, of variances of the conditional
means of the weighted rest coordinates given the exterior of their
own occupied links. Weights here enter the coordinates by square roots.
These bounds may be taken at every finite spin cutoff in the same
spatial probability law. No independence of disjoint walks is assumed.

For $k=0$ these are exactly the [near and remaining hypotheses of
root 2877](Aperanton/SecondRungOfSU2WithTheCyclesOfTheLengthsSixAndEightPaid4D.lean#L366)
after dividing by $q^4$ and $q^2$ respectively, $q$ the integral of
the spatial density in that file. Indeed [wcov](Aperanton/CentredFormOfAnExpansionFromItsNearPairsAndTheVariancesOfTheConditionalMeans4D.lean#L253)
is $q^2$ times ordinary covariance, [cutCoef](Aperanton/LayerOfSU2WithItsWeightCutAtASpinAndItsDistanceFromTheLayer4D.lean#L68)
is $(m+1)r_m$ at spin index $m$, and
[restCoef](Aperanton/CutLayerOfSU2LessTheTermsOfTheFourLinkWalksIsASumOverTheOtherChoicesOfSpins4D.lean#L445)
zeros the four-cycle choices. The $N$ in that cutoff is independent
of box size. For both levels the support and its exterior are taken
in one slice, with no seam tilt.

Let $\theta=\|C_{rr}\|_{\rm op}$. Then
$$
 h^2\le m+(s+c)\theta,\qquad
 c=\begin{cases}.0187&k=1,\\ .1004&k=0.\end{cases}                \tag{8}
$$
For disjoint supports replace the first coordinate by its conditional
mean. Sum its squared pairings against the other coordinates using
the norm squared of the centered feature map, namely $\theta$.
This is the [near-pair argument](Aperanton/SecondRungOfSU2FromTheNearPairsOfTheOtherChoicesAndTheirConditionalMeans4D.lean#L176)
with the operator norm retained. Finite submatrices have norm at most
$\theta$, and the nonnegative squared entries exhaust $h^2$.

For $k=0$ use the six- and eight-cycle bounds in root 2877.
For $k=1$ take $f$ links on a cycle of length $n$ such that no square
contains two of them. Given their exterior they are independent.
By (7) the absolute mean trace is at most $2(.55)^f$ by multiplying
mean matrices. Conditioning instead outside the entire cycle only
reduces the variance of that mean, by the tower property. Its weighted
contribution is at most $4r^n(.55)^{2f}$. The [six-cycle counts](Aperanton/HexagonsOfTheCubesAndTheLinesWithAStepOnTheSliceOfSideFourAndTheirPartOfTheMeans4D.lean#L25)
and [eight-cycle counts](Aperanton/SecondRungOfSU2WithTheCyclesOfTheLengthsSixAndEightPaid4D.lean#L20)
give
$$
\begin{aligned}
 &4(.1801)^6[1152(.55)^4+256(.55)^6+1152(.55)^8]\\
 &\quad+4(.1801)^8[8448(.55)^6+23712(.55)^8+7680(.55)^{10}]
 <.0187 .
\end{aligned}
$$
Section 9 independently counts the edge sets and free links.

**A quantitative use of the full trace.** Put $w=\langle v,Cv\rangle$,
$d=a^2+2w$ and $H=\operatorname{Tr}C^2=l^2+2u+h^2$. Then
$$
\begin{aligned}
 \operatorname{Tr}T^2&=d+H,\\
 \operatorname{Tr}T^4
 &=a^4+4a^2w+4a\langle v,C^2v\rangle+2w^2+
     4\langle v,C^3v\rangle+\operatorname{Tr}C^4\\
 &\ge d^2+\theta^4.                                                \tag{9}
\end{aligned}
$$
Expand cyclically, use $a\langle v,C^2v\rangle\ge w^2$, and
$\operatorname{Tr}C^4\ge\|C\|_{\rm op}^4\ge\theta^4$.
Thus the same large $\theta$ that worsens (8) forces a gain in the
full periodic box. The true denominator always remains the one in (1).

For each row let $a_0,l_0$ be the proved lower and upper bounds in
§5 and take the following values. Write $q_*=s+c$.

| $k$ | $x$ | tangent point $b$ | sufficient upper bound on $s$ | sufficient upper bound on $m$ |
|---|---|---|---|---|
| 1 | .273 | .215 | .2543 | $.0694239-.273s$ |
| 0 | .2448 | .2448 | .1444 | $.03534912-.2448s$ |

These are **joint sufficient budgets**. They require the actual estimates
$m,s\ge0$ in the two columns at the same coupling and all cutoffs.
For the original Wilson row the earlier sufficient values were
$s\le.1046$ and $m+.205(s+.1004)\le.205^2$.
The $x$ in this table is used together with (8). A bare $h\le x$
does not justify these improved budgets.

Indeed $q_*\le x$ and $m+xq_*\le x^2$.
Since $\theta\le h$, (8) implies $h\le x$ and
$x^2-h^2\ge c(x-\theta)$. Hence
$$
 H\le(l_0+h)^2\le(l_0+x)^2-c(1+l_0/x)(x-\theta).
$$
By (9) it suffices to beat $e^{31/400}\sqrt{d^2+\theta^4}-d$.
This expression increases in $d\ge d_0=a_0^2$ since
$\theta^4/d^2<.006<e^{31/200}-1$. At $d_0$ it is at least
$$
 .08058d_0+.53\,\theta^4/d_0
 \ \ge\ .08058d_0+.53(4b^3\theta-3b^4)/d_0.
$$
Use $e^{31/400}>1.08058$ by terms through degree four and rationalize
the square root. Both outer bounds are affine in $\theta$.
At $\theta=0,x$ the latter minus the former respectively exceeds
$.00037,.00033$ in row one and $.0265,.000054$ in row zero.
This proves the strict test throughout and keeps a positive margin.

## 8. Two consecutive sides and the actual near pairs

### Two sides of the same square at level zero

This addresses [the two-side and separated-run tests in §8.1](../../DOCS/MILESTONE_FROM_THE_MIRRORS_TO_THE_COLD_INTERVAL_OF_SU2_2026-12-26.md)
as updated at 05d1ff3ffa. On the $4^3$ spatial slice, **at every
frozen exterior** the mean product of two consecutive sides of a
square in path order has quaternion norm less than $.4769$.
It is a level in $[0,.4769]$ times a unit quaternion, choosing the
identity at zero. No assertion of a maximizing alignment is required.

Orient the two links in traversal order. After deleting the common
face each has three other staples and the two are independent.
The sum of the three fields is a quaternion of norm at most three.
Hence each density is a translate of $v_A$ or $v_B$ with
$0\le A,B\le M=3\cdot.48892$. At zero field choose any direction.
Independence, centrality and convolution give their product $g$ density
$$
 F(g)=\sum_{j\ge0}(j+1) R_j(A)R_j(B)\chi_j(p^{-1}g)
$$
for some $p\in S^3$. The shared face restores a factor
$\exp(2t q\cdot g)$ for some $q\in S^3$ with $t=\beta$.
During the estimate vary only this last tilt, holding $A,B,p,q$ fixed.

Put $z=p\cdot q$ and $U_j(z)=\chi_j(p^{-1}q)$.
For the first $J+1$ terms with both radial parameters replaced by $M$
set $a_j=(j+1)R_j(M)^2$ and
$$
\begin{aligned}
 Z_J(z)&=\sum_{j=0}^J a_j R_j(t)U_j(z),\\
 P_J(z)&=\sum_{j=0}^J a_j\left(R_{j+1}(t)+\frac{j R_j(t)}{2t}\right)U_j(z),\\
 Q_J(z)&=\sum_{j=0}^J a_j R_j(t)U_j'(z)/(2t).
\end{aligned}                                                       \tag{10}
$$
The tilted integral divided by $Z(t)$ is $Z_J$, and the vector integral
divided by the same scalar is $q P_J+(p-zq)Q_J$.
To check this, integrate against the **unnormalized** tilt first.
Convolution gives $Z(t)Z_J$. Apply half the gradient in the vector
$tq$, then divide by $Z(t)$. The radial derivative uses
$(Z R_j)'=2Z R_{j+1}+j Z R_j/t$ by the series. The tangential
gradient of $z$ is $(p-zq)/t$. This works also at $z=\pm1$.

For a polynomial define $G(f)=f_0-\sum_{i>0}|f_i|$ in the monomial
basis. At the five nodes $.488900+i\cdot.000005$, $0\le i\le4$,
the integer checks in §9 give, for **each** $0\le J\le7$,
$$
 G(Z_J)>.65,\qquad
 G\big(.47689^2 Z_J^2-P_J^2-(1-z^2)Q_J^2\big)>.000008 .
$$
These inequalities apply for every $|z|\le1$ since $f(z)\ge G(f)$.

The actual coefficients relative to the ones tested are
$\alpha_j=R_j(A)R_j(B)/R_j(M)^2$. They decrease from $\alpha_0=1$
by monotonicity of each successive series ratio in §1. Thus through
degree seven the pair of actual integrals, mass and vector, is the
**same convex combination** of the prefix pairs (10), with weights
$\alpha_J-\alpha_{J+1}$ for $J<7$ and $\alpha_7$ last. The cone
$\|v\|\le .47689\,Z$, $Z\ge .65$ is convex. This proves the bounds
on the truncated pair without requiring the individual partial
densities to be positive everywhere.

The omitted density has uniform norm bounded by
$\sum_{j\ge8}(j+1)^2R_j(M)^2\le81R_8(M)^2/(1-1/20)<10^{-7}$
by the ratio bound $M^2/(j+1)^2$ for successive summands. Both
integrals incur at most this error against the normalized tilt.
Finally the derivative of the actual normalized mean vector in $t$
has norm at most two. In any unit direction it is twice a covariance
of two variables in $[-1,1]$. Every $t\in I$ is within $.0000025$
of a node. Therefore the upper bound including both errors is
$$
 .47689+\frac{1.47689\cdot10^{-7}}{.65-10^{-7}}+.000005<.4769 .
$$

**Matched lower control.** Set every exterior link to identity at
$\beta=.48892$. Now $A=B=M$, $p=q=1$ as quaternions. At $z=1$
the same interval calculation gives
$P_7(1)-.47688 Z_7(1)>.000005$. The tail costs less than
$1.47688\cdot10^{-7}$, so this field actually beats $.47688$.
Continuity of the normalized conditional integral makes the strict
inequality persist in a neighborhood of this exterior. The spatial
Gibbs density is strictly positive there. This also tests an essential
supremum bound, independently of whether alignment maximizes the mean.

### Separated consecutive runs and a single-link average

Take a simple cycle and select disjoint runs of one, two or three
consecutive edges, each longer run on one face, with no face containing
edges of different runs. Freeze the remaining links. Each face then
involves at most one run. Product Haar and the plaquette density factor
across the runs, including the conditional normalizer. Rotating the
starting point of the trace if necessary, integrate the word in its
original order. Each run is replaced by its mean matrix. Intervening
fixed links and inversions preserve the norm. For $k=0$ the trace
bound is twice the product of
$$
 b_1=.65143,\qquad b_2=.4769,\qquad b_3=.38 .
$$
The first follows from $R_1(4\beta)$, the second from (10), the third
from [the three-side pairing](Aperanton/MeanOfTheWordOfThreeSidesOfASquareOfSU2IsALevelTimesAMemberAtTheSecondWindow4D.lean#L297).
For the third, the test against every missing-side member gives the
word norm by taking the supremum of the half-trace over that member.
A reversed word takes the adjoint. The second-spin bound for a single
link is $R_2(4\beta)<.33382$. For $k=1$ use only singletons and (7).
No pair of opposite sides is counted as a run.

For $k=0$ one singleton in the **squared** product may be charged
at $.48892\cdot.6353$ instead of $b_1^2$. Indeed if its staple sum
is $H$ and $z=\beta|H|$, its squared conditional level is
$R_1(z)^2\le zR_1(z)/2$ by [the level bound](Aperanton/LevelOfTheSpinOneHalfOfSU2IsAtMostHalfTheTiltAndTheWalksThroughFreeLinks4D.lean#L213).
The sum of its four face traces has conditional mean $2|H|R_1(z)$.
Taking expectations and using [the spatial square upper bound](Aperanton/LevelOfTheSpinOneHalfOfSU2IsAtMostHalfTheTiltAndTheWalksThroughFreeLinks4D.lean#L258)
proves the charge. The other runs retain their pointwise bounds.
This uses a single average and makes no independence assumption
about distinct staple sums.

### Exhausting the overlapping six- and eight-cycle pairs

For a cycle $i$ let $D_i(E)$ bound the squared $L^2$ norm of the
conditional trace mean after integrating selected runs in its allowed
edge set $E$. Minimize four times the squared products just proved,
allowing the singleton average once. The empty selection costs four.
For $f_i$ mutually free singletons on the cycle put
$V_i=1+3d^{f_i}$ with $d=.54$ at $k=1$, $.33382$ at $k=0$.
This bounds the second moment by $\chi^2=1+\chi_2$.
For a pair with common links, if the parity vectors of winding
numbers differ the covariance vanishes by the center flips.
Otherwise the squared covariance of the unweighted traces is at most
$$
 \min\{V_iV_j,\ D_i(i\setminus j)V_j,\ D_j(j\setminus i)V_i\}.
$$
Indeed a trace not using the integrated links is fixed under that
conditioning. Replace the other trace by its conditional mean and
apply Cauchy–Schwarz. For the variance of the mean given the whole
cycle exterior use $D_i(i)$ by the tower property. The weights are
$r^{n_i+n_j}$ for pairs and $r^{n_i}$ for those variances.

The counts below use **ordered** pairs. The last two columns bound
the total weighted squared covariances including both diagonal
and off-diagonal pairs in the indicated row.

| lengths | sharing a link | equal parity among these | $k=1$ upper | $k=0$ upper |
|---|---|---|---|---|
| 6,6 | 951040 | 352000 | .000227547 | .002558831 |
| 6,8 | 19518720 | 5361408 | .000033354 | .000744501 |
| 8,6 | 19518720 | 5361408 | .000033354 | .000744501 |
| 8,8 | 395220960 | 90073056 | .000010642 | .000503188 |

The resulting **proved** near-pair costs are at most $.000305$
and $.004552$ respectively. The conditional-mean costs are at most
$.0187$ and $.07086$. In particular applying (8) just on these
cycle features bounds their covariance Hilbert–Schmidt norms by
$.0292$ and $.1117$, since $h^2\le m+ch$ on this subset.

**Remaining test for III/master and the moment calculation.**
Let $m'$ count all ordered near pairs in the rest with **at least one**
choice outside these two cycle lists. In particular both mixed orders
remain. Let $s$ have its meaning from §7. The following suffice at
each fixed coupling with bounds over all cutoffs.

| level | sufficient remaining bound |
|---|---|
| 1 | $m'+.273s\le .0691189$ |
| 0 | $m'+.2448s\le .038028512$ |

For row zero use $.07086$ in place of $.1004$ in (8) and the
affine proof after (9). Its margin at zero still exceeds $.016$,
and its margin at $.2448$ is unchanged. The table subtracts the
near costs as well. Nonnegativity supplies $s+c\le x$.
Neither remaining inequality has been assumed to hold.
The terms left include longer walks, unions and spins above one half.

### A stronger test with the winding parities separated

Each spin assignment has three wrap parities, given by summing its
indices on the corresponding wrap bonds modulo two. Thus the entire
centered covariance splits into eight orthogonal blocks. Let $s_p$
bound the remaining conditional-mean sum within parity $p$, and put
$s_2=(\sum_p s_p^2)^{1/2}$. An aggregate remaining bound $s$ is also
a valid upper bound on the norm of the vector of actual sums, since
they are nonnegative. Use each of the following bounds simultaneously
at a fixed cutoff, then exhaust the spin coordinates as in (8).

For the listed six- and eight-cycles the bounds on the conditional-mean
sums grouped by the **number** of odd directions are

| level | zero | one | two | three | bound $b_*$ on the norm across eight parities |
|---|---|---|---|---|---|
| 1 | .016571 | .002034 | .000071 | 0 | .01662 |
| 0 | .043423 | .026894 | .000539 | 0 | .0462 |

Axis permutations divide each middle column equally between three
parities. The grouping by number of odd directions preserves the
symmetry used to count through one fixed bond. Let $c=.0187,.07086$
and $m_C=.000305,.004552$ in row order. Then
$$
 h^2\le m'+m_C+s_2 h+\min(c\theta,b_*h).
$$
Indeed with $\theta_p$ the operator norms of the residual blocks,
$\max_p\theta_p=\theta$ and $\sum_p\theta_p^2\le h^2$.
Apply the disjoint-pair estimate separately in each block, then
Cauchy–Schwarz across parities. This does not require independence
between parities.

The resulting sufficient bounds are
$$
\boxed{\begin{aligned}
  k=1\quad & m'+.2724s_2\le.069369472,\\
  k=0\quad & m'+.2428s_2\le.04318248 .
\end{aligned}}                                                     \tag{11}
$$
To check them set $x=.2724,.2428$ respectively. Each right side is
$x^2-b_*x-m_C$. Thus $h\le x$ by the quadratic inequality and
$x^2-h^2\ge(b_*x-c\theta)_+$. The upper bound for $H$ in §7 becomes
$(l_0+x)^2-(1+l_0/x)(b_*x-c\theta)_+$. Use the same lower affine
bound there with tangent point $.215,.158$ respectively. It suffices
to compare at $0,b_*x/c,x$. The strict margins all exceed $.00005$
as checked below. This strengthening retains the large operator norm
credit precisely when the full trace requires it.

## 9. Arithmetic and enumeration certificate

Run the following single block using Node with BigInt. The scale is
$10^{15}$. Bounds round outward. In $\Phi_m$ the successive ratios
after term 20 are at most $4/(21\cdot22)$, so $1/100$ of the last
term covers the omitted sum. The scalar check of $\exp(.155)$ bounds
the tail by the term of order six. The signed polynomial arithmetic
uses floor and ceiling separately. The printed decimals illustrate
the enclosing integers.

For the first enumeration, count simple cycles based at zero and
multiply by $64/(2n)$. For the pair enumeration, fix the directed
positive first bond at zero. Each undirected simple cycle using this
bond has exactly one such traversal. A pair sharing $h$ bonds is
therefore counted with multiplier $192/h$ by translations and
permutations of axes. The parity test is equality of the three wrap
parities. The integer 840 clears every possible divisor $1,\ldots,8$.
Small graph counts, bit masks and their sums use exact integers below
$2^{53}$. The product estimates use BigInt. The recursion either skips
the first available edge or takes an allowed consecutive run containing
it and deletes every conflicting edge. Its averaged cost uses the
singleton improvement at most once by recursing to the pointwise cost
when spent.

~~~js
'use strict'
const assert=require('node:assert/strict')
const S=10n**15n
const U=(x,y)=>(x+y-1n)/y
const v=x=>Number(x)/Number(S)
function phi(q,m=0){
 // Phi_m(q) = sum_j q^j / j!(m+j+1)!
 assert(0n<=q&&q<=4n*S)
 let den=1n
 for(let k=2;k<=m+1;k++)den*=BigInt(k)
 let l=S/den,r=U(S,den),L=l,H=r
 for(let j=1;j<=20;j++){
    let D=BigInt(j*(j+m+1))*S
    l=l*q/D;r=U(r*q,D);L+=l;H+=r
 }
 return [L,H+U(r,100n)]
}
function coeff(t,m){
 let q=t*t/S;assert.equal(t*t%S,0n)
 let [L,H]=phi(q,m)
 return [L*t**BigInt(m)/S**BigInt(m),U(H*t**BigInt(m),S**BigInt(m))]
}
function r(t,m){
 if(!m)return [S,S]
 let [a,b]=coeff(t,m),[c,d]=coeff(t,0)
 return [a*S/d,U(b*S,c)]
}
const B=(t,m)=>r(t,m).map((x,i)=>i?U(x**4n,S**3n):x**4n/S**3n)
const lo=48890n*S/100000n, hi=48892n*S/100000n
for(let [f,m,a,b] of [[B,4n,18000n,18010n],[r,1n,23525n,23527n]]){
 let L=f(m*lo,1)[0],H=f(m*hi,1)[1]
 console.log('r',v(L),v(H))
 assert(L>a*S/100000n&&H<b*S/100000n)
}
let c=Array.from({length:6},(_,i)=>BigInt(i+1)*B(4n*hi,i)[1])
console.log('c',c.map(v))
let C=[100000000n,36020000n,3730000n,151000n,2900n,28n].map(x=>x*S/100000000n)
const sum=a=>a.reduce((x,y)=>x+y,0n)
assert(c.every((x,i)=>x<=C[i]))
assert(49n*B(2n*S,6)[1]*10000000n*100n<99n*S)
assert(sum(C.map((x,i)=>BigInt(i+1)*x))+S/10000000n<2n*S)
function mul(a,b){
 let t=Array(a.length+b.length-1).fill(0n)
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)
   for(let m=Math.abs(i-j);m<=i+j;m+=2)t[m]+=a[i]*b[j]
 return t
}
for(let [d,Uppm] of [[3,[1409000,630000,180000,35000,4600]],[4,[1881400,1005941,373000]]]){
 let a=c
 for(let i=1;i<d;i++)a=mul(a,c)
 let w=Uppm.map((x,i)=>U(a[i],BigInt(i+1)*S**BigInt(d-1))+32n*S/10000000n)
 console.log('aligned',d,w.map(v))
 assert(w.every((x,i)=>x<BigInt(Uppm[i])*S/1000000n))
}
function cube(t,k){
 let A=Array.from({length:8},()=>Array(8).fill(0n))
 for(let i=0;i<8;i++)for(let a=0;a<k;a++)A[i][i^(1<<a)]=2n*t
 let product=S
 for(let i=0;i<8;i++){
    let q=U(sum(A[i].slice(i+1).map(x=>x*x)),S)
    let [l,h]=phi(q)
    product=U(product*h,S)
    let p=U(phi(q,1)[1]*S,l)
    for(let j=i+1;j<8;j++)for(let h=j+1;h<8;h++)
      A[j][h]+=U(p*A[i][j]*A[i][h],S*S)
 }
 return U(product*S**24n,phi(t*t/S)[0]**24n)
}
for(let [t,b] of [[40n,237n],[49n,721n]]){
 let a=[0,1,2,3].map(k=>cube(t*S/100n,k))
 let h=U(a[0]+3n*a[1]+3n*a[2]+a[3],8n)
 console.log('projection',a.map(v),v(h))
 assert(h<b*S/100n)
}
for(let [b,c] of [[47n,785n]]){
 let p=b*64800n/100n,q=b*c*10n-(90000n)
 assert(q>0n && 180100n**2n<4n*p*q)
}
let a=[0,47,24,5,1,100,100,100].map(x=>BigInt(x)*S/100n)
for(let n of [3n,4n]){
 let D=S-S/10000000n,F=2003n*S/10000000n,G=C[2]+3n*S/10000000n
 for(let j=1;j<=7;j++){
   let x=BigInt(j+1)*a[j]**n
   D-=U(x*(C[j]||0n),S**n)
   F+=U(x*((C[j-1]||0n)+(C[j+1]||0n)-(j===1?1296n*S/10000n:0n)),S**n)
   G+=U(x*((C[j-2]||0n)+(C[j]||0n)+(C[j+2]||0n)),S**n)
 }
 console.log('conditional',v(D),v(F)/v(D),v(G)/v(D))
 assert(D>0n&&F*1000n<D*(n===3n?221n:96n))
 if(n===4n)assert(G*1000n<D*96n)
}
assert(B(4n*lo,1)[0]>180063n*S/1000000n && B(4n*hi,1)[1]<180077n*S/1000000n)
assert(3n*B(4n*lo,2)[0]>372n*S/10000n)
for(let i=0n;i<4000n;i++){
 let x=i*S/1000n,X=x+S/1000n,t=x*x/(2n*S)-2n*S,T=X*X/(2n*S)-2n*S
 let q=t>0n?t:T<0n?-T:0n,z=q*q/S
 let D=6373n*S/10000n+6484n*x*x/(100000n*S)
   +482n*(12n*S+2n*(z-T))/300000n+112n*q/10000n
   +138n*(36n*S+2n*z)/900000n
 let b=16451n*S/100000n+U(779n*X*X,100000n*S),g=15568n*S/1000000n
 let room=55n*D/100n-989n*S/10000n
 assert(10n*D>7n*S && room>0n)
 assert(4n*b*b*X*X*S*S-(2n*b*g-4n*g*g)*x**4n<4n*room*room*S**4n)
}
console.log('4000 subintervals OK')
function rings(L=4){
const V=L**3,S=Array.from({length:V},(_,i)=>i),axes=[0,1,2]
function next(x,i){let d=L**i;return x+d-(Math.floor(x/d)%L===L-1?d*L:0)}
let P=[],lines=[]
for(let x of S)for(let a of axes){
 for(let b=a+1;b<3;b++)P.push([3*x+a,3*next(x,a)+b,3*next(x,b)+a,3*x+b])
 if(Math.floor(x/(L**a))%L===0){let z=x;lines.push(Array.from({length:L},()=>{let l=3*z+a;z=next(z,a);return l}))}
}
let near=Array.from({length:3*V},(_,i)=>new Set(P.filter(p=>p.includes(i)).flat()))
function counts(p,q){let y=[0,0,0,0]
 for(let e of p)for(let f of q){
  if(e===f)y[0]++
  else if(e.some(i=>f.includes(i)))y[1]++
  else if(e.some(i=>f.some(j=>near[i].has(j))))y[2]++
  else y[3]++
 }
 return y
}
return {P,lines,near,counts}
}
const {near,counts,P,lines}=rings()
assert.deepEqual(counts(P,P).slice(0,2),[192,2304])
for(let i=0;i<3;i++){
 let p=lines.filter(e=>e[0]%3===i)
 assert.deepEqual(counts(p,p),[16,0,64,176])
}
function count(n){
 const c=Array(n+1).fill(0),seen=new Set([0]),edges=[]
 function visit(v){
   for(let i=0;i<3;i++)for(let s of [-1,1]){
     let d=4**i,w=v+d*s
     if((Math.floor(v/d)%4)===(s<0?0:3))w-=4*s*d
     if(seen.has(w)&&!(w===0&&edges.length===n-1))continue
     edges.push(3*(s<0?w:v)+i)
     if(edges.length===n){
       if(w===0){
        let best=0
        function add(j,active){
          if(active.length+n-j<=best)return
          if(j===n){best=active.length;return}
          if(!active.some(x=>near[x].has(edges[j])))add(j+1,[...active,edges[j]])
          add(j+1,active)
        }
        add(0,[]);c[best]++
       }
     }else{seen.add(w);visit(w);seen.delete(w)}
     edges.pop()
   }
 }
 visit(0)
 return c.map(x=>x*64/(2*n))
}

assert.deepEqual(count(4),[0,192,0,0,48])
assert.deepEqual(count(6),[0,0,1152,256,1152,0,0])
assert.deepEqual(count(8),[0,0,0,8448,23712,7680,0,0,0])
console.log('cycles OK')
const z6=1000000n
const Q=x=>BigInt(x)*S/z6
const f=(...xs)=>xs.reduce((x,y)=>x*y,1n)/S**BigInt(xs.length-1)
const up=(...xs)=>U(xs.reduce((x,y)=>x*y,1n),S**BigInt(xs.length-1))
const power=(x,n)=>up(...Array(n).fill(x))
let p=Q(180063),p2=Q(180077),g=Q(15568)
assert(8n*f(p,p,p)>3n*g&&8n*power(p2,3)<3n*Q(15572))
assert(2n*S-Q(1881400)+16n*f(p,p)>Q(637300))
assert(2n*f(p,p)>Q(64840))
assert(Q(1005941)-4n*p-32n*f(p,p,p)<Q(98900))
assert(f(Q(37200),2n*p,2n*p)>Q(4820))
assert(256n*f(p,p,p,p)>24n*Q(11200)&&f(Q(37200),Q(37200))>Q(1380))
let X=Q(155000),term=S,H=S
for(let i=1n;i<=6n;i++){
 term=U(term*X,i*S);H+=term
}
assert(H+term<Q(1168000))
assert((S+Q(87000))**2n>Q(1168000)*(S+f(Q(87000),Q(87000))))
let e=Q(77500)
assert(24n*e+12n*f(e,e)+4n*f(e,e,e)+f(e,e,e,e)>24n*Q(80580))
let V=Q(180000)
assert(12n*f(V,V)>f(Q(164000),Q(2370000)))
assert(12n*f(Q(235250),Q(235250))>f(Q(92000),Q(7210000)))
let t0=240n*f(V,V,V,V)+1280n*f(V,V,V,V,V,V)
assert(f(t0,t0)>Q(87300))
let Y=Q(17900000),W=Q(967000),b0=Q(550000)
assert(f(Y,Y)>192n*up(W,W)+2304n*up(Q(221000),Q(221000),W)+192n*up(Q(96000),Q(96000),Y))
assert(2n*power(b0,4)<Q(184000)&&3n*power(Q(540000),4)<Q(260000))
let t1=Q(1260000),t2=Q(184000)
assert(48n*(up(t1,t1)+4n*up(t1,t2,t2)+11n*power(t2,4))<86n*S)
assert(up(power(Q(180100),8),f(Y,Y)+86n*S)<f(Q(21500),Q(21500)))
let cost=0n
for(let n of [6,8])count(n).forEach((k,i)=>{
 if(k>0)cost+=4n*BigInt(k)*up(power(Q(180100),n),power(b0,2*i))
})
console.log('cycle cost upper',v(cost))
assert(cost<Q(18700))
for(let row of [[1026000,21500,18700,273000,215000,370,330,180000,269000],
                 [1130000,78200,70860,244800,244800,16000,54,235250,242000],
                 [1130000,78200,100400,244800,244800,26500,54,235250,242000]]){
 let [a,l,c,x,b,h0,h1,r,j]=row.map(Q)
 assert(S+768n*f(r,r,r,r,r,r)>=a)
 assert(up(l+j,l+j)<f(Q(80400),a,a))
 let d=f(a,a)
 assert(power(x,4)<f(Q(6000),d,d))
 for(let y of [0n,x]){
   let gain=4n*b**3n*y-3n*b**4n
   let base=(Q(80580)*d-(l+x)**2n-(y?h1:h0)*S)*d*x
   assert(100n*base*S+53n*gain*x+100n*c*(x+l)*(x-y)*S*d>0n)
 }
}
console.log('credit OK')
// Two consecutive sides of one face, uniform in the three exterior staples per link.
{
const M=3n*hi
function floor(x,y){return x<0n?-U(-x,y):x/y}
const pt=x=>[x*S,x*S]
const zero=pt(0n)
const add=([a,b],[c,d])=>[a+c,b+d]
const neg=([x,y])=>[-y,-x]
function mul([a,b],[c,d]){
 let L=[a*c,a*d,b*c,b*d],x=L.reduce((s,t)=>s<t?s:t),y=L.reduce((s,t)=>s>t?s:t)
 return [floor(x,S),-floor(-y,S)]
}
const plus=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||zero,b[i]||zero))
const sc=(a,x)=>a.map(y=>mul(y,x))
const sq=a=>a.reduce((s,x,i)=>plus(s,Array(i).fill(zero).concat(sc(a,x))),[])
const gap=a=>a[0][0]-sum(a.slice(1).map(([l,h])=>-l>h?-l:h))
for(let B=lo;B<=hi;B+=S/200000n){
let Z=[],P=[],Q=[],old=[],u=[pt(1n)]
let cap=[476890n*S/1000000n,476890n*S/1000000n]
for(let m=0;m<=7;m++){
 let X=r(M,m),a=mul(pt(BigInt(m+1)),mul(X,X)),R=r(B,m),b=mul(a,R)
 let j=BigInt(m)*S*S,k=2n*B
 let p=mul(a,add(r(B,m+1),mul(R,[j/k,U(j,k)])))
 let q=mul(b,[S*S/k,U(S*S,k)])
 Z=plus(Z,sc(u,b));P=plus(P,sc(u,p))
 Q=plus(Q,sc(u.slice(1).map((z,i)=>mul(z,pt(BigInt(i+1)))),q))
 let H=plus(plus(sq(sc(Z,cap)),sq(P).map(neg)),plus(sq(Q).map(neg),[zero,zero,...sq(Q)]))
 if(m===7)console.log('prefix',v(B),v(gap(Z)),v(gap(H)))
 assert(gap(Z)>65n*S/100n && gap(H)>8n*S/1000000n)
 if(m===7 && B===hi){
   const low=sum(P.map(u=>u[0])),high=sum(Z.map(u=>u[1]))
   assert(1000000n*low-476880n*high>5n*S)
   console.log('aligned lower check passed')
 }
 ;[old,u]=[u,plus([zero,...sc(u,pt(2n))],old.map(neg))]
}
}
assert(81n*r(M,8)[1]**2n*20n*10000000n<19n*S*S)
assert(20n*M*M<81n*S*S)
}
{
// All simple cycles through the fixed positive x link at zero, once each.
function through(n){
 let out=[],used=new Set([0,1]),link=[0]
 function dfs(v,parity){
  for(let i=0;i<3;i++)for(let s of [-1,1]){
   let d=4**i,w=v+s*d,c=parity
   if(Math.floor(v/d)%4===(s<0?0:3)){w-=s*4*d;c^=1<<i}
   let last=link.length===n-1
   if(last?w!==0:used.has(w))continue
   link.push(3*(s<0?w:v)+i)
   if(last)out.push({n,c,L:link.slice()})
   else{used.add(w);dfs(w,c);used.delete(w)}
   link.pop()
  }
 }
 dfs(1,0)
 return out
}
assert(r(4n*hi,1)[1]<Q(651430)&&r(4n*hi,2)[1]<Q(333820))
let cycles=[...through(6),...through(8)]
assert.equal(cycles.length,1740)
function prepare(a){
 let {L,n}=a,M=1<<n
 let pairs=Array(M).fill(0),groups=Array.from({length:n},()=>[])
 a.full=M-1;a.pos=Array(192).fill(0)
 for(let i=0;i<n;i++){
   a.pos[L[i]]=1<<i
   pairs[1<<i]=L.reduce((w,e,j)=>near[L[i]].has(e)?w|(1<<j):w,0)
 }
 for(let i=0;i<n;i++)for(let j=1;j<=3;j++){
   let run=Array.from({length:j},(_,k)=>L[(i+k)%n])
   if(j>1&&!P.some(p=>run.every(e=>p.includes(e))))continue
   let m=run.reduce((z,e)=>z|a.pos[e],0),forbid=run.reduce((z,e)=>z|pairs[a.pos[e]],0)
   groups[31-Math.clz32(m&-m)].push([m,forbid,j])
 }
 a.groups=groups
}
cycles.forEach(prepare)
for(let k of [1,0]){
 let coeff=k?Q(180100):Q(235270),adj=k?Q(540000):Q(333820)
 let rates=k?[S,Q(550000)]:[S,Q(651430),Q(476900),Q(380000)]
 for(let a of cycles){
   let {n,groups,full}=a,cost=[S],free=[0],avg=[S]
   for(let m=1;m<=full;m++){
     let bit=m&-m,best=cost[m^bit],mean=avg[m^bit],f=free[m^bit]
     for(let [run,forbid,j] of groups[31-Math.clz32(bit)]){
       if(j>=rates.length||(m&run)!==run)continue
       let z=up(rates[j],cost[m&~forbid])
       if(z<best)best=z
       let val=up(rates[j],rates[j],avg[m&~forbid])
       if(val<mean)mean=val
       if(!k && j===1){
         let u=cost[m&~forbid],avg1=up(hi,Q(635300),u,u)
         if(avg1<mean)mean=avg1
       }
       if(j===1)f=Math.max(f,1+free[m&~forbid])
     }
     cost.push(best);avg.push(mean);free.push(f)
   }
   a.cost=avg.map(x=>4n*x)
   a.v=S+3n*power(adj,free[full])
 }
 let m=0n,c=0n,by=[0n,0n,0n,0n]
 for(let i of [6,8]){
   let A=cycles.filter(a=>a.n===i)
   c+=U(sum(A.map(a=>a.cost[a.full]))*192n*coeff**BigInt(i),BigInt(i)*S**BigInt(i))
   for(let d=0;d<4;d++){
     let sub=A.filter(a=>a.c.toString(2).split('1').length-1===d)
     by[d]+=U(sum(sub.map(a=>a.cost[a.full]))*192n*coeff**BigInt(i),BigInt(i)*S**BigInt(i))
   }
   for(let j of [6,8]){
    let B=cycles.filter(a=>a.n===j)
    let accum=0n,pop=0,compatible=0
    for(let a of A)for(let b of B){
      let ma=0,mb=0,h=0
      for(let z=0;z<i;z++){
       let p=b.pos[a.L[z]]
       if(p){h++;ma|=1<<z;mb|=p}
      }
      let mult=192*840/h
      pop+=mult
      if(a.c!==b.c)continue
      compatible+=mult
      let x=a.v*b.v,y=a.cost[a.full^ma]*b.v,z=b.cost[b.full^mb]*a.v
      accum+=BigInt(mult)*(x<y?(x<z?x:z):(y<z?y:z))
    }
    let s=U(accum*coeff**BigInt(i+j),840n*S**BigInt(i+j+1))
    let row=i===6&&j===6?[951040,352000,227547,2558831]:
      i===8&&j===8?[395220960,90073056,10642,503188]:
        [19518720,5361408,33354,744501]
    assert(pop===840*row[0]&&compatible===840*row[1])
    assert(s<BigInt(row[k?2:3])*S/1000000000n)
    console.log(k,i,j,pop/840,compatible/840,v(s))
    m+=s
   }
 }
 let paid=k?Q(305):Q(4552),charge=k?Q(18700):Q(70860)
 let limit=k?Q(29200):Q(111700),x=k?Q(273000):Q(244800)
 assert(m<paid&&c<charge&&limit*limit>paid*S+charge*limit)
 assert(x*(x-charge)-paid*S===(k?69118900n:38028512n)*S*S/1000000000n)
 let bounds=(k?[16571,2034,71,0]:[43423,26894,539,0]).map(Q)
 assert(by.every((t,i)=>t<=bounds[i]))
 let [L,A,B,X,P]=(k?[21500,1026000,16620,272400,215000]:
                   [78200,1130000,46200,242800,158000]).map(Q)
 assert(3n*bounds[0]**2n+bounds[1]**2n+bounds[2]**2n<3n*B*B)
 assert(X*(X-B)-paid*S===(k?69369472n:43182480n)*S*S/1000000000n)
 let d=f(A,A)
 for(let y of [0n,B*X,charge*X]){
    // y/charge is theta in scaled units
    let base=(Q(80580)*d-(L+X)**2n-Q(50)*S)*d*X
    let gain=4n*P**3n*y-3n*P**4n*charge
    let rem=B*X>y?B*X-y:0n
    assert(100n*base*S*charge+53n*gain*X+100n*(L+X)*rem*S*d*charge>0n)
 }
 console.log('totals',k,v(m),v(c),by.map(v))
}
}
~~~

## 10. Returning to root 2878 and the common auxiliary time

In the [one-box equivalence](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L142)
the relevant identity, including at $k=0$, is
$$
 W_N=A_{k+1}(N)-A_k(2N),\qquad A_{k+1}(N)-W_N=A_k(2N).
$$
Thus §5 or §8 at $L=2$ would take **$N=1$** in that equivalence
and produce a positive side with defect at most $1/80$. This requires
Wilson reachability and no prior cold box at level $k+1$. Neither
$A_k(1)$ from §3 nor $W_1$ by itself is the test. There is no
invocation of separated seams at $N=1$.

For the [cofinal signed test](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L183)
at a single level one **does** need coldness at $k+1$.
For $k=1$ the [paper bound for level two](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L346)
supplies this on all of $I$. For $k=0$ this argument still needs
level one. The obstruction at $A_1(1)$ says nothing against a
level-one box elsewhere. At fixed $\beta\ge0$ the [all-level
premise](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L463)
is
$$
 \forall k\in\mathbb N\ \exists\ell<31/200\ \forall M\in\mathbb N\
 \exists N\ge M,\quad N>0,\qquad W_N\ge-\ell .
$$
Here the cold tail enables descent. For [unbounded cold settings](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L475)
prepend every real lower bound and then some nonnegative coupling at
least that large. No part of this calculation extends $I$ to those
couplings.

Keep the [four actual seam laws and errors](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L65).
The rows $(j,q,L)$ are $(k+1,1,N),(k+1,2,N),(k,1,2N),(k,2,2N)$,
with $a_i=2,-1,-2,1$ respectively. For even $N\ge6$ each probability
law uses its own normalization of product Haar times
$\exp(y_j\sum_P c_P s_j(U_P))$, $y_0=\beta$, $y_{j>0}=1$.
Multipliers $\tau,u$ act on temporal faces starting at $L-1,L/2-1$
modulo $L$, respectively. All others are one. Single-face scalars
cancel in the periodic ratio by counts and in the centered seam
derivatives by centering, including at the endpoints $\tau,u=0,1$.
Write $F_i,G_i$ for the centered sums $y_j\sum s_j$ on these seams,
without area division. Each $K_i=P_eP_oP_e$ uses that row's own
conditional projections by parity of time of origin.
At sufficiently large even sides keep
$$
 d_N=\lfloor(N/2-2)/2\rfloor,\quad
 n_N=\lfloor(d_N+1)^2/(5\log N)\rfloor,\qquad
 B_N=\int_{[0,1]^2}\sum_i a_i\langle K_i^{n_N}F_i,G_i\rangle .
$$
With $x_j=|y_j|\operatorname{osc}(s_j)/2$, $X=32x_{k+1}+256x_k$,
the earlier comparison gives $|B_N-W_N|\le24X/N^2$.
The adverse-minus-retained filtered band at $144\log^2 N/N^2$
equals $-W_N+O_{\beta,k}(N^{-3})$. Hence a fixed positive margin
$B_N>-31/200+\delta$ on cofinal even sides would suffice for the
signed premise at that $\beta,k$. The margin may depend on both.

For the original ordered one-link sweep $T_i$ on each row, in the
[original order](SignedSeamSpectrumAndTheCriticalWilsonWindow4D.md#L100),
put $H_i=q_i(2L_i)^3$, $p_i=4L_i H_i$. Then
$$
 \left|\int_{[0,1]^2}\sum_i a_i
     \langle F_i-T_i^R F_i,G_i\rangle-W_N\right|
 \le\sum_i 6|a_i|H_i x_{j_i}(1-e^{-12x_{j_i}p_i})^{R/2}.
$$
Take a common sufficiently late $R$ after fixing the side. This
endpoint estimate does not equate $R$ to $n_N$. The [separate
grouped-return theorem](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L490)
first fixes a nonnegative coupling bound, then one level count,
then each coupling in the closed interval and each lower level,
a strict allowance, cofinal positive sides, a continuous majorant per
side with the prescribed integral, each interior seam pair and
cofinally many common rounds. No such majorant has been inferred.

The bounds in this note settle the smallest box adversely and remove
the listed near pairs from the side-two calculation. The two residual
rows of §8 still need estimates in the interacting spatial measure.
