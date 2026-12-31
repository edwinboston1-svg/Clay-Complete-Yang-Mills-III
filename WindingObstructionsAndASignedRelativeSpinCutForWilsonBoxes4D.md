# Winding obstructions and a signed relative spin cutoff for Wilson boxes

Paper results on III/master following c2ca0f73cb. Section 6 contains
the integer checks. The law throughout is the original four-dimensional
fundamental SU(2) Wilson law with weight $\exp(\beta\Re\operatorname{tr})$
per plaquette and product probability Haar before normalization.
This file has no new Lean declarations.

* On the spatial $4^3$ slice, the [equation (11)](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L747)
  quantity through degree ten is below $.023139$ on the whole interval
  $0\le\beta\le1/2$.
* On the same slice the full numerical test (11) fails at every
  $\beta\ge .990$. The two older residual allowances already fail
  at $.891$ and $.911$ respectively and above. This is a lower bound
  on the actual near sum.
* For a full torus of side $S=2L\ge4$ the physical defect satisfies
  $A_0(L)<31/200\ \Rightarrow\ \beta<3S$. For $S=4$ this improves
  to $\beta<9$. This separate obstruction uses the periodic transfer
  spectrum and winding fields in the three transverse directions.
* At every $\beta\ge0$ and every such $S$ the last section before
  the certificate gives a signed estimate for a relative spin
  truncation, retaining the full-box term. A finite link cutoff of
  order $\log(S(1+\beta))+\sqrt{\beta\log(S(1+\beta))}$ suffices for
  a fixed small absolute error in the defect. The size of the
  resulting finite transfer ratio is still a dynamical question.

## 1. Extension of the degree-ten calculation

Use the [normalizations and ordered pairs](SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md#L26)
on the original spatial probability $\pi$. In particular the temporal
weight is normalized to $v_\beta=\exp(\beta\chi)/Z(\beta)$,
$\chi=\Re\operatorname{tr}$ and
$R_m(t)=\int v_t\chi_m/(m+1)$. The transfer cutoff leaves $\pi$
unchanged. We rederive all conditional constants needed here on
$[0,1/2]$.

For a run of $n=2,3,4$ sides of a single face, delete the face.
The conditional laws of its selected links then factor with radial
parameters $A_i\le3\beta$. The product law along the run is a
translate of a central convolution. For the restored face take
[the two-side gradient calculation](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L556)
with the change
$$
 a_j=(j+1)R_j(3/2)^n .
$$
Indeed the actual factor is $(j+1)\prod_i R_j(A_i)$ and its ratio
to $a_j$ decreases from one. Put $z$ equal to the dot product of
the quaternion directions of the translation and of the restoring
tilt. For the prefixes through $J\le7$ write
$$
 \begin{aligned}
 Z_J&=\sum_{j\le J}a_j R_j(t)U_j(z),\\
 P_J&=\sum_{j\le J}a_j\left(R_{j+1}(t)+jR_j(t)/(2t)\right)U_j(z),\\
 Q_J&=\sum_{j\le J}a_jR_j(t)U'_j(z)/(2t).
 \end{aligned}
$$
The mass is $Z_J$ and the squared vector norm is $P_J^2+(1-z^2)Q_J^2$,
after division of both integrals by the normalization of the
restoring exponential. These follow by differentiating the
unnormalized tilt. With $G(p)$ the constant coefficient minus the
absolute sum of the others, the calculation at $t=i/1000$ for
$1\le i\le500$ gives
$$
 G(Z_J)\ge1/2,\quad
 G(c_n^2 Z_J^2-P_J^2-(1-z^2)Q_J^2)\ge10^{-6},
 \qquad(c_2,c_3,c_4)=(.486,.387,.327).
$$
The actual mass-vector pair through seven is a convex combination
of the prefix pairs using the successive ratio differences. The
uniform density tail is at most
$81R_8(3/2)^2/(1-1/20)<10^{-7}$. The derivative of the normalized
quaternion mean in the restoring parameter alone has norm at most
two by covariance. Hold the original $A_i$ fixed while moving to
a grid point at distance at most $.001$, including at zero. This
gives the bounds $.489,.390,.330$ respectively.

For the all-square variance saving one also needs the fundamental
trace mean of a restored square to be nonnegative. The parallel
component of the vector has constant-index contribution
$R_1(\beta)\ge .48\beta$. For $j\ge1$ use
$R_{j+1}(\beta)+jR_j(\beta)/(2\beta)\le 7/24$ from
$R_j(\beta)\le\beta^j/(j+1)!$. The sum of the other absolute density
coefficients including the character bounds is at most
$$
 \sum_{j\ge1}(j+1)^2 R_j(3\beta)^4
 \le \frac{4(3\beta/2)(.568)^3}{1-9/64}.
$$
Indeed $R_1(3/2)<.568$ and the successive summand ratio is at most
$(3/2)^4/((j+1)^2(j+2)^2)$. Multiplying by $7/24$ costs less than
$.48\beta$. The zero endpoint follows directly by Haar integration.

For singletons use $b=.65805$ and $d=.34196$ for the fundamental
and adjoint norms, and $R_1(\beta)\le.24020$, $R_2(\beta)\le.03923$.
The [opposite-link calculation](SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md#L213)
uses the following new upper levels and slopes at $B=1/2$.

| available opposite bonds | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| upper squared level | .433100 | .407 | .380 | .353 | .327 |
| slope | 0 | .013905 | .015927 | .018107 | .020370 |

When only one averaging gain is taken, bound every other factor
pointwise and use the last column for that singleton. This avoids
any reliance on a narrower-window square average. The class and
mask sums are recomputed in §6. They give
$$
 \begin{aligned}
 m'_{\le8}&<.007199,&m_{=10}&<.004921,\\
 s_{2,\le10}&<.045380,&s_{=10}&<.007680,\\
 m'_{\le10}+.2428s_{2,\le10}&<.023139,&
 m_{=10}+.2428s_{=10}&<.006786 .
 \end{aligned}
$$
These are bounds on the indicated sums. The other inputs to the
full cold-box implication in (11) retain their original domains.

## 2. A diagonal obstruction on the actual measure

On the $4^3$ slice let $C$ be a simple fundamental cycle with nonzero
winding parity. Its trace has mean zero by a center flip. If $f$
of its links are mutually free, conditioning on the others gives
$$
 \operatorname{Var}_\pi\chi_C=\mathbb E_\pi\chi_C^2
 \ge 1-R_2(4\beta)^f .
$$
Indeed $\chi^2=1+\chi_2$. The conditional adjoint mean is a scalar
in $[0,R_2(4\beta)^f]$ times a rotation, whose trace is at least
$-1$. The normalized feature is $R_1(\beta)^{n/2}\chi_C$. Each
diagonal squared covariance is nonnegative, and these diagonal pairs
are included in $m_{10}$ for degrees $n=10,12,14$. Consequently
$$
 m_{10}(K_M)\ge
 \sum_{n,f}\frac{192}{n}\,b_{nf}\,
 R_1(\beta)^{2n}(1-R_2(4\beta)^f)^2,\qquad M\ge1.                   \tag{2}
$$
The counts $b_{nf}$ are through the positive first bond with at least
one odd winding direction. They start at $f=4$ in each row.

| $n$ | counts in order of increasing maximum free size |
|---|---|
| 10 | 1320, 19240, 7460, 320 |
| 12 | 252, 54168, 393152, 183024, 8892, 32 |
| 14 | 0, 10696, 1527344, 7428624, 3586856, 271936, 1792 |

Section 6 enumerates them independently by simple walks. For each
closed interval of width $.001$ take the smaller endpoint in $R_1$
and the larger in $R_2$. The positive series ratios
$u_j(t)=t/(j+1+t u_{j+1}(t))$ are bracketed from $u_{81}\in[0,1]$.
The lower bounds on (2) for intervals ending at five are respectively
$.007609$, $.011156$ and $.046202$ when starting at $.891$, $.911$
and $.990$. For $\beta\ge5$ take the 48 straight windings with
index three, degree twelve. These have zero mean by center symmetry,
and $\chi_3^2=1+\chi_2+\chi_4+\chi_6$ has mean at least one by
[the winding projection proof](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L83)
with each even representation in turn. Thus for $M\ge3$ the lower
bound $48R_3(5)^8>.09488$ applies.

In particular the [earlier absolute allowances](TwoSidedConditionalCovariancesOfAllWilsonSpinsThroughDegreeEight4D.md#L257)
$.007459$ and $.010951$ fail respectively from $.891$ and $.911$
upward. The numerical left side of the original (11) exceeds $.04318248$
for every $\beta\ge.990$ at every link cutoff at least three with
the displayed degrees included. The obstruction uses exact positive
diagonal terms of a centered covariance. It does not bound the
periodic ratio from below. The next calculation addresses that ratio.

## 3. A necessary side bound from the transverse Fourier modes

Take the full four-torus with all periods $S=2L\ge4$ and
$\beta>0$. Let $T$ be its positive one-step spatial transfer in
one direction. The two periods in the test are $L$ and $2L$.
Write
$$
 A=A_0(L)=2\log\operatorname{Tr}T^L-\log\operatorname{Tr}T^{2L}.
$$
We prove
$$
 \boxed{ A<31/200 \ \Longrightarrow\ \beta<3S,\qquad
          S=4,\ A<31/200\ \Longrightarrow\ \beta<9.}             \tag{3}
$$

Let $Y(x)$ be the fundamental trace around a straight winding in
one fixed direction, indexed by the three transverse coordinates
$x$. Its mean is zero and $\mathbb E Y^2\ge1$ by the center and
the winding argument of §2, on the **full** torus. Write
$C(x)=\mathbb E Y(0)Y(x)$ and $\widehat C(p)$ for its unnormalized
discrete Fourier sum. All Fourier coefficients are nonnegative.
For $J$ a real linear combination of parallel line traces in a
single plane perpendicular to one transverse axis, with coefficients
$a$, let primes denote translation by one in that axis. Then
$$
 \mathbb E(J-J')^2\le D\sum_i a_i^2,\qquad D=(1+2/\beta)^S-1.        \tag{4}
$$
Use [the one-step feature inequality](ThePositivePartInTheOpenWilsonSlabTest4D.md#L111)
with a sharper derivative count. For clarity, put $\lambda=2\beta$,
$u(X)=(\sqrt{\lambda^j/j!}\,X^{\otimes j})_{j\ge0}$ in the ambient
real coordinates of the spatial unit quaternions. The kernel across
one spacing with temporal links set to identity is
$k(X,Y)=\exp(\lambda X\cdot Y)$. With
$w(X)=(J(\partial_X/\lambda)-J(X))u(X)$, the product rule gives
$$
 \frac{\langle w(X),w(Y)\rangle}{k(X,Y)}
  =-(J(X)-J(Y))^2+
   \sum_{j\ge1}\frac{\lambda^{-j}}{j!}
             \langle\nabla^j J(X),\nabla^j J(Y)\rangle .
$$
The integral of the numerator on the left against the remaining
kernel is nonnegative. That kernel is a positive transfer power
with the missing spatial weights restored and is gauge invariant at
both ends. Thus on the right one can average the temporal links
again after replacing each derivative pairing by the half sum of
the two squared norms. Both squared norms and $J$ are invariant
under the ambient orthogonal gauge actions. The finite-order
derivatives of $u$ converge in norm on compact sets by factorial
decay. Dividing by the full partition gives the desired gradient
inequality.

For a fixed ordered list of $j$ distinct links of a line, choose basis
directions on the first $j-1$. The last coordinate occurs in a
linear functional of norm two, since all other quaternions in this
product have unit norm. The sum over the last four coordinates of
its square is **four**. The squared derivative norm for the list
is therefore $4^j$. The $j!\binom Sj$ lists and the disjoint
derivative supports of the parallel traces give (4).

### Nonzero frequencies

For a plane frequency, use coefficients of the unitary Fourier
transform on the $S^2$ lines. Apply (4) to the real and imaginary
parts and add. The transformed plane covariance at time separation
$t$ is the Fourier transform of $C$ in the two plane coordinates.
This is real by reflection symmetry. In a real transfer eigenbasis
the two real observables yield nonnegative multiples of
$q^t+q^{S-t}$ for $0\le q\le1$ by pairing both orders of the
eigenvalues, with $q$ the smaller divided by the larger. Terms
with two zero eigenvalues vanish. For $q=0$ use $0^0=1$.
The trace sums converge by the second moment at zero separation.

For a nonzero frequency $\omega=2\pi k/S$ the ratio of the Fourier
sum of one such profile to its mean squared first difference is
$$
 \frac{(1+q)(1-q^S)}
 {2(1-q^{S-1})\big((1-q)^2+q\lambda_\omega\big)},\qquad
 \lambda_\omega=2(1-\cos\omega).
$$
Indeed the difference is $2(1-q)(1-q^{S-1})$. Constant profiles
contribute zero to both quantities. The displayed ratio is at
most $2/\lambda_\omega$. After multiplication by $\lambda_\omega$
the largest possible value occurs at $\lambda_\omega=4$ and one
uses $1-q^S\le(1+q)(1-q^{S-1})$.

For any nonzero $p$ take the transverse axis with largest folded
frequency $r=\max_i\min(p_i,S-p_i)$. All three orientations have
the same law after relabeling. This proves
$$
 \widehat C(p)\le\frac{D}{2\sin^2(\pi r/S)}.
$$
There are $24r^2+2$ points of radius $1\le r<L$ and
$12L^2-6L+1$ at $L$. For $0<z\le\pi/2$,
$\csc^2 z\le z^{-2}+1-4/\pi^2$.
Indeed $\sin^3 z\ge z^3\cos z$ by differentiating the logarithm
of the ratio. After clearing positive factors, the derivative sign
is that of $z(1+2\cos^2 z)-3\sin z\cos z$, which starts at zero
and has derivative $4\sin z(\sin z-z\cos z)\ge0$. Thus
$\csc^2 z-z^{-2}$ increases to its right endpoint.
The sum of the shell counts divided by $r^2$ is below $12S$,
by $\sum_{r=1}^{L-1}r^{-2}<2$ and the smaller last shell.
Consequently
$$
 \frac1{S^3}\sum_{p\ne0}\widehat C(p)
 \le (1/2+4/\pi^2)D < .91D.
$$
For $S=4$ the exact shell bound is $(26+37/2)D/64=89D/128$.

### Zero frequency, with full-period normalization

Set $\rho_i=(\lambda_i(T)/\lambda_0(T))^L$ in decreasing order and
$R=\sum_{i>0}\rho_i$. By
[the exact ratio and its monotone lower bound](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L55),
$A<31/200$ implies $R<.09$. In particular the top eigenspace is
one-dimensional. A center flip on the chosen winding axis commutes
with $T$ and negates $J$, so the ground diagonal entry of $J$
vanishes.

Now let $J$ be the plane **average**. Put $V=\mathbb E J^2$ and
$C_L=\mathbb E[J J^{(L)}]$. The full denominator of the spectral
pairing is $\sum_i\rho_i^2$. The terms with exactly one top index
are at most $2R V$ because
$V=\sum_{ij}\rho_i^2 |J_{ij}|^2/\sum_i\rho_i^2$.
The remaining terms cost at most $4R^2$ since $|J|\le2$. Also
$V-C_L\le LD/(2S^2)$ by (4) and the profile inequality
$(1-q^L)^2\le L(1-q)(1-q^{2L-1})$.
The variance of the average over all planes is bounded by $V$ by
Jensen. Hence
$$
 \widehat C(0)/S^3\le V
 \le\frac{D/(4S)+4R^2}{1-2R}
 < .077D+.04 .
$$
Combining the frequencies gives $1\le C(0)<.987D+.04$. If
$\beta\ge3S$, then $D\le\exp(2/3)-1<.95$, a contradiction.
The latter scalar inequality follows by summing through order five
and bounding the remaining exponential series by its order-six term
times $1/(1-2/21)$. At $S=4$ use the exact nonzero shell bound
and $D\le(11/9)^4-1$ for $\beta\ge9$. This proves (3).

## 4. Replacement for the absolute overlap budget at large coupling

The unscaled diagonal in §2 is counted in an absolute feature
covariance norm. A relative spectral test can keep the common
dominant eigenvalue inside the subtraction at every interpolation
point. The following estimate has no small-coupling hypothesis.

Let $T_M$ keep all assignments with $m_e\le M$ and set $E=T-T_M$.
Both are positive by the [Gram expansion](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L177).
Use the **same full spatial probability** for both transfers, including
in all their powers. Define
$$
 \epsilon=3S^3\sum_{m>M}(m+1)^2 R_m(\beta)R_m(5\beta)^2,\qquad
 A_M=2\log\operatorname{Tr}T_M^L-\log\operatorname{Tr}T_M^{2L}.
$$
For each integer $p\ge2$ the Schatten norm satisfies
$$
 \|E\|_p\le\epsilon\|T\|_p .                                         \tag{5}
$$
Indeed for one bond marked at index $m$, sum all other indices.
The [two-end integration](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L123)
gives an absolute pointwise bound by the marked coefficient in
$\epsilon$ times the kernel at index zero on that bond. The latter
kernel is nonnegative. Integrate a cyclic product of $p$ marked
kernels and bound each of them this way. The zero-index operator
is below $T$ in positive operator order. Trace powers are monotone
by eigenvalue comparison. Finally $E$ is dominated in that order
by the sum over marks, and the Schatten triangle inequality gives
(5). All steps use the degree-six spatial lattice graph, valid for
$S\ge4$. There are $3S^3$ choices of the marked bond.

For $\epsilon<1$ we have
$$
 |A-A_M|\le 2L[-\log(1-\epsilon)],\qquad
 A^{1/L}\le A_M^{1/L}+2[-\log(1-\epsilon)].                         \tag{6}
$$
The first inequality follows because both
$\log(\|T\|_p/\|T_M\|_p)$ for $p=L,2L$ lie between zero and
$-\log(1-\epsilon)$, and they enter the defect with opposite signs.

For the second one put $V_s=T_M+sE$ for $0\le s\le1$. The
constant feature ensures nonzero denominators. In any eigenbasis
of $V_s$ let $t_i$ be its eigenvalues, $u_i=t_i^L/\operatorname{Tr}V_s^L$,
$P=\sum_i u_i^2$, $e_i=\langle i,Ei\rangle$ and $a(s)=-\log P$.
Differentiating **both traces** by cyclicity gives
$$
 a'(s)=\frac{2L}{\|V_s\|_L}
     \sum_i e_i u_i^{1-1/L}(1-u_i/P).                               \tag{7}
$$
There is no eigenvector derivative or commutation assumption.
The terms of largest $u_i$ are nonpositive since $\max u_i\ge P$.
The positive terms have total $u_i$ mass at most $1-P$.
By Jensen in the spectral measure of $E$,
$\sum e_i^L\le\operatorname{Tr}E^L$. Hölder after the signed subtraction
in (7) gives
$$
 a'(s)\le
 \frac{2L\epsilon}{1-(1-s)\epsilon}(1-e^{-a(s)})^{1-1/L}.
$$
Use $1-e^{-a}\le a$, differentiate $(a+\delta)^{1/L}$ with
$\delta>0$, integrate and send $\delta$ to zero. This proves (6)
including rank-one endpoints. For example on the original interval
at side four the [index-three relative bound](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L148)
is $.015263$. Thus **if** $A_3\le .13$ then
$\sqrt A\le\sqrt{.13}+2(.015263)/(1-.015263)<\sqrt{.155}$.
This last illustration is a test on the index-three transfer,
which still needs evaluation.

## 5. A uniform finite cutoff at the necessary growing sides

For any $0<\tau\le 1/2000$ put
$$
 h=\log\frac{6 S^4(8\beta+7)^3}{\tau},\qquad
 M=\left\lceil2h+\sqrt{4h^2+(8\beta+2)h}\right\rceil-1 .
$$
Then $\epsilon\le\tau/S$. To verify this for $t>0$ use the
[positive series ratios](SignedWilsonBandAndTheFirstBlockedLayer4D.md#L296).
Termwise differentiation and the adjacent series recurrence give
$$
 u_j'(t)=2-2u_j(t)^2-(2j+1)u_j(t)/t>0 .
$$
The sign follows also from twice the variance of the tilted coordinate
in the integral for $I_j(2t)/t^j$. Solving the quadratic inequality
and using $\operatorname{arsinh}x\ge x/(1+x)$ for $x\ge0$ yields
$$
 u_j(t)<\exp[-\operatorname{arsinh}((2j+1)/(4t))],\qquad
 R_m(t)\le \exp[-m(m+2)/(4t+2m+1)].
$$
The scalar inequality follows by integrating $1/\sqrt{1+x^2}$
on $[0,x]$. For $m\ge M+1$ the last exponent in absolute value
is at least $h+m/(8t+6)$ by splitting it in half. For the first
half use the increasing $m^2/(8t+4m+2)$ and the definition of $M$.
For the second use $(m+2)(8t+6)\ge8t+4m+2$.
Dropping $R_m(5\beta)^2\le1$, summing
$\sum_{m\ge0}(m+1)^2 z^m=(1+z)/(1-z)^3$ with
$z=e^{-1/(8\beta+6)}$ and using $(1-z)^{-1}\le8\beta+7$ gives
the claim. At zero coupling the omitted coefficients vanish directly.

Here is one concrete consequence at the original quantifiers.
For each **fixed** $\beta\ge0$, choose $\tau=1/2000$. A level-zero
cold box exists if and only if arbitrarily large even $L$ with
$S=2L>\beta/3$ have
$$
                 A_{M(\beta,S)}(L)<.154.                            \tag{8}
$$
In fact a single such test suffices in the reverse direction, by
(6) and $S[-\log(1-\tau/S)]<.001$. This feeds the
[one-box implication](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L142)
with $N=L/2$ and Wilson reachability. Conversely a cold box gives
[decay as the side increases](Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean#L118),
so the first estimate in (6) gives (8) on all sufficiently large
even $L$ for that fixed $\beta$. Taking $\beta$ unbounded would
require witnesses for arbitrarily large couplings. Neither the
small-coupling computation nor the restriction (3) supplies them.

This uses a finite-rank transfer with the exact spatial integrations.
It requires no sign assumption on the individual spin kernels, no
coldness assumption at the next level for the one-box implication,
and no identification of Hilbert spaces from different seam rows.
The distinct [cofinal signed-move comparison](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L1164)
keeps its four signs, auxiliary time and ordered-sweep endpoint.
No seam quantifier has been exchanged for a cutoff limit.

## 6. Reproducible arithmetic

Run the following block with Node beside
[the degree-ten certificate](SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md#L387)
at c2ca0f73cb. The program uses that enumeration with explicitly
changed constants. It checks each replacement occurs once. The
orientation and the mixed-order checks are retained. The first part
uses scale $10^{30}$, interval polynomial products with floor and
ceiling, and the series tail after term 48 as in the spin-tail
certificate. The histogram check uses the direct walk search with
the symmetry factors for the first appearance of the two other axes.
The final scalar tests check the numerical room in §3. The spectral
proofs are paper deductions.

~~~js
'use strict'
const assert=require('node:assert/strict')
const S=10n**30n
const U=(x,y)=>(x+y-1n)/y
const v=x=>Number(x)/Number(S)
function phi(q,m=0){
 // Phi_m(q) = sum_j q^j / j!(m+j+1)!
 assert(0n<=q&&q<=16n*S)
 let den=1n
 for(let k=2;k<=m+1;k++)den*=BigInt(k)
 let l=S/den,r=U(S,den),L=l,H=r
 for(let j=1;j<=48;j++){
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
const sum=a=>a.reduce((x,y)=>x+y,0n),hi=S/2n
assert(r(hi,1)[1]<2402n*S/10000n&&r(hi,2)[1]<3923n*S/100000n)
assert(r(4n*hi,1)[1]<65805n*S/100000n&&r(4n*hi,2)[1]<34196n*S/100000n)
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
for(let n of [2,3,4])for(let B=S/1000n;B<=hi;B+=S/1000n){
let Z=[],P=[],Q=[],old=[],u=[pt(1n)]
let u0=BigInt([0,0,486,387,327][n])*S/1000n,cap=[u0,u0]
for(let m=0;m<=7;m++){
 let X=r(M,m),a=mul(pt(BigInt(m+1)),mul(X,X)),R=r(B,m),b=mul(a,R)
 for(let i=2;i<n;i++)a=mul(a,X)
 b=mul(a,R)
 let j=BigInt(m)*S*S,k=2n*B
 let p=mul(a,add(r(B,m+1),mul(R,[j/k,U(j,k)])))
 let q=mul(b,[S*S/k,U(S*S,k)])
 Z=plus(Z,sc(u,b));P=plus(P,sc(u,p))
 Q=plus(Q,sc(u.slice(1).map((z,i)=>mul(z,pt(BigInt(i+1)))),q))
 let H=plus(plus(sq(sc(Z,cap)),sq(P).map(neg)),plus(sq(Q).map(neg),[zero,zero,...sq(Q)]))
 if(gap(Z)<S/2n||gap(H)<S/1000000n){console.log('bad',n,v(B),m,v(gap(H)));throw Error('prefix')}
 ;[old,u]=[u,plus([zero,...sc(u,pt(2n))],old.map(neg))]
}
}
assert(81n*r(M,8)[1]**2n*20n*10000000n<19n*S*S)
assert(20n*M*M<81n*S*S)
assert(r(M,1)[1]<568n*S/1000n)
assert(6n*568n**3n*7n*64n*100n<48n*1000n**3n*24n*55n)
const Q=x=>BigInt(x)*S/1000000n

function ratios(milli,n=3){
 let x=BigInt(milli)*S/1000n,l=0n,h=S,f=S,g=S
 for(let j=80;j>=1;j--){
   let k=BigInt(j+1)
   ;[l,h]=[x*S*S/(k*S*S+x*h),U(x*S*S,k*S*S+x*l)]
   if(j<=n){f=f*l/S;g=U(g*h,S)}
 }
 return [f,g]
}
const bins=[[1320,19240,7460,320],[252,54168,393152,183024,8892,32],[0,10696,1527344,7428624,3586856,271936,1792]]
const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i))
const move=(v,a,L)=>{
 let q=L**(a>>1),d=(a&1)?-1:1,u=Math.floor(v/q)%L
 return v+(u===(d>0?L-1:0)?(1-L)*d:d)*q
}
const parity=z=>Number(z%8>=4)+Number((z>>3)%8>=4)+Number((z>>6)>=4)
const faces=[]
const near=arr(192,i=>new Uint8Array(192))
for(let v=0;v<64;v++)for(let a=0;a<3;a++)for(let b=a+1;b<3;b++){
 let p=[v*3+a,move(v,2*a,4)*3+b,move(v,2*b,4)*3+a,v*3+b]
 faces.push(p)
 for(let x of p)for(let y of p)near[x][y]=1
}
function simple(n){
 let visits=new Uint8Array(64),L=[0],conf=new Int32Array(n)
 visits[0]=visits[1]=1
 let count=arr(4,()=>arr(n+1,()=>0)),total=0
 function free(mask){
   if(!mask)return 0
   let i=31-Math.clz32(mask)
   let a=1+free(mask&~conf[i])
   return (mask&conf[i])===(1<<i)?a:Math.max(a,free(mask^(1<<i)))
 }
 let dist=arr(64,v=>[v,v>>2,v>>4].reduce((s,x)=>s+Math.min(x%4,4-x%4),0))
 function go(v,z,rank=0,scale=1){
  for(let a=0;a<6;a++){
   let rankNext=rank,mult=scale
   if((a>>1)>rank){ if(a!==2*(rank+1))continue; rankNext++;mult*=2*(2-rank) }
   let w=move(v,a,4),rem=n-L.length-1
   if(rem<dist[w]||(rem>0&&visits[w]))continue
   let y=move(z,a,8)
   L.push(3*(a%2?w:v)+(a>>1))
   if(!rem){
     for(let i=0;i<n;i++){
       let m=1<<i
       for(let j=0;j<i;j++)if(near[L[i]][L[j]])m|=1<<j
       conf[i]=m
     }
     count[parity(y)][free((1<<n)-1)]+=mult;total+=mult
   }else{visits[w]=1;go(w,y,rankNext,mult);visits[w]=0}
   L.pop()
  }
 }
 go(1,1)

 let hist=count[1].map((x,i)=>x+count[2][i]+count[3][i])
 console.log('cycles',n,total*192/n,hist)
 assert.equal(total*192/n,n===10?698112:n===12?12226560:203258880)
 assert.deepEqual(hist,arr(n+1,i=>bins[(n-10)/2][i-4]||0))
}
simple(10);simple(12);simple(14)
function lower(a,b){
 let r=ratios(a,1)[0],d=ratios(4*b,2)[1],z=0n
 for(let j=0;j<3;j++)for(let k=0;k<bins[j].length;k++){
   let c=BigInt(bins[j][k])*192n
   let n=BigInt(10+2*j),e=BigInt(k+4)
   z+=c*r**(2n*n)*(S**e-d**e)**2n/(n*S**(2n*n+2n*e-1n))
 }
 return z
}
for(let [start,bar] of [[891,7609],[911,11156],[990,46202]]){
 let low=S
 for(let s=start;s<5000;s++){
    let w=lower(s,s+1)
    if(w<low)low=w
 }
 console.log('odd sector lower',start,v(low))
 assert(low>Q(bar))
}
let wind=48n*ratios(5000)[0]**8n/S**7n
assert(wind>Q(94880))
console.log('wind lower',v(wind))
const fs=require('node:fs')
const raw=fs.readFileSync('SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md','utf8')
const fence='~'.repeat(3)
let core=raw.split(fence+'js')[1].split(fence)[0]
let base=core.slice(0,core.indexOf('const A=eight'))
let pairs=core.slice(core.indexOf('function pairs(){'),core.indexOf('assert(ns(X)'))
let code=base+pairs
for(let [a,b] of [["235270","240200"],["37603","39230"],["424400,398000,370000,343000,317000","433100,407000,380000,353000,327000"],["48892n*S/100000n","50000n*S/100000n"],["65143n*S/100000n","65805n*S/100000n"],["13940,15970,18150,20395","13905,15927,18107,20370"],["651430,476900,380000,318000,333820","658050,489000,390000,330000,341960"],["up(488920,635300)","327000"],[" assert(rows.mixed<Q(1214)&&mm<Q(2713)&&low<Q(5526)&&old<Q(4341))",""]]){
  assert.equal(code.split(a).length,2,a)
  code=code.replace(a,b)
}
code+="\nassert(paid.old<Q(7199)&&paid.mm<Q(4921)&&ns(X)<Q(45380)**2n)"
code+="\nassert(pen[0]**2n+pen[3]**2n+U(pen[1]**2n+pen[2]**2n,3n)<Q(7680)**2n)"
code+="\nconsole.log('through ten at half',v(paid.old),v(paid.mm),Math.sqrt(v(ns(X)/S)))"
new Function('require',code)(require)
assert((Q(7199)+Q(4921))*S+Q(45380)*Q(242800)<Q(23139)*S)
assert(Q(4921)*S+Q(7680)*Q(242800)<Q(6786)*S)
assert(314n**2n*41n>400n*1000n)
assert(82n*16n*77n>100000n)
assert(4n*9n*9n<4n*100n*82n/100n)
assert(950n*987n+40000n<1000000n)
assert((89n*16n*82n+128n*100n)*(11n**4n-9n**4n)*100n<
       96n*128n*16n*82n*9n**4n)
console.log('coupling and side checks passed')~~~
