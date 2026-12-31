# The signed Wilson cube after observing both endpoint wires

**27 December 2026 · III · 01A2B685 · Finite-volume paper proofs**

The two experiments in this paper use the same Wilson action. One differentiates the strength of a cut. The other differentiates the coupling of every face. Keeping their different denominators gives a test of a proposed bound on the part of the cube response lost in projection.

**Result.** On every dyadic base $M\ge2^{22}$ in (1) there is a step and a subinterval starting at its left endpoint, entirely at $A\le1/80$, on which
$$
 -192N^4\int\frac{\mathbb E_H[(D-\ell)h]}{A}\,dt
 >\log(25/2)-10^{-6}.
$$
Here $h$ is the actual 24-face cell and $D$ the common-slab density ratio. The observation defining $\ell$ keeps long straight products on **both** cut slices, including closed coarse loops. This refutes, for example, the one-sided estimate $-N^4\mathbb E_H[(D-\ell)h]\le A/16$ throughout those intervals. It also refutes an integrated bound of $\log 12$ in the displayed units. The proof uses the mixed sign before taking the integral. There is no cold-schedule premise.

The same argument gives a subexponential lower bound in lattice units for the one-middle-face integral. The upper bound $1/(480t(2N)^3)$ is **open**. In particular a large relative derivative while $A$ is very small need not take it over the bar. Section 6 separates the scalar annulus cost from its projected signed curvature.

## 1. Source and schedule

Source snapshot of III for this calculation is `70fceda8413fee177605e918e044fd03e701b9bb`. All Lean references below identify statements in source. The deductions on this page are paper arguments. The [preceding paper](WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md) at `dc44854a94` gives the earlier absolute wire estimate, the transfer conventions and the separate cost of the scalar tilt. Its Lean appendix was queued and the wait expired before a compiler result. There is no kernel verdict on that draft here.

Work with probability Haar and the defining character $\chi(U)=2\operatorname{Re} U$ of the unit quaternions. There is one factor $e^{t\chi}$ per positive face. Write $v=(2N)^3$. At fixed spatial periods $2N$, let $H,F$ be the [raw partition functions](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44) at time periods $N,2N$. Use the same subscripts for the corresponding probability laws and their restrictions. Set $A=A(t,N)=\log(H^2/F)$. In particular `balance` in that source is $e^{-rt}(46F-45H^2)$. Its integral has a different observation and a different bar.

Here is the prescribed test family of the [signed crossing calculations](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md#L9).
$$
 \begin{gathered}
 c=11/(6\pi^2),\qquad p=51/121,\qquad t_{-1}=32957/100000,\\
 t_i=c(2+i\log2+p\log(2+i\log2)),\qquad N_i=2^i M,\qquad i\ge0,\\
 M=2^k,\quad k\ge22,\qquad t_{i-1}\le t\le t_i,\quad N=N_i .
 \end{gathered} \tag{1}
$$
The coupling changes at **fixed** $N_i$. The preceding endpoint is at half this side when $i\ge1$. The widths are positive and below $1/6$. Indeed $0.185<c<0.186$, $0.69<\log2<0.694$, $p<0.422$, $t_0<.43$ and later widths are at most $c\log2(1+p/2)<.157$ by concavity. In particular $t_i<.43+.16i$.

The general [cold input](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125) uses one $M>0$, intercept $b\ge2c$ and one sequence $e_i\ge-c$ tending to zero, with $t_i=b+ci\log2+cp\log(b/c+i\log2)+e_i$ and **every** $A(t_i,N_i)\le1/80$. Formula (1) fixes $b=2c,e=0$. This is a candidate, with no assertion of coldness. [Root 2908](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1326) takes that cold input as a premise along with other data. On its [larger tori](../LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean#L439) the mesh is $a_i=\ell_{\rm conf}/N_i$ and the period is $2^{1+K(i)}N_i$, $K(i)\ge i$. These large tori occur in §6. There is no subsequence in the test (1).

Two source consequences will be used.

* [2882](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1514) exports a box per coupling through $t_{-1}$. Reuse its final centered estimate with $804/10000$ in [2851](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L128). The intermediate reading gives $A(t_{-1},2)\le1549/10000$.
* [2850](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L923) gives $A(t,2N)\le \kappa A(t,N)^2$ whenever $A(t,N)<31/200$, with $\kappa=32/5$. Since $\kappa(31/200)=124/125<1$ this iterates. Thus $A(t_{-1},M)\le (5/32)(124/125)^{M/2}$. No estimate for a later coupling entered.

## 2. Two separators and the exact constants

### 2.1 The two tilted partition functions

For the even $N$ used here let $a=N/2$. The general source takes the floor for odd sides. The [cut and middle masks](../LEAN/aperanton/Aperanton/CutSlabHeatBathCrossover4D.lean#L2291) have time bases $N-1,a-1$ modulo $N$, respectively. Only the corresponding temporal faces are multiplied by $\tau,u$. Denote the unscaled-by-tilt scores by $f=t\sum_{\rm cut}\chi$ and $g=t\sum_{\rm mid}\chi$, including every copy on the given torus. See [the scores](../LEAN/aperanton/Aperanton/SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D.lean#L251) and [mixed response](../LEAN/aperanton/Aperanton/SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D.lean#L379).

For a spatial slice $x$ put $W(x)=\exp((t/2)\sum_{\rm spatial}\chi)$. For time links $q$ from $x$ to $y$ define
$$
 B_u(x,q,y)=\exp\!\left(ut\sum_{e=(i,j)}\chi(x_e q_j y_e^{-1}q_i^{-1})\right),
 \quad M_u=W(x) B_u W(y),\quad K_u=\int M_u\,dq,\quad K=K_1 .
$$
The sum uses the $3v$ positive spatial edges. Multiplying the half weights restores the spatial action once on each slice. Integration from the right end of a strip to the next left end gives
$$
 R_\tau=K^{N-a-1}K_\tau K^{a-1},\qquad
 Z_1=\operatorname{Tr}(K_u R_\tau),\quad Z_2=\operatorname{Tr}(K_u R_\tau K_u R_\tau).
 \tag{2}
$$
Both depend on both tilts. On the [retained middle bands](../LEAN/aperanton/Aperanton/SignedReturnsAtEachMiddleLinkOfTheOneSidedWilsonSeamSeries4D.lean#L156) the density on $j$ labelled triples is
$$
 \frac{\prod_{i=0}^{j-1}M_u(x_i,q_i,y_i)R_\tau(y_i,x_{i+1})}{Z_j},
 \qquad x_j=x_0,\qquad j=1,2 .
$$
Each triple keeps $7v$ links. Conditional on these data, each missing bridge has the product of its own $M$ factors divided by $R_\tau(y_i,x_{i+1})$. Hence the conditional mean of $f$ is $\sum_i\partial_\tau\log R_\tau(y_i,x_{i+1})$. Centering it subtracts $\partial_\tau\log Z_j$. The time links inside a strip, if integrated out, have conditional density $B_u/\int B_u\,dq$ and replace its score by $\partial_u\log K_u$. This gives the exact conditional covariance with $g$ because $g$ was measurable on the triples and the bridge mean ignores the strip time links.

For one retained triple at $\tau=1$, put $R=K^{N-1}$. Its densities are
$$
 p_{1,u}=\frac{M_u R(y,x)}{Z_1(1,u)},\qquad
 p_{2,u}=\frac{M_u (R K_u R)(y,x)}{Z_2(1,u)} . \tag{3}
$$
The second $K_u$ changes with $u$. Since $K_0=W\otimes W$ at zero strip strength, either zero tilt gives $Z_2=Z_1^2$. Differentiating bounded finite integrals, using cyclic symmetry for the two middle copies, gives, for any one middle face $p_*$,
$$
 \begin{aligned}
 A&=\int_0^1\!\!\int_0^1
 [2\operatorname{Cov}_1(f,g)-\operatorname{Cov}_2(f,g)]\,d\tau\,du\\
 &=6tv\,I(t,N),\qquad
 I(t,N)=\int_0^1(\mathbb E_{p_{1,u}}\chi_{p_*}-\mathbb E_{p_{2,u}}\chi_{p_*})\,du .
 \end{aligned} \tag{4}
$$
Spatial symmetry supplies $3v$ and the two copies supply 2. The full covariance includes both cross-copy terms. Equivalently $e^A=\mathbb E_2 e^{-g}/(\mathbb E_1 e^{-g})^2$ at full tilt, since the same rank-one normalization occurs after removal. Thus the cold target at a scheduled endpoint is precisely $I\le1/(480tv)=1/(3840tN^3)$. A single marked spectral layer does not implement both removals.

### 2.2 A common half slab at full tilt

The homogeneous kernel $K$ is symmetric, strictly positive pointwise and positive semidefinite. For the latter, expand $e^{t\chi}$ in tensor powers of the defining representation. Each power is a character and gives positive convolution, and time-link integration projects onto slice gauge invariants, commuting with the product convolution. Multiplication by $W$ on both sides preserves positivity. Compactness follows from the continuous kernel. The largest eigenvalue $\lambda>0$ is simple with a positive real unit eigenfunction $\Omega$ by strict positivity (taking absolute values strictly improves any sign-changing maximizer). Put $T=K/\lambda$, $P=\Omega\otimes\Omega$, and write $\rho_j$ for the eigenvalues of $T$ with $\rho_0=1$. The power traces used below converge by Hilbert–Schmidt summability. With
$$
 x=\sum_{j>0}\rho_j^N,\qquad y=\sum_{j>0}\rho_j^{2N},
 \qquad e^A=(1+x)^2/(1+y),\qquad y\le\min(x,x^2)
 \tag{5}
$$
we have $0\le\log(1+x)\le A\le2\log(1+x)$. The vacuum normalization cancels exactly.

Use cuts at times $-N/4,N/4$ and keep the intervening positive-time slab through zero as in [the rectangular calculation](WILSON_RECTANGULAR_CROSSING_AND_TERMINAL_HISTORY_20261227_B5E59E_6F42.md#L13). Put $b_0=N/2$, $B=K^{b_0}$, $C=K^{3b_0}$. The two endpoint densities at $(X,Y)$ and the full-to-short likelihood on the common slab are
$$
 B(X,Y)^2/H,\qquad B(X,Y) C(X,Y)/F,\qquad
 D=HC/(FB),\qquad \mathbb E_H D^2=H\operatorname{Tr} K^{3N}/F^2. \tag{6}
$$
The products in these densities are pointwise. The common interior law divides the product of the raw steps by $B(X,Y)$. The last equality integrates the square of $C$. No factor $e^{-rt}$ occurs here.

Let $h=\sum_{p\subset[0,1]^4}\chi_p/48$ be [the unit cell](../LEAN/aperanton/Aperanton/ContinuumO4Restoration4D.lean#L644) at time zero. It uses both spatial faces and time-like faces, $|h|\le1$. Each face occurs in four translates. Thus the action per site has mean $12\mathbb E h$ in each law, without requiring time-space symmetry of the short torus. Consequently
$$
 A'=24Nv(\mathbb E_H h-\mathbb E_F h)=-192N^4\mathbb E_H[(D-1)h]. \tag{7}
$$
For any further observation $Z$ on the slab put $\ell=\mathbb E_H[D\mid Z]$, $m=\mathbb E_H[h\mid Z]$. Define
$$
 \begin{aligned}
 U&=\mathbb E_H[(D-\ell)h]
   =\mathbb E_{F^Z}[\mathbb E_F(h\mid Z)-\mathbb E_H(h\mid Z)],\\
 V&=\mathbb E_H[(\ell-1)h]=\int m\,d(F^Z-H^Z).
 \end{aligned} \tag{8}
$$
Indeed the conditional likelihood is $D/\ell$ relative to the short conditional. Its pairing is averaged with the **long** marginal in (8). Then (7) uses $U+V$. For complete endpoint slices $U=0$. For forests on the two slices $V=0$ by independent vertex gauge changes, which leave the cube invariant. A radial observation retaining the complete two endpoint slices also makes $D$ measurable. These facts prohibit assigning the same hidden term to different observations.

### 2.3 A positive two-cut formula and its normalization

For even $N\ge6$ and $t>0$ fixed one can verify the sign of the actual integrand near $(\tau,u)=(0,0)$. On invariant slices write $K_u=Q(ut)^{3v} W D_u W$ with $Q(z)=\int e^{z\chi}$. In an orthonormal spin network basis with edge labels $n_e(i)$ the diagonal entries of $D_u$ are
$$
 w_i(u)=\prod_e R_{n_e(i)}(ut),\qquad R_n(z)=I_{n+1}(2z)/I_1(2z)
$$
extended at zero. This is the [single-link expansion](WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md#L265) followed by gauge projection. The weights increase weakly. Each adjacent ratio $I_{k+1}(2z)/I_k(2z)$ for $k\ge1$ is the mean of $x$ under density proportional to $e^{2zx}(1-x^2)^{k-1/2}$ on $[-1,1]$ by the Bessel integral and integration by parts. Its derivative is twice the variance. Multiply the adjacent ratios.

Put $C_*=W K^{N/2-1}W$, $B_*=D_u^{1/2} C_* D_\tau^{1/2}$, $q_*=[Q(ut)Q(\tau t)]^{3v}$. Cyclic trace in (2) gives $Z_1=q_*\|B_*\|_{\rm HS}^2$, $Z_2=q_*^2\|B_* B_*^*\|_{\rm HS}^2$. Consequently
$$
 \frac{Z_1^2-Z_2}{q_*^2}
 =2\sum_{i<j,\ k<l} w_i(u)w_j(u)w_k(\tau)w_l(\tau)
       |\det (C_*)_{\{i,j\},\{k,l\}}|^2 . \tag{8a}
$$
Indeed the difference of the squared sum and the sum of squares of squared singular values is twice the sum over unordered pairs of their products. Take the second exterior power and pass from finite compressions by Hilbert–Schmidt convergence. This difference after removing the local $Q$ factors has nonnegative mixed increments on every tilt rectangle. To recover the log defect one must still divide $Z_1^2-Z_2$ by $Z_1^2$ and apply $-\log(1-\cdot)$.

Let $0$ denote the constant basis vector and $p,q$ normalized elementary plaquette characters. The least nonzero sum of link labels is four, attained just on these plaquettes. A nontrivial support has no degree-one vertex by gauge invariance. It contains a cycle, and the bipartite spatial grid has girth four with no winding cycle of length four. At degree four each occupied edge is fundamental and the invariant at each incident vertex is unique. Total label sums are even by the central sign on one bipartition. Thus $w_p(u)=(ut/2)^4+O(u^6)$ and the next degree costs at least six. The factorial series gives $R_n(z)\le z^n/(n+1)!$ by termwise comparison for $z\ge0$. This controls the tail in (8a), whose unweighted squared minors sum is finite.

With entries of $C_*$ denoted by $C_{ij}$, this proves
$$
 \log(Z_1^2/Z_2)=c_*(\tau u)^4+O((\tau u)^4(\tau^2+u^2)),\qquad
 c_*=\frac{2(t/2)^8}{C_{00}^4}\sum_{p,q}|C_{00}C_{pq}-C_{p0}C_{0q}|^2>0 .
$$
Here $Z_1/q_*=C_{00}^2+O(u^4+\tau^4)$. Strictness follows from $p=q$ because all convolution multipliers at positive coupling are strictly positive on invariants, and $W$ is invertible. The raw kernels are analytic in both tilts. Differentiation gives mixed response $16c_*\tau^3u^3+O(\tau^3u^3(\tau^2+u^2))$, positive for sufficiently small positive tilts. The neighbourhood can depend on $N,t$. This gives no sign on the entire square in (4).

## 3. A relative estimate for the retained part

On each endpoint take a fixed collection of disjoint-link straight spatial segments of length $n$ with $n\mid N$. Retain their ordered products $z,w$ in $Z$, allowing common vertices. For example retain every bond of the straight coarse grid of spacing $N$ on each endpoint. This retains all its Wilson loops. Allow at most $J\le6v$ observed products in total. Define
$$
 d=\max(1,\lceil6\pi^2t/\log(3/2)\rceil),\qquad
 \delta=2^{-\lfloor n/d\rfloor},\qquad \epsilon=(1+\delta)^J-1 .
$$

**Theorem 1.** For $n\ge d$, $\epsilon\le1/4$, $N\ge8$ divisible by four, and $0\le x\le1$,
$$
 |V|\le100\epsilon x^{\,1-5/N}. \tag{9}
$$
For $n\ge d$, $\epsilon\le1/4$, $4\mid N$, $N\ge8$ and $t\ge t_{-1}$, at **all** defect sizes,
$$
 \frac{|V|}{A}\le 200\cdot 2^{70}e^{840t}\epsilon. \tag{10}
$$
On (1) take $n=N$. Then this last bound is at most $N^{-790}$ throughout. More generally the error is smaller than any inverse power of $N$ for $n/(t\log N)\to\infty$ on the logarithmic schedule. Thus (10) is useful even in the logarithmic derivative of a very small defect.

### 3.1 Smoothing one observation

Condition on the complement of a straight segment. Each of its links occurs in six faces and no face reads two of them, so the conditional product law is a convolution. Along a unit quaternion geodesic each log factor has second derivative at least $-2t$. Here is the estimate for a product of $d$ links. In prefix coordinates $p_i=U_1\cdots U_i$ with $p_d$ prescribed, translate $p_i$ to $\exp(isL/d)p_i$ for a unit imaginary quaternion $L$ and a real parameter $s$ (the $i$ in this exponent is the integer index). The Jacobian on the first $d-1$ prefixes is one and each link moves on a geodesic of speed $1/d$. The endpoint log density has second derivative at least $-12t/d$ because differentiation of the integral adds a variance. Starting at its maximum and travelling distance at most $\pi$ bounds the maximum-to-minimum ratio by $\exp(6\pi^2 t/d)\le3/2$. The density differs from one by at most $1/2$. Centered convolution errors multiply in sup norm against probability Haar. Any leftover segment contracts this error. This proves the bound $\delta$.

Successive disclosure of disjoint products retains the bounds by conditional expectation, including for parallel lines. Thus the density on either slice or both, relative to product Haar, lies between $1-\epsilon$ and $1+\epsilon$. The same bounds hold given the cell links at zero, which are disjoint from the wires. They hold for a single intermediate slice given its two neighbouring slices in a two-step transfer. They use the internal spatial action on that slice once. This is the reason to sandwich a wire reading between two transfers.

Let $M_z$ denote insertion of the conditional Haar fiber at the first endpoint. The base on products is probability Haar, since the segments are disjoint. One link on each can be solved for with unit Haar Jacobian. Define $M_w$ likewise. These are integral insertions, never assumed bounded on $L^2$. The preceding estimate gives the **pointwise kernel** inequality
$$
 |T M_z T-T^2|\le\epsilon T^2 .
$$
It follows that $\pi_z=\langle\Omega,M_z\Omega\rangle$ lies in $[1-\epsilon,1+\epsilon]$ and
$$
 u_z=(1-P)T M_z\Omega,\qquad \|u_z\|_2\le\epsilon,\qquad
 \int u_z\,dz=0. \tag{11}
$$
Indeed apply the kernel difference to $\Omega$ and project. This argument gives $u_w$ as well. Conditional densities can be taken in their continuous versions. No assertion of independence between the two cut slices was used.

### 3.2 Removing the single-endpoint terms

Write $[\,\cdot\,]$ for pushforward of a density on the two slices to $(z,w)$ and $\odot$ for pointwise kernel multiplication. Put $E_s=T^s-P$, $b_0=N/2$. For $s\ge2$,
$$
 W_s=[P\odot E_s]=\langle u_z,(T^{s-2}|_{\Omega^\perp})u_w\rangle,\qquad
 \|W_s\|_\infty\le\epsilon^2 x^{(s-2)/N}.
$$
The exponent zero uses the identity on the complement. This follows from (11) and $\rho_j^N\le x$ for $j>0$. Crucially $W_s$ integrates to zero in **each** coordinate.

Put $p_Z=dH^Z/dz\,dw$, $q_Z=dF^Z/dz\,dw$ using product Haar as base and $\pi_*=\pi_z\pi_w$. Expanding (6) with normalized kernels gives
$$
 \begin{aligned}
 (1+x)p_Z&=\pi_*+2 W_{b_0}+[E_{b_0}\odot E_{b_0}],\\
 (1+y)q_Z&=\pi_*+W_{b_0}+W_{3b_0}+[E_{b_0}\odot E_{3b_0}].
 \end{aligned}
$$
Write $q_Z-p_Z=w_*+r_*$, keeping just the $W$ terms with their displayed denominators in $w_*$. Then
$$
 \int w_*\,dz=\int w_*\,dw=0,\quad
 \|w_*\|_\infty\le4\epsilon^2 x^{1/2-2/N},\quad
 \|r_*\|_1\le3x,\quad \|p_Z-\pi_*\|_1\le4\sqrt x .
 \tag{12}
$$
Indeed the vacuum coefficient difference is at most $x$, the square integrates to $x$ and the mixed remainder costs at most $\sqrt{x\sum_{j>0}\rho_j^{3N}}\le x^2$. The last bound in (12) also uses $\|W_{b_0}\|_1\le\|P\|_{\rm HS}\|E_{b_0}\|_{\rm HS}=\sqrt x$. Also $\int r_*=0$. The conditional wire density bounds given the cell imply $\|m-\mathbb E_H h\|_\infty\le 8\epsilon$ by dividing by $p_Z$ (even the two-sided ratio with $(1\pm\epsilon)^2$ suffices). Hence the $r_*$ contribution to $V$ costs at most $24\epsilon x$.

It remains to pair $w_*$ with the actual bridge insertion. Write $T_h$ for the one-step kernel obtained by including the cell $h$ before integration over the time links in $T$. It obeys $|T_h|\le T$ pointwise and $\|T_h\|_{\rm op}\le1$. Put
$$
 L=T^{N/4} T_h T^{N/4-1},\qquad |L|\le T^{b_0},\qquad
 (1+x)p_Z m=[T^{b_0}\odot L].
$$
The asymmetric exponents place the cell on the step from zero to one. From (12) and Cauchy–Schwarz on the remaining kernel,
$$
 \|\pi_*m-[P\odot L]\|_1
 \le 4\sqrt x+x+\sqrt{x(1+x)}\le8\sqrt x. \tag{13}
$$
Expand the two powers around $T_h$ into vacuum and complement. After division by $\pi_*$ the terms in $[P\odot L]$ with at least one vacuum are a constant and functions of one endpoint only. They vanish exactly against $w_*$. The term with two complements before division is
$$
 \langle E_{N/4-1}u_z,T_h E_{N/4-2}u_w\rangle
$$
where $E_0=1-P$. Its absolute value is at most $\epsilon^2 x^{1/2-3/N}$ by (11). Therefore (12)–(13) and $\pi_*^{-1}<2$ give
$$
 |V|\le 24\epsilon x+
 8\epsilon^2 x^{1/2-2/N}(8\sqrt x+\epsilon^2 x^{1/2-3/N})
 \le100\epsilon x^{1-5/N}.
$$
This is where keeping both signed marginals matters. A bound on their total variation alone would leave a square root of the defect.

### 3.3 Why division by the defect is safe

Here is an independent finite-volume lower bound. With $t\ge t_{-1}$,
$$
 \rho_1\ge 2^{-14}e^{-168t},\qquad x\ge(2^{-14}e^{-168t})^N .
$$
Use a spatial plaquette with four distinct edges. Take $f=\chi_p-\int\chi_p\Omega^2$ on a slice. The vector $f\Omega$ is orthogonal to $\Omega$ and has squared norm at most 4. The top state is gauge invariant because the kernel takes values in invariants. Thus on both trial vectors $\Omega,f\Omega$ we can remove the gauge projection in the quadratic form for $K$, leaving product convolution $\mathcal C$ between the factors of $W$.

Write $a=W\Omega$. Vary the four edges with all others $r$ fixed. At most 16 spatial faces change, so the ratio of any two $W$ values is at most $e^{32t}$. In the top eigenfunction equation the same change on the left slice of $K$ costs this factor times at most $e^{16t}$ for four temporal faces. Integrate the positive kernel against $\Omega$. Hence $\inf a(\cdot,r)\ge e^{-80t}\sup a(\cdot,r)$.

Write $Q=\int e^{t\chi}$ and $R_1=\int\chi e^{t\chi}/(2Q)$. On these four edges alone convolution acts on $1,\chi_p$ by $Q^4,Q^4 R_1^4$ respectively, by conjugation invariance of the mean link and independence under the product convolution. The convolution is positive semidefinite and $0\le R_1\le1$. Thus it dominates $Q^4R_1^4$ times orthogonal projection onto $f$ in four-edge Haar space. Here $\|f\|_{\rm Haar}^2\ge1$ by character orthogonality. Tensor with the remaining positive semidefinite convolution. The projected coefficient of $af$ is $\int a f^2/\|f\|_{\rm Haar}\ge\inf a(\cdot,r)$. The unmarked quadratic form on $a$ is at most the form on $\sup a(\cdot,r)$ with factor $Q^4$, by positivity of the remaining integral kernel. Consequently
$$
 \frac{\langle af,\mathcal C af\rangle}{\langle a,\mathcal C a\rangle}
 \ge e^{-160t}R_1^4 .
$$
Since $\int\chi e^{t\chi}\ge t$ by the symmetric Haar series and $Q\le e^{2t}$, $R_1\ge e^{-2t}/8$. The variational quotient gives the asserted lower bound after division by 4. This bounds an eigenvalue **from below**. No lower bound on a mass has been assumed.

For $x\le1$, $x\le2A$ by (5) and $x^{-5/N}\le2^{70}e^{840t}$. For $x>1$, $A\ge\log2$ and $\|q_Z-p_Z\|_1\le2\epsilon$. This proves (10). On (1), $d\le66+24i$ using $\log(3/2)>.405$. For $N=2^{k+i}$, $k\ge22$, one has $N/(66+24i)\ge1000(k+i)+1$, first at $k=22,i=0$ and then by doubling. With $n=N$ this gives $\delta\le N^{-1000}$ and $\epsilon\le2J\delta\le N^{-990}$. Also $200\cdot 2^{70} e^{840(.43+.16i)}\le N^{200}$ by taking logarithms. In particular, for every subinterval of a step,
$$
 192N^4\int |V|/A\,dt\le32N^{-786}<10^{-6}. \tag{14}
$$
This controls the error of the signed **average** in (8). A conditional inequality asserted for every wire history would in particular hold after that averaging if the right side is history-independent.

### 3.4 A different bound for each history

Set $\mathcal R=((1+\delta)/(1-\delta))^J$. For each wire history $\zeta$ the conditional laws of the cell links under either torus differ from their corresponding unconditional laws by density factors in $[\mathcal R^{-1},\mathcal R]$. Apply §3.1 with the cell links fixed and divide by the unconditioned wire density. Also $\ell(\zeta)$ lies in this interval. Thus
$$
 \left|\mathbb E_H[(D-\ell)h\mid Z=\zeta]+\frac{A'}{192N^4}\right|
 \le 2(\mathcal R+1)(\mathcal R-1). \tag{14a}
$$
Indeed the conditional pairing is $\ell(\zeta)(\mathbb E_F[h\mid Z=\zeta]-\mathbb E_H[h\mid Z=\zeta])$. This is an absolute estimate. The relative estimate (10) uses the average and the zero marginals in (12).

The endpoint density reweighted by $D^2/\mathbb E_H D^2$ is exactly $C(X,Y)^2/\operatorname{Tr}K^{3N}$, the opposite-slice law of a third Wilson torus. Applying the wire estimate there shows
$$
 \operatorname{Var}_H(D\mid Z=\zeta)
 \ge \mathcal R^{-1}\frac{H\operatorname{Tr}K^{3N}}{F^2}-\mathcal R^2 .
$$
For $.035\le A\le.10$, (5) gives $.0175<x<.106$, and the trace ratio is at least $(1+x)/(1+x^2)^2>1.016$ by differentiation on this interval. Thus the conditional variance exceeds $.016-o(1)$ uniformly. It gives no sign in (14a).

## 4. A lower bound from the same cube on the full torus

**Theorem 2.** Let $L=1/(16\pi^4)$. Choose an integer $D_0\ge34$ with $16^8|\mathrm{pairPrice}|/D_0^4\le L/4$, and put $s=\lfloor t^{1/40}/D_0\rfloor$, $r=8s$. For sufficiently large $t$ with $16(D_0s)^4\le2N$ and $2r<N$,
$$
 6tv\,I(t,N)=A(t,N)
 \ \ge\ \frac12
 \left(\frac{L}{32 t^2(2r)^8}\,768^{-N/r}\right)^{N/(N-1)} .
 \tag{15}
$$
In particular $-\log A(t_i,N_i)$ has positive part $o(N_i)$ on (1), also on any of the general schedules of §1. No condition on a smaller box is used.

**Local input.** This step uses only [`all_pairs`](../LEAN/aperanton/Aperanton/DisplacedWilsonPairAtThePriceOfTwoPowers4D.lean#L291) and [`tendsto_pairKernel`](../LEAN/aperanton/Aperanton/LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D.lean#L312). The [local curvature paper](III-WILSON-LOCAL-CURVATURE-AND-PHYSICAL-TRANSFER-01A2B687.md#L30) also discusses this window. There is no need here for its larger window or any local unregistered module.

Take the actual [connected cell covariance](../LEAN/aperanton/Aperanton/ColdCubeAllAxisCellCovAndTail4D.lean#L84) $C(j)=\operatorname{Cov}_F(h_0,h_{je_0})$ on the cubic torus of period $2N$. For $j=r,2r$ the outer radius $D_0s$ satisfies $2(j+1)\le D_0s$, $4s+3\le j$ and $(D_0s)^{40}\le t$. The source bound gives
$$
 j^8|t^2 C(j)-\mathrm{pairKernel}(je_0)|
 \le 16^8|\mathrm{pairPrice}|/D_0^4 .
$$
The limit in the second source gives $|j^8\mathrm{pairKernel}(je_0)-L|\le L/4$ eventually. Thus
$$
 L/2\le j^8 t^2 C(j)\le3L/2,\qquad C(r)/C(2r)\le768 .
$$
The onset depends on the source limit and constants. This supplies no numerical onset in the second bracket of the cold-box papers.

**Propagation and trace.** Let $G=T_h-(\mathbb E_F h)T$. This is self-adjoint. Reversing a step exchanges the two spatial sides of the cell and inverts the temporal faces up to conjugacy, preserving the summed character. The pointwise bound $|G|\le2T$ implies $\|G\|_{\rm op}\le2$. The two marked steps give
$$
 C(j)=\frac1{1+y}\sum_{a,b}\rho_a^{2N-j-1}\rho_b^{j-1}|G_{ab}|^2,\qquad 1<j<2N-1.
 \tag{16}
$$
The two minus ones account for the marked steps. This positive sum is log convex in $j$ by Hölder. Positivity at $r$ implies positivity at all interior arguments. The secant from $r$ to $2r$ gives
$$
 C(N)\ge C(2r)\,768^{-(N-2r)/r}\ge \frac{L}{2t^2(2r)^8}768^{-N/r}.
$$

For $x\le1$, centering gives $G_{00}=-\sum_{a>0}\rho_a^{2N-1}G_{aa}$, so the vacuum square costs at most $4x^2$. Both mixed terms at $N$ cost at most $8x^{1-1/N}$ by the operator bound. For the two excited indices use
$2\rho_a^{N-1}\rho_b^{N-1}\le\rho_a^{2N-2}+\rho_b^{2N-2}$ and sum each row or column of $|G_{ab}|^2$. This costs at most $4x$. Hence $C(N)\le16x^{1-1/N}$. Combine with $A\ge x/2$. If $x>1$, use $A\ge\log2$ and $C(N)\le1$. This proves (15).

For example (15) rules out $I(t_i,N_i)\le C(1+t_i+N_i)^d\exp(-c_*N_i/t_i^\alpha)$ for any fixed $c_*>0$, finite $C,d$ and $0\le\alpha<1/40$ on a tail. Take logarithms and compare $N/t^\alpha$ with $N/r+\log(tN)$. The lower bound in (15) itself tends to zero. It is consistent with the required constant upper bound on $A$.

## 5. A counterexample to a signed estimate on growing boxes

Take the actual two-endpoint product observation with $n=N$ in §3. Define, for $t_{i-1}\le u\le t_i$,
$$
 \begin{aligned}
 B_i&=A(t_{i-1},N_i),\qquad A_i=A(t_i,N_i),\\
 J_i(u)&=-192 N_i^4\int_{t_{i-1}}^u U(t,N_i)/A(t,N_i)\,dt,\\
 \left|J_i(u)-\log\frac{A(u,N_i)}{B_i}\right|&\le32N_i^{-786}.
 \end{aligned} \tag{17}
$$
The last line follows from (7), (8) and (14). All denominators are strictly positive by §3.3. The same identity with zero error and $U$ replaced by $U+V$ holds without any wire choice.

**Theorem 3.** For every base in (1), for every
$$
 e^{-M/512}\le\theta\le1/80 ,
$$
there are a step $i$ and $u\in(t_{i-1},t_i]$ such that $A(t,N_i)\le\theta$ on the entire prefix through $u$, and
$$
 J_i(u)>\log(1/(\kappa\theta))-10^{-6},\qquad \kappa=32/5 .
 \tag{18}
$$
In particular the lower bound can be as large as $M/512-\log(32/5)-10^{-6}$ **inside** a very cold region.

**Proof.** The seed in §1 gives $B_0\le\kappa^{-1} e^{-M/250}<\kappa\theta^2$ because $1/250>2/512$. Suppose all allowed prefixes have $\log(A(u,N_i)/B_i)\le\log(1/(\kappa\theta))$. Up to and including a first hit of $\theta$ this forces $A(u,N_0)\le B_0/(\kappa\theta)<\theta$, excluding the hit by continuity. At the next step $B_i\le\kappa A_{i-1}^2<\kappa\theta^2$ by the fixed-coupling mirror inequality. The identical first-hit argument gives $A_i/\theta\le(A_{i-1}/\theta)^2$. Consequently
$$
 A_i\le\theta\big(B_0/(\kappa\theta^2)\big)^{2^i}.
$$
The base in parentheses is strictly below one, giving exponential decay in $N_i$ for this fixed $M$. This contradicts (15). Thus some prefix has a strictly larger log ratio. Equation (17) proves (18).

**Concrete failed estimates.** At $\theta=1/80$ the multiplication factor is $25/2$ because $\kappa(1/80)^2=1/1000$. The proposal
$$
 -N^4\mathbb E_H[(D-\ell)h]\le A/16\qquad (A\le1/80)
 \tag{19}
$$
would give $J_i(u)\le12(u-t_{i-1})<2$. Instead some point inside a qualifying prefix has
$$
 \frac{-N^4\mathbb E_H[(D-\ell)h]}{A}>
 \frac{\log(25/2)-10^{-6}}{32} > .0789 .
$$
The integrated ceiling $\log 12$ fails as well. These are proposed sufficient estimates tested here. They are not assumptions attributed to root 2908. The obstruction is one-sided and retains the actual signed pairing of the forgotten conditional likelihood $D/\ell-1$ with the cell under (8).

A second failed estimate is
$-N^4 U\le\mathbb E_H[(D-1)^2]/8$ on the same prefixes. Indeed (5)–(6) give
$$
 \mathbb E_H D^2
 =\frac{(1+x)(1+\sum_{j>0}\rho_j^{3N})}{(1+y)^2}
 \le e^{A/2}.
$$
Hence this ceiling would give $J_i(u)\le4\cdot80(e^{1/160}-1)<2.02$. The variance enters only to **test** this proposed inequality. The proof of the lower response uses the signed current.

**A bound without division by $A$.** Even the following signed, integrated proposal fails for each $M$ in (1) and each $0\le\alpha<1/40$ on some prefix entirely below $1/80$:
$$
 -192 N_i^4\int_{t_{i-1}}^u U(t,N_i)\,dt
 \ \le\ \frac1{100}\exp\!\left(-\frac{N_i}{1000(1+t_i)^\alpha}\right).
 \tag{20}
$$
To see this let $q_i$ be the exponential on the right. Then $q_{i-1}^2\le q_i$ and $B_0<q_0/100$. Assume (20) on every such prefix. By (14) and (7), the running supremum $S$ of $A$ on the prefix satisfies $S\le B_i+q_i/100+10^{-6} S$. If $B_i\le q_i/100$ this gives $S<.021q_i<1/80$ since $N_i/(1000(1+t_i)^\alpha)>1$ throughout (1). Thus there is no first hit, and $B_{i+1}\le\kappa(.021q_i)^2<q_{i+1}/100$. Induction contradicts (15). In particular the failure of (20) concerns an actual unweighted signed integral, without a pointwise sign premise.

**A tail statement at a fixed base.** Either $A_i>1/80$ infinitely often, violating the seam budget there, or for every $m$ on a cold tail,
$$
 \liminf_{k\to\infty}\sum_{j=1}^k 2^{-j}J_{m+j}(t_{m+j})
 \ge -\log(\kappa A_m)-32N_{m+1}^{-786}. \tag{21}
$$
Indeed set $L_i=-\log(\kappa A_i)$. The mirror bound gives $\log(A_i/B_i)\ge2L_{i-1}-L_i$. The weighted lower bounds telescope and $2^{-k}L_{m+k}\to0$ by (15) and the cold-tail hypothesis. Apply (17). In the second case $\limsup_i J_i(t_i)\ge\log(25/2)$. This alternative does not require coldness inside the steps.

**Arbitrarily late violations.** Fix $0<\theta\le1/80$ and suppose $A_m\le\theta$ infinitely often. There are arbitrarily late prefixes lying wholly at $A\le\theta$ and satisfying (18). Indeed if infinitely many steps following such endpoints reach $\theta$, use their first hits and $B_{m+1}\le\kappa\theta^2$ in (17), whose error is strictly less than $10^{-6}$. Otherwise from a sufficiently late such endpoint onward every step stays below $\theta$ by induction. Apply (21) to that tail with $-\log(\kappa A_m)\ge-\log(\kappa\theta)$.

If $A_m\le1/80$ infinitely often, (20) too must fail on arbitrarily late qualifying prefixes for each fixed allowed $\alpha$. Suppose it holds on all such prefixes from some step onward. Start at a later cold endpoint $m$ and choose a fixed $0<\eta\le1/1000$ so small that $\tilde q_{m+1}\ge1/2$, where $\tilde q_i=\exp(-\eta N_i/(1+t_i)^\alpha)$. The bound (20) still holds with the larger $\tilde q_i$ in place of $q_i$. Now $B_{m+1}\le.001\le\tilde q_{m+1}/100$. Propagate **both** $B_i\le.001$ and $B_i\le\tilde q_i/100$. The running supremum is at most $(.001+.01)/(1-10^{-6})<1/80$, excluding the hit, and also at most $.021\tilde q_i$. The mirror estimate therefore propagates both bounds. This again contradicts (15) for the fixed positive $\eta$.

In particular for each tested base either **all sufficiently late endpoints exceed the seam budget** or both kinds of signed violation occur arbitrarily late within the cold region. The two kinds need not occur on the same prefix.

There is a consequence for the general cold-schedule quantifiers of 2908. **Conditional on any general cold schedule** of §1, take any fixed further doubling count $d\ge0$ and use $2^dN_i$ with the same coupling sequence. By 2850 its endpoint defects obey $\kappa A\le(2/25)^{2^d}$. The increments tend to $c\log2>0$, the half-periods are eventually divisible by four and $n=N$ gives a relative wire error smaller than any inverse power by (10). Thus the same telescoping proof using (15) gives
$$
 \limsup_{i\to\infty} J_i^{(d)}(t_i)\ \ge\ 2^d\log(25/2),
$$
where $J_i^{(d)}$ uses the enlarged side throughout that step. There can be no finite upper ceiling on the relative signed gain uniform over those enlargements and their late steps, even if the schedule exists.

### 5.1 The remaining scale

For a first failure of the $1/80$ endpoint condition in (1), $B_i\le1/1000$ even at $i=0$. A last visit to $1/1000$ before the first hit of $1/80$ gives an interval $[l,u]$ with
$$
 -N^4\int_l^u U\,dt
 \ge \frac{1/80-1/1000-10^{-6}/80}{192}.
 \tag{22}
$$
This follows by integrating (7) and using (14) within the strip. Thus a uniform upper bound strictly below this threshold on those intervals would prevent failure. The large log gain in (18) can take place far below this strip.

For comparison, for the wider [.035,.10] test in the [signed slice calculation](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md#L11), put $\sigma(a)=\sqrt{e^{a/2}-1}$, $G(a)=4\arctan\sigma(a)$. Then $G'=1/\sigma$. On a complete crossing of that strip,
$$
 \left|-N^4\int_l^u U/\sigma(A)\,dt
 -\frac{G(.10)-G(.035)}{192}\right|\le 10^{-6}/192
$$
since $A/\sigma(A)\le\sqrt{2A}<1$ there. A different observable such as the staple deficit in that paper changes the factor 192. Neither (18) nor (20) exhibits a crossing of either strip. By (14a) the same integral with $\mathbb E_H[(D-\ell)h\mid Z=\zeta(t)]$ in place of $U$ differs from the endpoint expression by $o(1)$ for every measurable history choice on a sequence of such crossings. Here $\sigma$ is bounded away from zero.

## 6. The scalar annulus and what is actually observed

Here the period is the large one in §1. Fix a physical separation $0<\delta\le r_{\rm UV}$ and a scalar channel with fixed power $p_\alpha$ and $c_\alpha>0$. Write $\beta=t_m$, $a=a_m$, $R=\lfloor\delta/(16a)\rfloor$ on late rungs. In particular $\beta=c\log R+O_\delta(\log\log R)$ for fixed schedule data. The [core](../LEAN/aperanton/Aperanton/MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean#L507) is $Y=z+\{0,\ldots,\lfloor R/2\rfloor\}^4$. In this section $F_\alpha$ denotes a statistic, independent of the long partition function in §2.

### 6.1 The exact tilt

After the switch the [raw field](../LEAN/aperanton/Aperanton/IdentityCoverLayer3BBridgeDischarge4D.lean#L163) in the [scalar branch](../LEAN/aperanton/Aperanton/MultiChannelWightmanAndEMT4D.lean#L331) is
$\psi(y)=a^{p_\alpha-4}(h_y-\mathbb E h_y)/4$ by [the centered scale](../LEAN/aperanton/Aperanton/RescaledScheduleGroundedBridge4D.lean#L545) and [the ratio four](../LEAN/aperanton/Aperanton/ClayCompleteJaffeWittenTarget4D.lean#L871). With [the exact box tilt](../LEAN/aperanton/Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L704),
$$
 u=32R^{p_\alpha-4}/c_\alpha,\qquad
 F_\alpha=u\sum_{y\in Y}\psi(y),\qquad
 \gamma_m=\frac{2}{3c_\alpha}(aR)^{p_\alpha-4}.
$$
A face in four core cells has coefficient $\gamma_m$ in $F_\alpha$ since $32\cdot4/(4\cdot48)=2/3$. Other coefficients are between zero and this value. The limit of $\gamma_m$ is strictly positive for fixed $\delta$. This is a bounded change **per face**.

Let $P_s$ have density $e^{sF_\alpha}/\mathbb E_0 e^{sF_\alpha}$ under Wilson $P_0$, $-1\le s\le1$. Let $X_j$ keep links based outside the [ball](../LEAN/aperanton/Aperanton/UVCompositeOperatorLocalization4D.lean#L371) of radius $R+j$, $0\le j<R$. Write $X=X_j$, $K_{s,X}$ for the unobserved conditional. With the same observation at every tilt,
$$
 L_s(X)=\frac{dP_s^X}{dP_0^X}=
 \frac{\mathbb E_0(e^{sF_\alpha}\mid X)}{\mathbb E_0 e^{sF_\alpha}},
 \qquad \frac{dK_{s,X}}{dK_{0,X}}=\frac{e^{sF_\alpha}}{\mathbb E_0(e^{sF_\alpha}\mid X)} ,
$$
$$
 (\log L_s)''=\operatorname{Var}_{K_{s,X}}F_\alpha-\operatorname{Var}_{P_s}F_\alpha .
 \tag{23}
$$
The $P_s^X$ average of (23) is $-\operatorname{Var}_{P_s^X}(\mathbb E_s[F_\alpha\mid X])$. Its sign after averaging gives no pointwise sign.

**Hidden cost.** For this exterior and distinct $s,t\in[-1,1]$,
$$
 D_{\rm KL}(K_{s,X}\|K_{t,X})
 \ge \frac{c_0\gamma_m^2(s-t)^2 R^4}{2(\beta+\gamma_m)^2}
 \tag{24}
$$
with fixed $c_0>0$ at all sufficiently late rungs. For completeness place at least $(R/8)^4$ pairs of outgoing links in directions 0 and 1 at spacing two in the deep core. No face meets two pairs. Given the rest, each pair has the ordinary Wilson law of its incident faces at $b=\beta+s\gamma_m\ge1$ and its score is $\gamma_m$ times their character sum up to a constant.

Here is the local bound of [§5.4 of the preceding paper](WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md#L682). Given the second link $V$, the first has staple length $r=|A_0+O V|$ with $O$ orthogonal, by the unique shared face. Given the first, the second has Haar density at most $6e(1+6b)^{3/2}$, by integrating near the mode on the chord ball of radius $(1+6b)^{-1/2}$. Indeed its Haar mass is at least $(1+6b)^{-3/2}/6$ and the density there is within $e$ of its maximum. The bad set $r<1/(16b)$ fits in a chord ball of radius $1/(8b)$ if nonempty, of mass at most $2/(3\pi(8b)^3)$. Their product is below $1/2$. For a one-link parameter $q=br$ let $w=(1+q)^{-1}$. The deficit $2-\chi$ has Haar density $\sqrt{D(1-D/4)}/\pi$ on $[0,4]$. Its Laplace integral is at most $3w^{3/2}$ by the trivial bound for $q\le1$ and the gamma integral for $q\ge1$. Thus both $[w/4,w/2]$ and $[w,5w/4]$ have tilted mass at least $1/600$. Two independent draws give variance at least $w^2/(4\cdot600^2)$. On $r\ge1/(16b)$ one has $rw\ge1/(17b)$. Hence each pair pays at least $\gamma_m^2/(8\cdot600^2\cdot17^2 b^2)$ in conditional variance. Sum over the independent pairs given the rest, then use total variance. Integrating the resulting lower curvature of the conditional log partition proves (24) with $c_0=8^{-4}/(8\cdot600^2\cdot17^2)$. The same curvature gives a lower bound on minus log affinity with 8 replacing the 2 in (24).

### 6.2 A signed surface estimate at the true observation

**Theorem 4.** For each fixed scalar channel and physical separation, uniformly in the exterior and $0\le j<R$, for all large $m$,
$$
 |\log L_s(X)-\log L_t(X)|\le C\sqrt\beta\,R^3,\qquad -1\le s,t\le1 .
 \tag{25}
$$
The constant can depend on the fixed channel, physical separation and schedule data. The estimate also applies after retaining together all $R$ exterior records and all the corresponding conditional predictions. In particular the projected KL is $O(\sqrt\beta R^3)=o(R^4/\beta^2)$. This improves the direct $O(\beta R^3)$ bound from counting crossing faces and places the cost (24) in the forgotten coordinates for the actual observation.

**Proof.** Denote by $Z_s(X)$ the raw interior partition at exterior $X$ with source $sF_\alpha$. Drop terms depending only on $X$ consistently. For two arbitrary exteriors $X,Y'$ take independent configurations in $Z_s(X),Z_t(Y')$. We show
$$
 Z_s(X) Z_t(Y')\le e^{C\sqrt\beta R^3}Z_t(X)Z_s(Y'). \tag{26}
$$
There is enough space to choose the interface inside the conditioning ball and outside the core.

1. **Energy in the belt.** With probability at least $3/4$ in either law the sum of squared chord deficits in the box of sup radius $\lfloor .95R\rfloor$ is at most $C_1R^4/\beta$. Apply [the exterior-uniform box estimate (13c)](WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md#L790) with a fixed large upper-tail parameter $x$. Its exponent per vertex is $(9/2)(x-1-\log x)+o(1)$. Conditioning further on the outside of this box is allowed. The bounded change of action per core face costs at most $C_2R^4$ in the log density, absorbed by choosing $x$ large. Here $\beta\to\infty$, $\beta/R\to0$. A union bound keeps probability at least $1/2$ for the pair.

2. **Gauges on a common collar.** We give the details because the incoming fields need not be close in any fixed frame. For either field use coordinates about the center, and $d=\lceil\beta^{1/4}\rceil$. Let $w$ be the product of the four tents $(1-|u_i|/d)_+$ normalized to have sum of squares one on $\mathbb Z^4$. Then $\sum_u|w(u+e)-w(u)|^2\le C/d^2$ for a unit step, by the slope and the support. For independent standard four-dimensional Gaussian quaternions $\eta_b$ set
$$
 G_x=\sum_b w(x-b)\eta_b P(b,x),\qquad g_x=G_x/|G_x|.
$$
Here $P(b,x)$ is the product along the coordinate-ordered shortest path. Only the belt $.65R-6\le|x|_\infty\le .85R+6$ is needed. Its paths with nonzero weights remain in the energy box. Each $G_x$ is standard Gaussian. For a link $U_{xy}$ set $\Delta=G_xU_{xy}-G_y$. The elementary inequality for normalizing vectors gives
$$
 \mathbb E|g_x U_{xy}-g_y|^2\le4\mathbb E(|\Delta|^2/|G_y|^2)
 \le C\mathbb E|\Delta|^2 .
$$
Indeed write $\Delta=A G_y+\xi$ by Gaussian regression with $\xi$ independent of $G_y$. The first quotient averages to $\|A\|_{\rm HS}^2/4$, the second to $\mathbb E|\xi|^2/2$ by the radial integral in dimension four, and the cross term vanishes.

Summing the Gaussian second moments over belt links gives at most
$$
 C\left(R^4/d^2+d^2\sum_{\rm energy\ box}|1-U_p|^2\right)
 \le C R^4/\sqrt{\beta} .
$$
In detail, split the coefficient difference into the weight difference and the difference of transported products times the old weight. For a fixed offset move the added step through the later coordinate blocks, cancelling an inverse step if needed. At most $4(d+1)$ squares are used. A path difference is bounded by the sum of their chord deficits by isometry and telescoping. Squaring costs one such length factor. On summing over base points each square in that fixed list translates through the box at most once per position in the list, giving the second length factor. Sum against the squared weights. The Gaussian second moment contributes the fixed factor four.

Choose successful gauge values for both configurations and average over integer radii in $[.65R,.85R]$. At some common radius the sum over both configurations of squared distances of transformed links from one, for bases within four layers of that radius, is at most $C R^3/\sqrt\beta$. Here the gauge action is $g_x U_{xy}g_y^{-1}$.

3. **Paying for gauge choices.** Existence of a favorable gauge alone would give no comparison of partition functions. Apply independent Haar gauges to both fields at all vertices in the belt enlarged by two layers. These preserve both measures because the gauge changes are interior and all source faces are gauge invariant. For each successful pair the probability of hitting the gauges just found within chord radius $\beta^{-1/4}$ at the vertices of the chosen collar and their neighbours is at least $\exp(-C R^3\log\beta)$ by the Haar ball bound. The collar cost then changes by at most a constant factor in the upper bound. This argument needs no measurable choice of gauges, since the union over radii is measurable and its conditional probability obeys the same lower bound for each pair in the energy event. By invariance and averaging over the $O(R)$ radii, some **fixed** radius has this collar bound in the original frames on a set of pair probability at least $\exp(-C'R^3\log\beta)$.

4. **Exchange.** Swap all links based inside that fixed radius between the configurations. This is a Haar-preserving permutation. The source supports are exchanged entirely. Ordinary internal and external faces cancel in the comparison of the two sums of log weights. Each straddling face after exchange has deficit bounded by four times the sum of the squared link distances from one on its boundary. Each collar link occurs a bounded number of times. Thus the loss in log weight on the selected set is at most $C\beta R^3/\sqrt\beta$. Its probability price is absorbed since $\log\beta=O(\sqrt\beta)$. Integrate over the image of the set to get (26). Interchanging $s,t$ gives the reverse inequality.

It follows that the oscillation over exteriors of $\log(Z_s/Z_t)$ is at most $C\sqrt\beta R^3$. Its ratio before taking logs averages under the tilted $t$ exterior law to the ratio of full partitions. This supplies the global normalizer and proves (25). All $X_j$ are functions of $X_0$. The conditional predictions and [`coreOsc`](../LEAN/aperanton/Aperanton/MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean#L349), computed with the same original kernel under both hypotheses, are functions of it as well. A common further observation preserves a two-sided likelihood ratio bound by averaging. This proves the assertion about the joint record.

### 6.3 What the excess-variance premise still costs

For a fixed list of scalar cores separated by at least $\delta/3$ in physical sup distance, $X$ keeps links based outside the **union** of the balls. Taking a tuple of all individual exteriors would reveal the whole configuration for two disjoint balls. The conditional predictions for each ball use just its exterior collar by finite range. Thus they are measurable on the common exterior, and (26) applies in each ball. Conditional factors multiply, and the **full** normalizer is joint. In formulas with signed statistics $F_i$ and a common parameter $s$, the second derivative of the marginal log likelihood is
$$
 \sum_i \operatorname{Var}_{K_{s,i,X}}F_i
 -\sum_{i,k}\operatorname{Cov}_{P_s}(F_i,F_k).
 \tag{27}
$$
All cross terms remain. The weighted integral of (27) on $[-1,1]$ with weight $1-|s|$ is $\log L_1+\log L_{-1}$, bounded in magnitude by $2\sum_i C_i\sqrt\beta R^3$. This diverging allowance does not give the pointwise lower bound $-nC_v$ required by [`JointExcessVarianceHyp`](../LEAN/aperanton/Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L766). That premise needs one event for all radii, signs and $s\in[0,1]$, with original probability of its complement at most $C_{\rm lf}e^{-\gamma_{\rm lf} R}$ and original expectation on the event of $\exp(\sum_i u_i|\mathrm{coreOsc}_i|)$ at most $D^n$ for positive magnitudes $u_i$. The list and fixed $\delta$ can affect onset and $C_{\rm lf}$. There is no claim here for a simultaneous exchange with internal coarse products or seam links frozen across the collar. The earlier posterior lower bound with extra measurements in [§7.2.1](WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md#L1325) addresses that different conditioning.

**Check against the later root.** At `47df20a4063be703f1cb134a1269e9912d891464`, [2918](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L50) uses $\beta^2 R^8$ times the variance of a **single centered cube predictor** on the unrestricted law on its diagonal tori. Its [physical variance bound](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L344) controls $\beta^{5/2}$ times the raw variance by $256$ times the source constant on the full event, for every $r\ge R$ eventually. Its `dominates_axis` lower comparison is $16\beta^2(\delta/24)^8$ times the absolute canonical axial pair for $\delta\le\rho$. An eventual positive pair floor therefore forces divergence of that weighted quantity. The pair floor is an assumption in this implication. The [moving collar](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L738) also changes the exterior radius by two. Neither calculation estimates the pointwise tilted difference (27). The [verification record](../LEAN/aperanton/Probes/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D/Verification.txt) belongs to 2918 alone.

## 7. Scope of the obstruction

The relative wire estimate (10) permits working on the hidden conditional law at the true scheduled sizes. Theorems 2 and 3 then forbid an overly small signed gain and a uniform exponential locality estimate. They leave room for the absolute budget in (4) and for (22) to exclude first failure. The scalar surface estimate shows why a bulk conditional entropy cannot be transferred to the observed annulus predictions. It leaves the common-event curvature and moment bounds unpaid.

[Root 2907](../LEAN/aperanton/Aperanton/AFieldOfSU2OnTheBoundaryOfACubeExtendsToTheCubeAtTheSizeOfItsBoundary4D.lean#L1927) gives a filling statement. It supplies no conditional likelihood in (8) or (23). [Root 2908, lines 1375–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1375) still asks for the annulus, symmetry, Ward, signed charge and expansion inputs for the specified tower. No numerical cold-box estimate above the certified starting interval, continuum extraction, transfer gap or claimed kernel verification of the new arguments is used here.
