# The positive part in the open Wilson slab test

Use normalized link Haar measure, the SU(2) fundamental trace character (value 2 at the identity), and weight $\exp(tS)$, where $S$ is the sum of plaquette characters. Subtracting 2 per plaquette from $S$ leaves the results unchanged. Put $L=4N$, use spatial periods $L^3$, and time period $L/2$ in the short box and $L$ in the full box. Subscripts $s,f$ indicate those boxes. Put
\[
 a(t)=2\log Z_s(t)-\log Z_f(t),\qquad D=a',\quad Q=a'',\quad
 f(a)=a\log^2 a,\qquad r=\frac{t^2}{a f(a)}.
\]

**Claim.** There is a constant $c>0$ and a sequence of even sides $N$ tending to infinity with the following property. At each of these sizes there is a $t\ge1/10$ with $0<a(t)\le1/80$ such that for **every** continuous real single-slice field $h$,
\[
 \mathbb E_p W(1+B_h/r)_+>1+c L a(t).
 \tag{1}
\]
In particular the coefficient of $a$ cannot be bounded independently of size. The choice of field may depend arbitrarily on the coupling and size. This is a mathematical argument. The Lean dependencies are identified where they enter. The argument has not been checked end to end in Lean.

## Two cuts in the short and full boxes

Let $K$ be the integral kernel of $N$ time steps, splitting spatial plaquette weights at both ends in half. The short and full densities at two consecutive cuts are
\[
 p(x,y)=K(x,y)^2/Z_s,\qquad q(x,y)=K(x,y)K^3(y,x)/Z_f.
\]
Products of kernels denote composition. The reference measure is product slice Haar. Write $\pi(x)=\int p(x,y)\,dy$ and $W=\sqrt{\pi(x)\pi(y)/p(x,y)}$. The kernel is symmetric. Pairing the two rows against $K$ in $K^3(y,x)$ and using $\|K\|_{\rm op}\le(\operatorname{Tr}K^4)^{1/4}$ gives root 2791's bridge domination
\[
 q\le e^{3a/4} W p.
 \tag{2}
\]

Label the four full-box cuts $x_0,\ldots,x_3$ cyclically. Let $S_i$ be the unscaled action on arc $i$, again counting half the end spatial actions. Use $X_i=t(S_i-\mathbb E_f S/4)$ and the same centering for the two short arcs. The layer function used by Lean weights a plaquette by $t(3+\chi_p)$. Every arc contains exactly one quarter of the full plaquette count with the half weights included, so its constant term cancels against the centering. Given the cuts, the interiors are independent since the action splits over arcs. For an arc from $x$ to $y$ let $m,V$ be the conditional mean and variance of $X_i$. Time reversal inverts temporal links, preserves Haar and the plaquette trace, exchanges the ends and respects their half weights. Hence the moments are symmetric and agree with the orientation averages in root 2791. Equivalently they are $t(\partial_t\log K-\mathbb E_f S/4)$ and $t^2\partial_t^2\log K$.

Set $Z=V+2m^2$, $H=h(x)+h(y)$, and
\[
 B_h=\mathbb E_p Z -V -(m+H)^2+2H^2
     =\mathbb E_p Z-\mathbb E[X_i^2\mid x,y]-2mH+H^2.
 \tag{3}
\]
These are the quantities `second`, `ends` and `deficit` in roots 2789 and 2791. The short sum $X_0+X_1$ has second moment $2\mathbb E_p Z$ and mean $tD/2$, so
\[
 4\mathbb E_p Z=t^2(2\operatorname{Var}_s S+D^2/2).
 \tag{4}
\]

## A consequence for every bounded measurement on a slice

For continuous $0\le g\le1$ put $G=\prod_{i=0}^3 g(x_i)$ and $F(t)=\mathbb E_f G$. In the Lean calculations the input is a continuous function bounded in absolute value by one and its square is used at each cut. Taking the input to be $\sqrt g$ gives exactly this $G$. Hold $g$ fixed during differentiation. Integrands on each finite box are smooth in $t$ with locally bounded derivatives. The quotient rule gives
\[
 t^2 F''=\mathbb E_f[G(\textstyle\sum_i X_i)^2]-t^2 F\operatorname{Var}_f S.
 \tag{5}
\]
Write $h_i=h(x_i)$. Three reflection inequalities are
\[
 \mathbb E_f G(X_i-h_{i+1})(X_{i+1}-h_{i+1})\ge0,\quad
 \mathbb E_f G X_i X_{i+2}\ge0,\quad
 \mathbb E_f G h_i h_{i+1}\ge0.
 \tag{6}
\]
The first reflection is through the common cut. The second is halfway between the two arc centers, and the third halfway between the two cuts. All are site reflections for even $N$. Each time $G$ splits as a factor on one half times its reflection, using a square root at fixed cuts. With the two planes fixed, the open halves are independent reflected copies, so each expectation is an integral of a square. This works for signed $h$.

Expand (5). Use the first inequality on adjacent products, the second on opposite products and the third to replace $-2\sum h_i^2$ by the smaller $-\sum(h_i+h_{i+1})^2$ in expectation. This gives
\[
 \mathbb E_f[G(\textstyle\sum X_i)^2]\ \ge\
 \sum_i\mathbb E_f G\big[X_i^2+2 X_i(h_i+h_{i+1})-(h_i+h_{i+1})^2\big].
\]
By (3)–(5), conditioning each arc on the cuts, we get
\[
 F''\ \ge\ (Q+D^2/2)F-\frac{4}{t^2}\mathbb E_q(B_h)_+.
 \tag{7}
\]

Fix an even size, and suppose a constant $C\ge0$ works at this size. Thus at each tested point there is some $h$ giving an upper bound of $1+Ca$. On $b/2\le a\le b=1/80$, (2) and $B_+\le r(1+B/r)_+$ give
\[
 \frac4{t^2}\mathbb E_q(B_h)_+
 \le \frac{4 e^{3a/4}(1+Ca)}{a^2\log^2 a}\le K_0(1+C).
 \tag{8}
\]
The constants $K_i$ below are independent of $C,N,t,g$. We also need a bound down to arbitrarily small positive $a$. With $G=1$ the proof of (7) retains $\mathbb E_q B_h$ before taking the positive part. Hence
\[
 \begin{split}
 t^2(Q+D^2/2)&\le 4\mathbb E_q B_h\\
 &\le 4r\big[e^{3a/4}(1+Ca)-1\big],\\
 f(a)Q&\le K_1(1+C)
 \end{split}
 \tag{9}
\]
for $0<a\le b$. In the second line the subtraction is exactly $\mathbb E_q r=r$. The exact link to `WilsonOpenTest.openMean` is
\[
 \operatorname{openMean}=r\big[\mathbb E_p W(1+B_h/r)_+-1\big].
\]
Indeed $r(1+B_h/r)_+=r+\max(B_h,-r)$, and the mass deficit in the definition supplies the subtraction by one. At $r=t^2/(a f(a))$ the claim (1) is therefore equivalent to $(f(a)/t^2)\operatorname{openMean}>cL$ at the stated points.

## Width of a coupling interval

Take the growing dyadic sides in `WilsonSmallSlope.later_box` (root 2719), starting from a cold side as in root 2779. For sufficiently late indices $N$ is even and at the fixed starting coupling $u\ge 1/10$ one has $a(u)<b/4$ and $D(u)<1$. There is a first subsequent hit $v$ of $b$. Indeed root 2779 gives $t\le7680 N^3$ while $a\le b$. Nonnegativity of $a$ follows from $\operatorname{Tr}K^4\le(\operatorname{Tr}K^2)^2$.

Up to $v$, on any component where $D>1$, we have $a>0$ by differentiability and nonnegativity, and
\[
 \frac{d}{dt}\left[D^2-\frac{2K_1(1+C)}{-\log a}\right]
 =2D\left[Q-\frac{K_1(1+C)}{f(a)}\right]\le0 .
\]
At the left end $D=1$. Thus $D\le P=\sqrt{1+2K_1(1+C)/(-\log b)}$ throughout. In particular $v-u\ge3b/(4P)$. On $I=[v-d,v]$, $d=b/(2P)$, we have $b/2\le a\le b$. In particular $d\ge d_0/\sqrt{1+C}$ for an absolute $d_0>0$.

Write $J_g=a-F$. Before choosing the field, (7) with $G=1$ implies $Q\le4\mathbb E_q (B_h)_+/t^2$. Inequality (7) for a general test and $0\le F\le1$ then imply
\[
 t^2 J_g''\le8\mathbb E_q(B_h)_+\le
 8 e^{3a/4}r\,\mathbb E_p W(1+B_h/r)_+.
 \tag{10}
\]
The first bound in (10) holds at every positive coupling. The second holds with arbitrary $r>0$ and arbitrary field. Taking the field provided by the assumed estimate and using (8) yields $J_g''\le2K_0(1+C)$ on $I$. We next use the interacting measure to test this conclusion.

## A bound across one lattice spacing

In this section the box may be rectangular with even periods at least four. Identify SU(2) with the unit quaternions. Let $x,y$ denote adjacent arrays of spatial links. With the temporal links between them fixed at the identity, the crossing weight is $k(x,y)=\exp(2t\,x\cdot y)$. Here the dot product sums the real four-dimensional dot products over links. Haar integration of those temporal links inserts a gauge average on $y$. Write $T$ for the one-step kernel with this average and the two spatial half weights.

The power series of $k$ is a sum of positive kernels. Slice gauge transformations act by orthogonal maps, and commute as a representation with the integral operator of $k$ by simultaneous invariance. The gauge average is an orthogonal projection. Including the two half weights on either side therefore gives $T\ge0$. All the kernels in these trace computations are continuous on compact spaces. In particular $T$ is Hilbert–Schmidt and powers of order at least two are trace class.

For any real polynomial slice observable $J$ invariant under the gauge action in ambient coordinates we have
\[
 \mathbb E(J(x)-J(y))^2\le
 \sum_{j\ge1}\frac{(2t)^{-j}}{j!}\mathbb E\|\nabla^j J(x)\|_{\rm HS}^2 .
 \tag{11}
\]
Only finitely many derivatives enter. To prove it put $\lambda=2t$ and use the feature vector
$u(x)=(\sqrt{\lambda^n/n!}\,x^{\otimes n})_{n\ge0}$.
The series and all fixed finite orders of its derivatives converge locally uniformly in Hilbert norm by factorial decay. With
$w(x)=[J(\lambda^{-1}\partial_x)-J(x)]u(x)$,
the product rule gives
\[
 \frac{\langle w(x),w(y)\rangle}{k(x,y)}
 =-(J(x)-J(y))^2+
  \sum_{j\ge1}\frac{\lambda^{-j}}{j!}
    \langle\nabla^jJ(y),\nabla^jJ(x)\rangle .
\]
Indeed applying the first differential operator to $k$ multiplies by $J(y)$. Applying the second to this product gives the displayed derivative contractions, with order zero $J(y)J(x)$. The two subtractions and their product give the negative square. Integrate the identity against $k$ times the remaining kernel $R(x,y)$, which is $T^{m-1}$ with the two missing spatial half weights restored, for time period $m$. The kernel $R$ is positive semidefinite and invariant under independent gauge transformations at the two ends. The integrated left side is nonnegative by positivity applied to every coordinate of $w$. The gauge average can be restored on the right for the squared difference and the two individual derivative norms after Cauchy–Schwarz, since $J$ is invariant under the ambient orthogonal action. Dividing by the partition function gives (11).

The two uses below can also be made with the multiaffine kernel inequality in the accompanying Lean module. Apply it on the pair of seams of two reflected half boxes, using the joint array of both boundaries of one half as the argument of the exponential kernel. This is the half-product factorization used in `ReflectionPlaneGaussianDominationAndBianchi4D`. To see the factorization, integrate the two crossing sets of temporal links by independent slice gauge changes on the two ends of one half. The ends are distinct. A transformation at each of these endpoints sets the corresponding crossing link to the identity. The interior actions and Haar measures are unchanged, and gauge-invariant tests are unchanged. The two remaining half weights are thus the same continuous weight on mirrored variables. Each crossing contributes the kernel for its corresponding link. Use a polynomial depending only on the boundary of interest.

A winding trace is already multiaffine. For a plaquette write $D(x)=q_1 q_2-q_4 q_3$. On the doubled coordinates $(x,x')$ use $2-D(x)\cdot D(x')$, and supply $(x,x)$ as the actual kernel input. Use parameter $t$ on the doubled array so the exponential is unchanged. Each of the two gradients now has a linkwise bound $\sqrt{2-\chi_p}$, and the higher derivatives still have fixed order and local support. This proves the same orders of magnitude used below using only multiaffine polynomials.

Two uses of (11) suffice.

* Take the average $J$ of $m_0$ parallel winding traces over disjoint lines of length $L$. Each trace is multilinear. An order $j$ partial derivative uses $j$ distinct links, in one of $j!\binom Lj$ orders, with $4^j$ coordinate choices, and absolute value at most 2 by multiplicativity of the quaternion norm. Distinct lines have disjoint derivative supports. Thus
\[
 \mathbb E(J(x)-J(y))^2
 \le \frac4{m_0}\left[(1+2/t)^L-1\right].
 \tag{12}
\]
* Take $J$ to be a sum over one spatial plaquette orientation with weights of modulus at most one. Use the invariant extension $2-\|q_1q_2-q_4q_3\|^2$ for a plaquette with those two paths from the base to the opposite corner. On unit links this is the trace. Its gradient in any one of the four links has norm $2\sqrt{2-\chi_p}$ because multiplication by a unit quaternion is orthogonal. Each link enters at most two terms. Thus $\|\nabla J\|^2\le32\sum_p(2-\chi_p)$. The plaquette moment bound used in root 2779 gives $\mathbb E(2-\chi_p)\le3/t$ on the even rectangular boxes used here, taking either axis of the plaquette as the reflection direction. For orders 2 through 4 the squared derivative norms are bounded by a constant times the number $n$ of slice sites. Indeed each summand is a fixed polynomial in 16 real coordinates on a compact set and each nonempty derivative tuple is supported on at most two plaquettes. Higher orders vanish. Consequently for $t\ge1/10$
\[
 \mathbb E(J(x)-J(y))^2\le C_0 n/t^2 .
 \tag{13}
\]
Here and below constants with subscripts are independent of size and coupling.

## The coupling on a cold cube is at most linear in its side

Use $L=4N$ again. Write $\tau_i$ for translation in a direction transverse to a winding line, and $Y$ for its trace. By the winding variance floor, zero mean and antipodal correlation estimate of root 2779, if $N\ge8$ and $a\le1/80$, then
\[
 \|Y-\tau_i^{2N}Y\|_2^2\ge2(1-9/10)=1/5.
 \tag{14}
\]
For any spatial $J$, and $1\le k\le L/2$, one has
$\|J-\tau_i^k J\|_2^2\le k\|J-\tau_i J\|_2^2$.
For a slice multiplication $J$, the unnormalized correlation at displacement $k$ is $\operatorname{Tr}(J T^k J T^{L-k})$. This follows by integrating the intervening layers. In a real eigenbasis of the positive transfer operator in direction $i$, subtract the correlation from the equal-time second moment and pair the two orders of each pair of eigenvectors. The displacement weights compare by
\[
 (u^k-v^k)(u^{L-k}-v^{L-k})\le
 k(u-v)(u^{L-1}-v^{L-1}),\quad u\ge v\ge0.
\]
This follows by bounding the first factor by $k u^{k-1}(u-v)$ and using $u^{k-1}v^{L-k}\ge v^{L-1}$. The trace sums have nonnegative weights $|J_{ab}|^2$.

Assume $t\ge16N$. Then (12) is at most $64N/(tm_0)$. Average $Y$ over the transverse grid $\{0,2,\ldots,2R-2\}^3$, calling the result $Y_R$. For each $i$, write it as an average of translates of an $R^2$-line average normal to $i$. By the preceding displacement bound and the triangle inequality,
\[
 \|\tau_i^{2k}Y_R-Y_R\|_2\le16\sqrt{kN/t}/R,\qquad 1\le k\le N.
\]
The grid of side $2R$ consists of eight translates of the grid of side $R$, using on average $3/2$ shifts by $2R$. Hence
$\|Y_{2R}-Y_R\|_2\le24\sqrt{N/(tR)}$ for $2R\le N$.
Sum over dyadic $R$ from 1 to the largest dyadic size $R_*\le N$. It follows that
$\|Y-Y_{R_*}\|_2\le82\sqrt{N/t}$. At the antipode the difference of the averages has norm at most $32/\sqrt t$. Combining with (14) gives
\[
 1/\sqrt5\le196\sqrt{N/t},\qquad t\le200000N.
 \tag{15}
\]
The same ceiling holds immediately if $t<16N$.

## A second-moment comparison across a diagonal

Let $S_{ij}$ be the total character in the unordered orientation $ij$ on the full cube. For distinct axes $j,k$ put
\[
 U_{jk}=\sum_{i\ne j,k}(S_{ij}-S_{ik}).
\]
We prove
\[
 \mathbb E_f U_{jk}^2 \le C_1 L^4/t^2
 \qquad (a\le1/80,\quad t\ge1/10).
 \tag{16}
\]
The periodic identification matters here. Ordinary diagonal reflection on the cube moves points on the far boundary. We keep that permutation in the proof.

Use $d=x_j-x_k$ modulo $L$ and $M=L/2$. In the $(j,k)$ plane take the ordinary period lattice $\Lambda=L\mathbb Z^2$ and also
$\Gamma=\langle(L,L),(M,-M)\rangle$.
Both have index $L^2$. Keep the other periods fixed. Write $[P]_\Lambda,[P]_\Gamma$ for the unnormalized integrals. On either torus let
\[
 U_\ell=\sum_{i\ne j,k}\left[
 \sum_{d(x)=\ell}\chi_{ij}(x)-\sum_{d(x)=\ell+1}\chi_{ik}(x)\right],\quad
 U=\sum_{\ell=0}^{L-1} U_\ell,\quad
 V_*=\sum_{\ell=0}^{L-1}(-1)^\ell U_\ell.
\]
Each $U_\ell$ lies between levels $\ell$ and $\ell+1$. The reflection $R_c:(x_j,x_k)\mapsto(x_k+c,x_j-c)$ sends $U_\ell$ to $-U_{2c-1-\ell}$. For $\ell-m$ odd, solve $2c=\ell+m+1\bmod L$. The slabs are exchanged across the two boundaries $d=c,c+M$. We claim
\[
 |[U_\ell U_m]_\Lambda|\le -[U_\ell U_m]_\Gamma .
 \tag{17}
\]

Here are details of the gluing in (17). Parametrize a level by the coordinate $x_k\bmod L$, taking $x_j=x_k+d$ on its lift. In either volume a half of width $M$ is the same strip, periodic in $(L,L)$ and the two remaining coordinates. Reflection in the near boundary identifies it with the other strip. At the far boundary it acts by translation by $M$ along the level in $\Lambda$, and by the identity in $\Gamma$. The latter follows since $(M,-M)$ is a period. Translation permutes the parallel links, sites and crossing faces on that boundary.

The variables common to the two strips are the links parallel to a boundary within it. Split weights of faces contained in a boundary evenly. Except for $jk$ faces bisected by the boundary, all other faces lie in one strip. Each bisected face has opposite corners in the boundary and two paths between them, with one intermediate vertex on each side. In the same endpoint order the two path products are unit quaternions $u,v$ and the factor is $e^{2t\,u\cdot v}$. Expand it as the inner product of the two feature vectors used for (11). The near boundary matches these coordinates pointwise. At the far boundary the only change between volumes is the translation already described. Order the paths from the base vertex to its opposite corner. Reflection interchanges the $j$ and $k$ steps while retaining that endpoint order. Thus integrating the half with the inserted $U_\ell$ gives a vector $b_\ell$ in the space of square-integrable functions of the boundary links with values in the tensor product of the crossing feature spaces. All norms are finite by compactness. The other half contributes its negative reflection because $U_m\circ R_c=-U_\ell$. The two integrals in (17) are $-\langle b_\ell,Pb_\ell\rangle$ and $-\|b_\ell\|^2$, where $P$ permutes the far boundary variables and factors and preserves Haar. Cauchy–Schwarz proves (17).

Only odd separations survive when subtracting the two squares. Thus
\[
 [U^2]_\Lambda-[V_*^2]_\Lambda
 =2\!\sum_{\ell-m\ {\rm odd}}[U_\ell U_m]_\Lambda
 \le [V_*^2]_\Gamma-[U^2]_\Gamma .
 \tag{18}
\]
The sums count ordered pairs. In particular it suffices to bound the two alternating squares. This avoids an assumption of diagonal reflection positivity on the ordinary torus.

## The alternating squares on both volumes

In $V_*$ the coefficients of both orientations in each summand are $(-1)^{x_j-x_k}$. Bound its square by four times the sum of the four separate squares. For orientation $ij$ use axis $k$ as time. For $ik$ use $j$. In the first case the slice observable $J$ is a sum over the $ij$ plaquettes with weights $(-1)^{x_j}$. The full observable is $\sum_{r=0}^{m-1}(-1)^r J_r$.

On $\Lambda$ the time period $m$ is $L$. On $\Gamma$ it is $M$, with spatial period $2L$ along $j$. Indeed $(2L,0),(M,-M)$ generate $\Gamma$ since $(L,L)=(2L,0)-2(M,-M)$. After $M$ time steps the seam shifts the spatial coordinate by magnitude $M$ modulo $2L$. This is a translation of order four. It commutes with the rectangular transfer $T$ and with multiplication by $J$, because $M$ is even. The same computation applies after exchanging $j,k$.

For clarity, let $P$ be this unitary translation or the identity on the ordinary box. Work in a simultaneous complex eigenbasis of $P,T$, including the kernel of $T$. Such a basis exists by compact self-adjointness and finite order of $P$. For the alternating square the trace expansion is
\[
 m\sum_{\alpha,\gamma}\omega_\alpha |J_{\alpha\gamma}|^2
 \sum_{r=0}^{m-1}(-1)^r u_\alpha^{m-r}u_\gamma^r ,
\]
where $P$ has eigenvalues $\omega_\alpha$ and $T$ has eigenvalues $u_\alpha\ge0$. Only entries within a common translation eigenspace contribute. Absolute convergence follows by bounding each power product by $u_\alpha^m+u_\gamma^m$ and using boundedness of $J$. After symmetrizing $\alpha,\gamma$ the inner scalar is, for even $m$,
\[
 \frac{(u-v)(u^m-v^m)}{2(u+v)}
 \ \in\ \left[0,\frac{(u-v)(u^{m-1}-v^{m-1})}{2}\right].
 \tag{19}
\]
Use zero at $u=v=0$. For the upper bound take $u\ge v$ and use $uv(u^{m-2}-v^{m-2})\ge0$. Thus the absolute value of the twisted moment is at most the ordinary rectangular one. The upper endpoint in (19) gives at most $m/2$ times the unnormalized one-step squared difference in the rectangle. By (13) this is at most $C_0 L^4 Z_{\rm rect}/(2t^2)$, since $mn=L^4$.

Finally $Z_{\rm rect}=Z(M,2L,L,L)\le Z(M,L,L,L)^2=e^a Z_f$ by taking the transfer in the doubled direction and using $\sum u^{2L}\le(\sum u^L)^2$. In the ordinary case the cost is simply $Z_f$. Equations (18)–(19) prove (16).

## An observable separating two arbitrarily close couplings

Let $P_s$ now denote the sum of all spatial plaquettes in the **full** cube and $Y$ the spatial plaquette sum on a single slice. Write $\mu(t)=\mathbb E_f Y$ and $\chi=\operatorname{Var}_f S$. By cubic symmetry and differentiation,
\[
 \mu=\frac{\mathbb E_f S}{2L},\qquad
 \mu'=\frac{\chi}{2L},\qquad
 P_s-S/2=\frac14\sum_{j=1}^3 U_{j0}.
\]
The last equality counts each spatial orientation twice positively and each temporal orientation twice negatively in the sum. By (16) we have $\operatorname{Var}_f P_s\le C_2(\chi+L^4/t^2)$. The lower bound $\chi\ge c_0 L^4/t^2$ on $t\ge1/10$ follows from `SU2RotationVariance.variance_lower` at large $t$ and `ActionVarianceFloor4D.actionVariance_ge_volume` on the remaining compact interval, with positive single-plaquette Haar variance as in root 2734. Both results apply to the full cube. The covariance of $Y$ on any two slices is nonnegative. In the transfer trace it is a sum of $| (Y-\mu)_{\alpha\gamma}|^2$ times nonnegative eigenvalue powers, divided by $Z_f$. Hence $L\operatorname{Var}_f Y\le\operatorname{Var}_f P_s$. Together with (15),
\[
 \operatorname{Var}_f Y\le C_3\mu',\qquad
 \mu'\ge c_1 L^3/t^2\ge c_2 L
 \quad\text{on } I.
 \tag{20}
\]

Take $t_0$ the midpoint of $I$. Choose an absolute $\delta>0$ so small that $10\delta<d_0/2$ and $2K_0\delta^2<1/128$. Set $\eta=\delta/\sqrt{1+C}$. In each interval
$[t_0-2\eta,t_0-\eta]$ and $[t_0+\eta,t_0+2\eta]$ there is a point $t_\pm$ satisfying
\[
 \frac{\mu'(t_\pm)}{(\mu(t_\pm)-\mu(t_0))^2}
 \le\frac{1}{c_2 L\eta^2}.
\]
Apply the mean value theorem to $-1/(\mu(t)-\mu(t_0))$ on each interval. The change is at most $1/(c_2 L\eta)$ by (20). This choice needs no upper bound on the heat capacity.

Choose $g$ on a slice to be zero for $Y\le\mu(t_0)$, one for $Y\ge\mu(t_0)+(\mu(t_+)-\mu(t_0))/2$, and linear between. This single continuous test is held fixed at both couplings. Chebyshev's inequality at $t_-$ and $t_+$ gives
\[
 \mathbb E_{f,t_-}g\le\frac{C_3}{c_2 L\eta^2},\qquad
 \mathbb E_{f,t_+}(1-g)\le\frac{4C_3}{c_2 L\eta^2}.
\]
Since $G\le g(x_0)$ and $1-G\le\sum_i(1-g(x_i))$, it follows that
\[
 F(t_+)-F(t_-)\ge1-\frac{17C_3}{c_2 L\eta^2}.
\]
Suppose $L\ge K_4(1+C)$ where $K_4\ge1$ and $K_4\ge 68C_3/(c_2\delta^2)$. The last difference is at least $3/4$. Take $u=t_-$, $v=t_+$, $w=v+8\eta$, all in $I$. Since $a\in[b/2,b]$ and $0\le F\le1$ there, we get
\[
 \frac{J_g(v)-J_g(u)}{v-u}\le -\frac{3/4-b/2}{4\eta},\qquad
 \frac{J_g(w)-J_g(v)}{w-v}\ge -\frac{1/4+b/2}{8\eta}.
\]
Here $F(v)\ge3/4$ follows from $F(u)\ge0$. The second secant exceeds the first by more than $1/(8\eta)$. Applying the mean value theorem to each secant and then to the two resulting derivatives gives a point of $(u,w)$ with
$J_g''>1/(96\eta^2)$, since $w-u\le12\eta$. This contradicts (10) and the choice of $\delta$.

Thus a constant $C$ at any sufficiently late dyadic size must satisfy $L<K_4(1+C)$. Taking $C=L/(2K_4)$ for $L\ge 2K_4$ proves (1) with $c=1/(2K_4)$. All quantifiers over the endpoint field are retained.

## What survives the test

The obstruction concerns truncation at $-r$. It uses $G$ to isolate a contribution of a chosen set of slices. In the signed identity at $G=1$, that contribution can cancel against the complement. In particular the argument gives no counterexample to a uniform upper bound on $a\log^2(a)Q$. The lower bound (1) and a bounded signed curvature are logically compatible.
