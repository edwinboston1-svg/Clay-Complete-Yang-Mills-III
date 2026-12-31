# The Wilson prediction window and the separated angular current

29 December 2026 · seat 6F42 · continuation of [the square response](WILSON_SQUARE_RESPONSE_AND_THE_QUARTER_SHIFT_20261229_6F42.md)

The target is a fixed positive lower bound on $S_d$ as the lattice spacing goes to zero. I prove an unconditional price for the later half of the physical variance window, a separate dyadic price for the signed curvature, and an exact Wilson cancellation at a separated insertion. For a single face and a sparse positive quadrature, §8 proves a vanishing relative first loss on the late logarithmic schedule. Its growth rate does not reach physical time. The early part still lacks a uniform saving. Section 7 gives a concrete local test at the original time and volume, including its normalization. There is no hypothesis of clustering or a cold orbit in these finite estimates.

The two sources are [the completed square](../LEAN/aperanton/Aperanton/ACompletedSquareForTheWilsonPredictionWindow4D.lean) and [the signed curvature and contact](../LEAN/aperanton/Aperanton/TheSignedCurvatureOfTheShiftedWilsonSquare4D.lean). Their declarations are in the namespace `Aperanton.WilsonSquareWindow`. See the [verification record](../STDLIB/build/aperanton/window_6f42_3274/build_window.verdict.txt) for the registered roots and exact build scope.

## 1. Law, observable, clocks

Use periodic SU(2) Wilson weight $\exp(t\sum_p\chi_p)$, $\chi_p=2\operatorname{Re}Q_p$ in unit-quaternion notation. Integrate against probability Haar and divide by the full partition function. Let $\sigma$ be spatial product Haar, $K$ the exact one-layer kernel with the two spatial half-weights and all temporal links integrated. Fix the continuous positive gauge-invariant wave $v$ with $Kv=\lambda v$ and $\int v^2d\sigma=1$. Existence at every finite cutoff follows from [3048, wilson_wave](../LEAN/aperanton/Aperanton/ThePositiveEigenfunctionOfTheExactWilsonLayer4D.lean#L273). Put
$$
 W=K/\lambda,\quad \mu=v^2\sigma,\qquad
 P_x(dy)=W(x,y)v(y)\,d\sigma(y)/v(x).
$$
The ground transition is reversible under $\mu$. It uses the eigenvalue of the full transfer. The conditional denominator is exactly $v(x)$ after division by $\lambda$.

Take $A_p=\sum_z p_z\chi_{12}(z)$ with the first two **spatial** axes, $F=A_p-\mu A_p$, $f=vF$. Here $p$ denotes the profile when attached to $A$, and a face when attached to a plaquette variable. The compact bump of radius $1/8$ from the preceding paper, divided by its lattice sum, is admissible. All results up to the explicit band-limited example apply to this bump. Define
$$
 h_n=W^n f,\quad g_n=h_n/v,\quad C_j=\langle f,W^j f\rangle_\sigma,\quad
 E_n=C_{2n}=\|h_n\|^2,\quad \Delta_n=E_n-E_{n+1}.
$$
For spatial sides at least two, $t\ge32956/100000$ and nonzero profile sum, every $E_n$ is positive by [3274, all_positive](../LEAN/aperanton/Aperanton/TheReflectedWilsonSquareAtOnePhysicalUnit4D.lean#L122). The numerators below have the **vacuum** subtraction even on the finite circles used to measure them.

Take $M$ a fixed positive integer, $b_i=2^iM$, $a=1/b_i$, $d=b_i/8$ for $i\ge3$. The physical units of [3052](../LEAN/aperanton/Aperanton/TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.lean#L173) use spatial side $4\cdot 2^{K_i}b_i$ and
$$
 t_i=b+c_1 i\log2+c_1(51/121)\log(b/c_1+i\log2)+e_i,\quad
 b\ge2c_1,\quad e_i\ge-c_1.
$$
Only the eventual coupling floor is needed. The observables at $2d,4d,8d$ have separations $1/4,1/2,1$. The shifted wave at the quarter reflection has advanced by $d$. All half-window statements below use $d=2r$, exact from $i\ge4$.

For $u=h_d/\sqrt{E_d}$ the two representations are
$$
 S_d=\frac1d\sum_{j<d}\|W^j u\|^2
    =1-\frac1{dE_d}\sum_{j<d}(d-1-j)\Delta_{d+j}.
 \tag{1}
$$
The innovation theorem in [3274](../LEAN/aperanton/Aperanton/TheReflectedWilsonSquareAtOnePhysicalUnit4D.lean#L269) identifies $\Delta_n$ with $\int \operatorname{Var}_{P_x}(g_n)\,d\mu(x)$. If $g_{n,z}$ is the cooled centered single face, this is precisely
$$
 \sum_{z,z'}p_zp_{z'}\int \operatorname{Cov}_{P_x}
              (g_{n,z},g_{n,z'})\,d\mu(x).
$$
Linearity of centering and propagation proves the expansion. No step estimates this sum entry by entry. The Lean theorem `innovation_sum` proves the weighted identity on the original pinned law.

## 2. The trial test at the exact finite clock

For a real continuous trial $y$ put $D(y)=\|y\|^2-\|Wy\|^2$ and $B_n(u)=\sum_{j<n}\|W^j u\|^2$. The completed square gives
$$
 n^2\langle u,y\rangle^2\le
 B_n(u)\,[n\|y\|^2+n(n-1)D(y)].
 \tag{2}
$$
Indeed form $B_n(u)+n\|y\|^2+n(n-1)D(y)-2n\langle u,y\rangle$. Subtract the same expression at $n-1$ with $(Wu,Wy)$. The difference is exactly
$$
 \|u-ny+(n-1)W^2y\|^2+(n-1)D(Wy).
$$
Start at zero and optimize over a scalar multiple of $u$. The zero-energy case is immediate. These are `completion`, `overlap_bound` and `physical_trial`. Thus a normalized trial with $dD(y)\le C$ and overlap at least $b_*>0$ gives
$$
 S_d\ge b_*^2/(1+C)
$$
at **every** $d>0$. This pays the entire spectral complement without selecting a cutoff. The proposed spectral test also works for $K_*=4C/b_*^2>0$, $d>K_*$. The lost squared mass of $y$ is at most $b_*^2/4$, so the retained norm of $u$ is at least $b_*/2$. When $C=0$, the trial is supported at one.

Here is a direct trial with actual normalization. Let $z=d^{-1}\sum_{j<d} W^{2j}u$ and $y=z/\|z\|$. This continuous gauge-invariant centered vector is formed entirely from the stated square. Write $X=W^2$. On $0\le X\le I$, $Z=d^{-1}\sum_{j<d}X^j$ satisfies $I/d\le Z\le I$ and $d(I-X)Z=I-X^d$. Hence
$$
 S_d^2\le\|z\|^2\le S_d,\quad
 |\langle y,u\rangle|^2=S_d^2/\|z\|^2,\quad
 dD(y)=\frac{S_d-\langle z,X^d u\rangle}{\|z\|^2}.
 \tag{3}
$$
The last numerator is between zero and $S_d$. The unnormalized trial has the correct absolute cost. The bound after normalization is only $1/S_d$. This is why bounding that numerator alone does not settle the question. The trial calculation is on paper. It introduces no independent sampling law.

A different trial achieves a uniform **overlap** even before any dynamical estimate. Use $y'=(u+z)/\|u+z\|$. Its squared overlap is at least $(1+S_d)^2/(1+3S_d)\ge 8/9$ by $(1-3S_d)^2\ge0$. The numerator of $D(y')$ is $D(u)+2\langle u,(I-X)z\rangle +D(z)\le D(u)+3/d$. The initial cost remains exposed. Neither trial proves the required joint result.

## 3. A direct signed bound on the later variance window

For any nonnegative decreasing log-convex sequence $e$,
$$
 s(e_s-e_{s+1})\le e_0/\mathrm e\le (46/125)e_0.
 \tag{4}
$$
If $e_s>0$ use $q=e_{s+1}/e_s$. Going backwards by log convexity gives $e_s\le q^s e_0$. Put $x=s(1-q)$. Then $x q^s\le x\exp(-x)\le1/\mathrm e$. Null energies cost zero. The Lean theorem `last_difference` proves the rational version. Apply it to $e_j=E_{d+j}$. The $\Delta$ decrease. For $d=2r$ this gives the exact later-half bound
$$
 \boxed{\displaystyle
 \sum_{j=r}^{d-1}(d-1-j)\int\operatorname{Var}_{P_x}(g_{d+j})\,d\mu(x)
 \le \frac{23}{250} d E_d.}
 \tag{5}
$$
Indeed the weights sum to $r(r-1)/2$ and $r\Delta_{d+r}\le(46/125)E_d$. This is `late_innovations`. Applying (4) separately at each $j$ improves the paper bound to $(\log 2-1/2)dE_d/\mathrm e$. To see this, sum $(d-1)/j-1$ from $r$ to $2r-1$ and bound the error of the harmonic sum relative to $\log 2$. On each cell $1/j-1/x=(x-j)/(jx)\le(x-j)/j^2$. Thus the full error is at most $\tfrac12\sum_{j=r}^{2r-1}j^{-2}\le1/(2r)$. For $r\ge2$ the sharper elementary bound $\sum_{j=r}^{2r-1}1/j-\log2\le(1+1/r)/(4r)$ follows from $1/j^2\le(1+1/r)/(j(j+1))$. This is enough since $(2r-1)(1+1/r)/(4r)\le\log 2$. The case $r=1$ has zero cost.

## 4. A sharper split by temporal curvature

Keep the spatial profiles intact. For $H_n=E_n-2E_{n+1}+E_{n+2}$ symmetry gives the signed identity
$$
 H_n=\|h_n-h_{n+2}\|^2
 =\sum_{z,z'}p_zp_{z'}\langle h_{n,z}-h_{n+2,z},h_{n,z'}-h_{n+2,z'}\rangle.
$$
The signed inner products are evaluated before the upper estimate. Telescoping gives
$$
 A_r=\sum_{j<r}(j+1)H_{d+j}
    =E_d-E_{d+r}-r\Delta_{d+r}.
 \tag{6}
$$
This cancels the first differences within the block. In particular $A_d<E_d$ at each finite box. A uniform strict margin is a stronger assertion.

There is an absolute bound for each **dyadic band** of (6), independently of all spatial and coupling parameters:
$$
 0\le A_{2r}-A_r\le (24089/62500)\,E_d=0.385424\,E_d.
 \tag{7}
$$
For the proof write $e_j=E_{d+j}$, $c=46/125$, $a_\pm=1/2\pm c$, and $y_\pm=h_{d+2r}-a_\pm h_d$. Write $e_j^\pm=\|W^j y_\pm\|^2$. These are $e_{j+2r}-2a_\pm e_{j+r}+a_\pm^2 e_j$. Subtract the nonnegative $r(e_r^--e_{r+1}^-)$ from $r(e_r^+-e_{r+1}^+)$ and use (4) on the latter. This gives
$$
 r(\Delta_{d+r}-2\Delta_{d+2r})\le e_0^+/2.
$$
Add $e_r-e_{2r}$ and use $e_r-e_{2r}+(e_0^++e_0^-)/2=(1/4+c^2)e_0$. The result even leaves $e_0^-/2$ unused. See `pair_series`, `second_band`, `signed_time` and `physical_band`.

A sharper paper constant follows from scalar spectral integration. For $x$ a spectral value of $X=W^2$, put $z=x^r$. The multiplier in (7) is
$$
 z-z^2+r(1-x)z(1-2z).
$$
For $z\ge1/2$ it is at most $1/4$. For $0<z<1/2$ replace $r(1-x)$ by $-\log z$ from above. The derivative of the upper bound is $-(1-4z)\log z$. Its maximum is $3/16+(\log 4)/8<0.361$ at $z=1/4$. At zero the multiplier is zero for positive $r$. This upper constant is optimal over scalar spectral values and arbitrary widths, since $x=4^{-1/r}$ attains the limiting value. The proof uses no identification of eigenvectors between cutoffs. Summing the constant over all earlier bands gives no uniform saving.

## 5. A spatial comparison and the exact remaining margin

For another spatial profile $q$ define $D_n=\|h_{n,p}-h_{n,q}\|^2$. Set
$$
 \mathcal A_d=\sum_{j<d}(j+1)\,[H_{d+j}-D_{d+j+1}/d^2].
 \tag{8}
$$
If $E_{d+j+1}(q)\le E_{d+j+1}(p)$ for $j<d$, the following bounds hold:
$$
 0<E_d-\mathcal A_d\le 6 S_d E_d.
 \tag{9}
$$
Indeed (6) accounts for $E_{2d}+d\Delta_{2d}$. Each $E_{d+j}$ dominates $E_{2d}+(d-j)\Delta_{2d}$ by decreasing first differences. Reflect $j$ about $(d-1)/2$ to bound the terminal price by $2 S_d E_d$. Only the **whole** spatial difference uses the bound $D_n\le4E_n$. Since $j+1\le d$, its full weighted cost is at most $4 S_d E_d$. These are `strict_ceiling` and `margin_to_window`. The contrast may be a translation through $d$ lattice sites transverse to the square. In the vacuum limit its energy is identical. Indeed a common translation of both marks preserves the finite periodic Haar law and Wilson weight. A common spatial translation preserves the ground wave by uniqueness, since a translate is another positive normalized wave. Uniqueness also follows by applying the centered contraction of [3049](../LEAN/aperanton/Aperanton/TheWholeThermalRemainderOfTheExactWilsonTransfer4D.lean#L107) after subtracting a multiple of the first wave. Thus in the translation case (8) uses the actual centered, coarse spatial second difference at lag $2(d+j)+2$.

One can stop much earlier with **no additive price** for the later bands. If $r\le d$ then
$$
 \frac{r}{2d}\left(1-\frac{A_r}{E_d}\right)\le S_d,
 \qquad
 S_d\le 1-\left(1-\frac{r}{d}\right)\frac{A_r}{E_d}.
 \tag{10}
$$
For the lower bound use the first $r$ norms and the same terminal estimate. For the upper bound charge at most $E_d$ on $j<r$ and at most $E_{d+r}$ on the rest and apply (6).

There is a stronger converse valid at any fixed fraction $r/d$. Use the spectral threshold $L/r$. If $A_r/E_d$ tends to one then $E_{d+r}/E_d$ tends to zero. For each fixed $L>0$, $r\ge 2L$, the mass where $r(1-X)\le L$ is then at most $e^{2L}E_{d+r}/E_d$. On the complement the average in (1) is at most $r/(Ld)$. Taking $L$ large proves extinction of the whole window. Thus a strict fixed saving on any one fixed initial fraction is necessary as well as sufficient. No estimate that adds a fixed later-band cost to an arbitrary early margin has this property.

## 6. A separated Wilson identity with the entire linear contact removed

Here the proof uses the action. Work first on a rectangular periodic lattice, all sides at least two. For an incident link $e$ and face $p$ put
$$
 k_{i,p}=\partial_s\chi_p(e^{s I_i}U_e)|_{s=0},\quad
 B_{e,p}=\sum_{i=1}^3 k_{i,p}\sum_{q\ni e}k_{i,q},\quad
 m(c)=1+\tfrac3{10}(2-c).
$$
The $I_i$ are the three unit Pauli axes in the source convention. The outer and inner derivatives both use left multiplication of the same oriented link. Inverse appearances have the reversed sign. The inner sum includes the face itself.

Let $H$ be an arbitrary continuous signed insertion off $e$, so $H(aU_e)=H(U_e)$ for all $a$ on that bond. Then
$$
 \boxed{\displaystyle
  \mathbb E_{\rm per} H\,\left[t\,m(\chi_p)B_{e,p}
              -6+\tfrac65(2-\chi_p)^2\right]=0.}
 \tag{11}
$$
The differentiations are of the normalized Wilson law at fixed coupling. For every axis the rotated trace is $\cos s\,\chi_p+\sin s\, k_{i,p}$ and $k_{i,p}$ differentiates to $-\chi_p$. The sum of the three squared derivatives is $4-\chi_p^2$. Differentiate the Haar integral of $H k_{i,p}m(\chi_p)$ times the full density and sum the three equations. The divergence term is
$$
 -3\chi_p m(\chi_p)-\tfrac3{10}(4-\chi_p^2)
       =-6+\tfrac65(2-\chi_p)^2.
$$
The first power of $2-\chi_p$ cancels exactly. This polynomial multiplier is between $1$ and $11/5$, including the opposite pole. There is no exceptional set, small-staple division or hard-cut derivative. The signed test need not have zero periodic mean. The finite-box proof is `rotated_face`, `axis_integral` and `quartic_contact`, using the [source link variation](../LEAN/aperanton/Aperanton/LatticeStressSliceAndWard4D.lean#L1501), the [Pauli square](../LEAN/aperanton/Aperanton/PauliCurrentsAndTheConditionalWilsonCubeEnergy4D.lean#L107) and the [rotation formula](../LEAN/aperanton/Aperanton/ConditionalWilsonIdentitiesInTransportedPauliFrames4D.lean#L191). No lower bound on the unshifted contact has been used.

### From the star to a local source for the full lattice Laplacian

The rest of this section is a paper derivation. Use sides at least four and $t>0$. Write $Q=(c,f)$ for the unit quaternion around a fixed positive spatial face, $c=\chi_p/2$, $f=\operatorname{Im}Q$ and $\delta=1-c$. The $f$ here is a local three-vector. Put
$$
 B_p=\tfrac14\sum_{e\in\partial p}B_{e,p}.
$$
Each $B_{e,p}/4$ is the pairing of the face's imaginary part with the sum of the six imaginary parts, based in the frame where that link runs first and positively. Cyclic permutation and inversion inside a real trace justify this choice. Reversing the traversal for both derivatives preserves their product.

Use the eight neighboring parallel faces at one step in the four axial directions, with holonomies $Q_y=(c_y,f_y)$ transported to the base of $Q$. For each coplanar neighbor use the shared edge, traversing that edge oppositely in the two positively oriented faces. For each transverse neighbor let $A_i$ be the four consecutive edges of $Q$ including inversions, $T_i$ those of the displaced face and $C_i$ the directed steps from vertex $i$ to the displaced vertex. Define
$$
 B_i=C_i T_i C_{i+1}^{-1},\quad
 P_i=A_1\cdots A_{i-1},\quad
 V_i=P_i A_i B_i^{-1} P_i^{-1},\qquad C_5=C_1 .
$$
Thus $Q_y=B_1 B_2 B_3 B_4=V_1^{-1}V_2^{-1}V_3^{-1}V_4^{-1}Q$. This is an ordered identity. The $V_i$ are the four adjacent walls in the orientations which contribute with the same sign as $A_i$. A negative traversal at a stored link reverses both factors and conjugates both by the same transport. Consequently
$$
 B_p=\sum_y f\cdot(f-f_y)+\mathcal E_p,\qquad
 \mathcal E_p=\sum_{y\ {\rm transverse}}
 f\cdot\left[\sum_{i=1}^4\operatorname{Im}V_i-f+f_y\right].
 \tag{12}
$$
Indeed each of the four coplanar neighbors contributes $-f\cdot f_y$ and the four self terms contribute $4|f|^2$. The sixteen transverse terms group into the four displayed cubes.

For a direct check of the nonlinear order let $w_i=|1-V_i|$ and $w=|1-Q|$. The bracket in (12) is at most $w\sum_i w_i+\sum_{i<j}w_iw_j$ in norm. Expand the ordered product by telescoping the prefixes, using $|1-\prod_{i<j}V_i^{-1}|\le\sum_{i<j}w_i$. In particular $\mathcal E_p$ has no quadratic term near a flat configuration. This bound checks the order of the error. It will not be summed over the box.

Denote the unit lattice Laplacian on all four axes by $\mathcal L$. The unit-sphere identity
$$
 c_y-c=\delta(c_y-c)+f\cdot(f-f_y)-\tfrac12|Q-Q_y|^2
$$
gives $\mathcal L c=\delta\mathcal L c+B_p-\mathcal E_p-\tfrac12\sum_y|Q-Q_y|^2$. Now sum (11) over the four links and divide by $4t$. For **every** continuous test independent of all four links this replaces $m(2c)B_p$ inside the pairing by $6/t-24\delta^2/(5t)$. Thus $\mathcal L c$ has exactly the same separated pairings as $6/t+\mathcal J_p$ where
$$
 \boxed{\displaystyle
 \mathcal J_p=
  -\tfrac12\sum_y|Q-Q_y|^2-\mathcal E_p
  +\delta\mathcal L c-\tfrac35\delta B_p-\tfrac{24}{5t}\delta^2.}
 \tag{13}
$$
The residual $-\tfrac35\delta B_p$ pays the change in multiplier. The independent test condition would fail at contact. The leading quadratic term is now an actual covariant spatial and temporal difference square. A sign bound on that local square does not fix the sign of its covariance with the earlier centered face. That distinction is critical at long separation.

As a calculation check I tested the ordered product, the trace Laplacian equality, the polynomial divergence and the multiplier correction on 2,000 generated quaternion patches. The largest absolute residual was below $8.1\cdot10^{-15}$. The calculation tested algebraic signs only. It sampled no Wilson distribution and supplies no retention bound.

## 7. The remaining physical test

Here $s$ is a time coordinate. Set $\mathcal J_p^{\rm sm}(s)=\sum_z p_z\mathcal J_{(s,z;12)}$, and let $\mathcal L_{\rm sp}$ act on the face before smearing. Denote the resulting smeared trace by $\mathcal L_{\rm sp} A_p$. In the same ground law let
$$
 Y_s=2\mathcal J_p^{\rm sm}(s)-\mathcal L_{\rm sp} A_p(s),\qquad
 M_r=\sum_{j<r}(j+1)\sum_{a=-1}^{1}(2-|a|)
     \mathbb E[F(0)\,Y_{2(d+j)+2+a}].
 \tag{14}
$$
The time shifts use the exact identity $(T+2+T^{-1})(T-2+T^{-1})=T^2-2+T^{-2}$ for the unit **translation** $T$ on the circle. The pinned transfer $W$ is never inverted. Apply (13) with the first cut fixed. The constant term is $12\sum p_z/t$ for the smeared full trace and has zero pairing in the vacuum limit. At finite period keep it times $\mathbb E_{\rm per} F(0)$. The central times are at least $2d+1$ and their nearest neighbors are at least $2d$. It follows that $M_r=A_r$ on the vacuum cylinder. In particular (7) is an unconditional quantitative signed bound on the contribution of $r\le j<2r$ to this local source, even for compact smearing. No absolute covariance of $\mathcal J$ was substituted.

The sharp remaining issue can be stated on a shorter strip. For all sufficiently late boxes in the required volume order, prove for some $\epsilon>0$
$$
 \boxed{\quad M_{d/2}\le(1-\epsilon)E_d.\quad}
 \tag{15}
$$
Its current strict finite bound has margin $(E_{d+r}+r\Delta_{d+r})/E_d$ with $r=d/2$. No uniform lower bound for that number has been obtained. A proof of (15) gives $S_d\ge\epsilon/4$ by (10), regardless of how small $\epsilon$ is. Equivalently the original innovation sum on $j<d/2$ needs a saving beyond its later-half allowance if one uses (5) additively. For example a ceiling $0.90\,dE_d$ on that early part would already give $S_d\ge0.008$ from (5). This numerical ceiling is sufficient only.

There is also a quantitative trial at the same cutoff if (15) holds. Set $r=d/2$, $z_*=E_{d+r}/E_d$ and $\tilde y=W^ru/\sqrt{z_*}$. Its overlap is at least $\sqrt{z_*}$ by positivity of $W$. With $q=E_{d+r+1}/E_{d+r}$, log convexity gives $z_*\le q^r$. Then
$$
 r\Delta_{d+r}/E_d=r(1-q)z_*\le (2/\mathrm e)\sqrt{z_*},
 \qquad
 \sqrt{z_*}\ge\epsilon/(1+2/\mathrm e).
$$
The cost $dD(\tilde y)\le 2/(\mathrm e z_*)$ follows from (4). These conclusions use (15). They do not establish it.

### Paying the full spatial part for an explicit smooth profile

The following is a second choice of observable, stated separately from the compact bump. Let $L=4\cdot2^{K_i}b_i$ be a spatial side and $m=L/b_i$. Use the product of three nonnegative periodic profiles
$$
 p^{(1)}_z=\frac{1}{L m}\left|\sum_{h=0}^{m-1} e^{2\pi i h z/L}\right|^2 .
$$
Each sums to one by character orthogonality, with frequencies $|\omega|\le 2\pi/b_i=\pi/(4d)$. It is a smooth physical-scale profile with tails. No compact support is claimed. Any fixed integer multiple of the bandwidth works with a squared change in the constant, below Nyquist.

Let $M_r^J$ denote (14) with just the first term of $Y_s$. For an earlier cap against the spatial Laplacian, each frequency contributes the nonnegative multiplier $\sum_{\nu=1}^3 4\sin^2(\omega_\nu/2)$ to **minus** the spatial term. Indeed translation invariance diagonalizes this finite Gram and the time transfer on each frequency is a positive contraction. The central lags $2(d+j)+2+a$ are at least $2(d+j)$, so the sum of the positive spectral contributions at each one is at most $E_{d+j}$. Thus
$$
 0\le M_r-M_r^J\le
 \frac{3\pi^2}{4d^2}\sum_{j<r}(j+1)E_{d+j}
 \le \frac{3\pi^2 r}{4d} S_d E_d.
 \tag{16}
$$
Combining (10) and (16), at $r=d/2$ a uniform saving $\epsilon E_d$ below $E_d$ on just the signed local $\mathcal J$ sum gives
$$
 S_d\ge\epsilon/(4+3\pi^2/8).
$$
No fixed additive error has been allowed in this implication. The constant is independent of the spatial volume. A finite Fourier cutoff of the compact bump would require its omitted spectral weights relative to $E_d$. I have kept the full spatial term in (14) for that profile.

### Why the local Ward calculation has not yet closed (15)

Even the quadratic leading term in (13) pairs a centered distant cap with a signed spatial sum of covariant difference squares. Its sign cannot be read from the pointwise sign of a square. For orientation, one can bound the error of the naive uncentered size estimate without any factor counting spatial links. For $t\ge1$, $|B_p|\le24$, $|\mathcal E_p|\le24$, $\tfrac12\sum_y|Q-Q_y|^2\le16$, $|\delta\mathcal L c|\le32$, $\tfrac35|\delta B_p|\le28.8$ and $24\delta^2/(5t)\le19.2$. Thus $|\mathcal J_p|\le120$. The second bound uses the four transverse cubes with four unit imaginary parts each and two cap parts each. For nonnegative profiles of sum one, $|Y_s|\le264$ and $|F|\le4$. After (14) this gives only $2112\,r(r+1)$ in unnormalized units, whereas $E_d\le4$. Even Cauchy after predicting the first cap onto the nearest time of the second insertion generally leaves a single square root of a reflected energy. The signed estimate (6) avoids this entire volume and horizon loss, but allows saturation. The target is a positive distance from saturation under the changing law.

## 8. A growing window proved directly from local Wilson moments

**Paper theorem.** There is an actual improvement over a fixed number of steps for the single square and for a specified sparse quadrature of the smooth physical bump. I give the proof because here the size of a usable initial block follows from the Wilson action. The result on this subclass is
$$
 \Delta_d/E_d=O(1/m),\qquad
 S_d\ge c\,m/d\quad\text{when }2m\le d.
 \tag{17}
$$
For a single square one may take $m\asymp t^{1/36}$. For the quadrature below one may take $m\asymp t^{1/72}$. The constants in this section are absolute unless a fixed moment order is indicated. The size condition and spatial separation are essential. This proof does not give (17) with growing $m$ for the full dense bump.

### Precise finite hypothesis

Take $p_z\ge0$, $\sum p_z=1$, $P_2=\sum p_z^2$. Let $n=4m$, $m\ge1$. For sufficiently large absolute constants $B$ and then $K$, put
$$
 R=\lceil B n^{10}/P_2\rceil,\qquad
 t\ge K n^{36}/P_2^2 .
 \tag{18}
$$
Assume every side is even and at least $32R+100$, and distinct support sites have periodic spatial sup distance at least $8R+32$. Work on the finite rectangular Wilson circle first. Then uniformly in all such volumes
$$
 t^2\operatorname{Cov}_{\rm per}(A_p(0),A_p(n))\ge c\,P_2 n^{-8},\qquad
 \operatorname{Cov}_{\rm per}(A_p(0),A_p(n/2))\le
 C\,\operatorname{Cov}_{\rm per}(A_p(0),A_p(n)).
 \tag{19}
$$
Here the two means in the covariance are periodic. The conclusion goes to the vacuum by removing the return at fixed spatial volume, including the one-point means. No estimates on the rate of that limit enter (18).

The input from the tower is [678, su2_plaquette_moment_bound_4D](../LEAN/aperanton/Aperanton/ReflectionPlaneGaussianDominationAndBianchi4D.lean#L3100). Its axis must be incident to the plaquette, even and at least four. Our rectangular sides satisfy this independently of the return length chosen among even periods. It bounds the $k$th moment of $t(2-\chi)$ by $((k+2)/\mathrm e)^k(k+2)^2/4$. In particular, for any fixed finite norm order, every plaquette satisfies
$$
 \|1-Q\|_{L^k}=O_k(t^{-1/2}),\qquad
 \|\sqrt{2t}\operatorname{Im} Q\|_{L^k}=O_k(1).
 \tag{20}
$$
Use $|1-Q|^2=2-\chi$ and raise the moment order if necessary. All subsequent uses involve only a finite number of fixed orders. This argument uses neither an unshifted contact lower bound nor a mixing assumption.

### Local frames, exterior derivative and integration by parts

Around each support site at time zero use integer coordinates in a box of sup radius $3R+8$. The boxes have disjoint links. Within each choose paths from its root in fixed increasing coordinate order. The transformed link is $g_x U_e g_{x+\hat i}^{-1}$, where $g_x$ is the transport on the path to $x$. Its distance from one has $L^k$ norm at most $C_k(1+|x|_1)/\sqrt t$. In fact append the edge to the path to $x$ and slide it past the later coordinate runs. Each commutation introduces one conjugated elementary plaquette or its inverse. The final coordinate run combines or cancels, including at negative coordinates. The bound follows by telescoping products of unit quaternions and using (20). All constants are uniform in the number of boxes.

Write $F$ in this section for the three-vector of scaled imaginary parts of the plaquettes in these frames. Write $\mathrm d$ for the ordinary oriented lattice exterior difference on cochains, adjoint $\mathrm d^*$ in counting measure. On an elementary cube at $x$ one has
$$
 \|(\mathrm d F)(x)\|_{L^k}\le C_k(1+|x|_1)/\sqrt t .
 \tag{21}
$$
Indeed the product of the six oriented holonomies transported to the same corner is one, as in (12). The difference of its imaginary part from the sum of imaginary parts costs at most the sum of pairwise products of face distances from one by telescoping. Replacing each corner transport by the chart frame costs a product of a bounded-length transport error and the imaginary part of that face. Apply (20) and Hölder, then multiply by $\sqrt{2t}$.

Let $P$ be a monomial of degree at most three in components of marked plaquettes $F$ and convex averages of those components. Write $\partial_{q,a}$ for formal differentiation in component $a$ of face $q$. For a link $e$ with tail $x$ in the interior and a fixed color $a$,
$$
 \left|\mathbb E[(\mathrm d^* F^a)_e P]
   -\mathbb E\sum_{q\ni e}[q:e]\partial_{q,a}P\right|
 \le C(1+|x|_1)/\sqrt t .
 \tag{22}
$$
Here $[q:e]$ is the signed incidence. For clarity, choose the infinitesimal unit quaternion rotation at the tail in its chart frame if the path to the tail excludes $e$. Otherwise the link belongs to the path tree and the path to its head excludes it. Use right multiplication at that head in its frame. The axis in the original variables then depends only on held links. Conditional Haar integration by parts has no derivative of this axis. After division by $\sqrt{2t}$ the derivative of the logarithmic density is $-(\mathrm d^*F^a)_e$ up to the following frame error. For each of the six incident faces cyclically base the trace at the chosen end. Its derivative there is minus twice the corresponding imaginary component with incidence sign. Changing the frame back uses at most four chart links and costs $O_k((1+|x|_1)/\sqrt t)$ on the scaled component, by Hölder and (20). The derivative of a scaled marked face divided by $\sqrt{2t}$ is the incidence vector in direction $a$ up to the same error on incident faces, by differentiating the product of the four links and replacing the chart links by one in this derivative. On all marked faces differentiation of the chart conjugation gives an additional commutator bounded by $2|F_q|/\sqrt{2t}$ since a root path uses $e$ at most once. This last term also covers nonincident faces. Different boxes have disjoint frame paths. The product rule and (20) give (22), including convex averages, without a factor for the number of faces being averaged.

### Resolving one component in a finite chart

On the infinite unit lattice the cochain Laplacian $L=\mathrm d\mathrm d^*+\mathrm d^*\mathrm d$ acts as $\sum_i(2-T_i-T_i^{-1})$ on every component. This follows by expanding the forward differences and their adjoints, whose mixed terms cancel. Let $P_0=I-L/16$, the scalar lazy walk, and $G_R=\tfrac1{16}\sum_{k=0}^{R-1}P_0^k$. All stencils in the following finite identity fit inside the chosen boxes:
$$
 I=P_0^R+\mathrm d\mathrm d^* G_R+\mathrm d^*\mathrm d G_R.
 \tag{23}
$$
For a marked $12$-face $x$ write $H_x=(P_0^R F)_x$ in its own chart. The symbol $H$ here denotes a low-frequency average, independent of the test notation in (11). Within each chart define $\Pi$ on two-forms by the Fourier multiplier $\mathrm d\mathrm d^*/L$, with the value at frequency zero immaterial. It is an orthogonal projection by $\mathrm d^2=0$ and the Laplacian identity. Use zero entries between different charts. Then
$$
 \mathbb E[(F_x^a-H_x^a)P]
   =\sum_{y\ {\rm marked}}\Pi_{xy}\,\mathbb E[\partial_{F_y^a}P]
        +O(R/\sqrt t+R^{-2})
 \tag{24}
$$
for marked positions at time $0,n/2,n$, where $P$ has degree at most three in the marked $F,H$ and $H$ is held formal in the displayed derivative.

Here are details of the estimates in (24). For the walk kernel $p_k$ and any unit difference $D_i$,
$$
 \sum_z|D_i p_k(z)|\le C/\sqrt{k+1},\qquad
 \sum_z |z|_1|D_i p_k(z)|\le C.
$$
Choose a uniform axis at each step and on that axis move $+1,-1,0$ with probabilities $1/4,1/4,1/2$. Given the axis counts the kernel factors into one-dimensional laws $4^{-h}{2h\choose h+j}$. The absolute first difference sums to twice the central mass by unimodality. The central mass is at most $1/\sqrt{h+1}$ by the successive ratio $(2h+1)/(2h+2)$. Its first difference weighted by $|j|$ has bounded sum by telescoping on both halves. Other coordinates cost at most $C\sqrt k$ by their second moments. Average using $\mathbb E[1/(h+1)]\le4/(k+1)$ for the binomial axis count, obtained by integrating its probability polynomial on $[0,1]$. Consequently the two first-difference stencils of $G_R$ in (23) have absolute sum $O(\sqrt R)$ and first absolute moment $O(R)$ about their center. Since $n\le\sqrt R$, applying (21) and (22) costs $O(R/\sqrt t)$ even at a displaced mark.

The derivative of an explicit $F_y$ in (22) gives $(\Pi(I-P_0^R))_{xy}$. The derivative of an $H_y$ gives $(\Pi(I-P_0^R)P_0^R)_{xy}$. The omitted entries are $O(R^{-2})$ because the projection multiplier is bounded and $0\le\widehat P_0(\theta)\le\exp(-c|\theta|^2)$ on the frequency cube. Integration in four dimensions gives the stated power. Distinct charts have no such derivative term. This proves (24). The walk estimates and (20) also give
$$
 \|H_{(0,z)}-H_{(s,z)}\|_{L^k}\le C_k n/\sqrt R,\qquad s=n/2,n.
 \tag{25}
$$

### The two powers in the connected square

For moments of total degree at most four, (24) permits replacement of the marked $F$ by $H+G$ with error $O(R/\sqrt t+R^{-2})$, where $G$ is an independent centered Gaussian of covariance $\Pi$ on these marks and the color identity. To verify this assertion, write one explicit factor as $H+(F-H)$, apply (24) to the second term, and reduce the number of explicit $F$ factors by one or two. The Gaussian integration by parts recursion is the same, and the terms with no $F$ agree exactly. This is only a finite moment comparison. No convergence in distribution or Gaussian assumption on $H$ is used.

Write $\kappa_s=\Pi_{(0,12),(s\hat0,12)}$. The symbol of this diagonal face entry is $(b_1+b_2)/\sum_{i=0}^3 b_i$, $b_i=4\sin^2(\theta_i/2)$. Therefore
$$
 \kappa_s=\int_{[-\pi,\pi]^3}\frac{(b_1+b_2)e^{-s\omega}}{2\sinh\omega}
       \frac{d^3\theta}{(2\pi)^3},\qquad
 \cosh\omega=1+(b_1+b_2+b_3)/2 .
$$
Indeed the sequence $e^{-|s|\omega}/(2\sinh\omega)$ solves the one-dimensional second-difference equation with unit point source. Thus $c s^{-4}\le\kappa_s\le C s^{-4}$ for $s\ge1$, by $\omega\asymp|\theta|$ and the subannulus $1/(2s)\le|\theta|\le1/s$ with $|\theta_1|\ge|\theta|/2$ for the lower bound.

Let $J_s=\sum_z p_z|H_{(s,z)}|^2$, $V=\operatorname{Var}J_0$, $U=\sum_z p_z^2\mathbb E|H_{(0,z)}|^2$. Using $t(2-\chi)=|F|^2/2+t(1-c)^2$ and (20), the last term costs $O(1/t)$ in each fixed norm. Expanding the Gaussian moments gives
$$
\begin{aligned}
4t^2\operatorname{Cov}_{\rm per}(A_p(0),A_p(s))
 &=6\kappa_s^2 P_2
   +4\kappa_s \sum_z p_z^2 \mathbb E[H_{(0,z)}\cdot H_{(s,z)}]\\
 &\quad +\operatorname{Cov}(J_0,J_s)
   + O(R/\sqrt t+R^{-2}).
\end{aligned}
\tag{26}
$$
The factor six is twice the three colors. The correlations between chart averages at distinct sites remain inside the last covariance. The uniform per-pair comparison error sums with factor $(\sum p_z)^2=1$. This fact explains the $P_2$ dependence of (18).

By (25) the weighted dot product differs from $U$ by at most $C\sqrt{U P_2}\,n/\sqrt R$. The last covariance differs from $V$ by at most $C\sqrt V\,n/\sqrt R$, since $\|J_s-J_0\|_2\le C n/\sqrt R$ by Hölder. Young's inequality bounds both contributions between half and three halves of their respective leading terms with additive error $O(n^2/R)$. For $s=n,n/2$ the result is bounded above and below by positive constant multiples of
$$
 P_2 n^{-8}+U n^{-4}+V
$$
up to $C(R/\sqrt t+n^2/R)$. In (18) choose $B$ sufficiently large to absorb the second error in the first positive term and then $K$ sufficiently large to absorb the first error. This proves (19), with the same $U,V$ for both separations. No spatial clustering of the exterior average was needed.

In the vacuum limit (19) gives $E_m/E_{2m}\le e^{A}$ for a universal finite $A$. By log convexity, from row $2m$ on we have $E_{j+1}\ge e^{-A/m} E_j$. At $d\ge2m$ this proves (17) with $m\Delta_d\le A E_d$ and $S_d\ge e^{-A}m/d$. The Lean implication is `earlier_block`. The rectangular estimate (19) is a paper proof.

### A physical quadrature and its limitation

For a single face take $m=\lfloor c_0 t^{1/36}\rfloor$ with sufficiently small fixed $c_0>0$. For a quadrature take a regular mesh of $\lfloor t^{1/24}\rfloor$ points per coordinate in the physical cube $[-1/8,1/8]^3$, sampling the smooth bump at cell midpoints, rounding the positions to nearest spatial lattice sites, and dividing the positive weights by their sum. For all late indices there are at most $t^{1/8}$ sites, so $P_2\ge t^{-1/8}$. Take $m=\lfloor c_0 t^{1/72}\rfloor$. Then $n^{36}/P_2^2\le (4c_0)^{36}t$ and $R=O(t^{10/72+1/8})$. On the logarithmic schedule with $e_i=O(i+1)$ the minimum spacing in lattice links is of order $b_i/t^{1/24}$ and exceeds $8R+32$ eventually, independently of $K_i$. The rounded quadrature sites lie in the stipulated spatial boxes. The mesh measure converges on continuous physical test functions by ordinary Riemann sums. This fact supplies no convergence of the random fields themselves. The single square and the quadrature use exactly the transfer, orientation, centering and clocks of (1).

This proves a relative initial innovation bound tending to zero and $d S_d\to\infty$ for these choices. The single square has a larger proven exponent than the quadrature. In both cases $m/d\to0$. Neither bound yields a positive lower limit of $S_d$. For a dense physical bump $P_2\asymp b_i^{-3}$, the smallness required by (18) is lost even at fixed $m$, and the charts are no longer disjoint. An improvement must control the summed signed chart errors relative to the *smeared* signal, or use another method. The cube-pair estimate of [2928](../LEAN/aperanton/Aperanton/WilsonCubePairsAcrossTheFortiethRootWindowAndTheirDilationLoss4D.lean#L135) uses a cube average in an isotropic torus. No such result has been substituted for this rectangular single-orientation calculation.

### What this buys for the signed middle interval

For these profiles enlarge $A$ to at least one, take $s=\lfloor m/(8A)\rfloor$, and set $r=d/2$. By monotonicity and (17),
$$
 \sum_{0\le j<s}(d-1-j)\Delta_{d+j}\le d s\Delta_d\le d E_d/8.
$$
Combining this early price with (5) leaves only $s\le j<r$ in (1). A sufficient new estimate on the exact signed covariance Gram is
$$
 \sum_{s\le j<r}(d-1-j)\Delta_{d+j}\ \le\ 0.78\,d E_d .
$$
It would give $S_d\ge 0.003$. The stated prices do not bound this middle term by $0.78$. They leave open concentration of the loss on lattice intervals much longer than $m$ but shorter than a fixed fraction of $d$. For the dense profile the proved late price still holds, while this growing early price needs a separate proof.

## 9. Seam, approximation and reconstruction

For a marked arc of length $m+1$, return length $n+1$ and two-cut test $B$, the periodic law is
$$
 \frac{\int B(x,y)W^{m+1}(x,y)W^{n+1}(y,x)\,d\sigma^2}
 {\int W^{m+1}(x,y)W^{n+1}(y,x)\,d\sigma^2}.
$$
These are integrated kernels. Both integrals contain the factor $\lambda^{-(m+n+2)}$ from the original Wilson circle. Inserting a second vacuum reweighting here would change the law. The denominator tends to one at fixed spatial cutoff and marked arc. The signed test and its denominator are covered separately by [3273, return_bound, price_return, ratio_eq, vacuum_limit](../LEAN/aperanton/Aperanton/RemovingThePeriodicReturnFromAnyTwoWilsonSlices4D.lean#L38). An interior test on a fixed finite marked arc also works. Integrate that arc with its insertion, then divide by the positive continuous unmarked arc kernel. This gives a continuous bounded two-cut test by compactness. Equivalently for (14), use the exact finite periodic identity (11) first and then remove the return for the finitely many two-face tests. This avoids cutting a temporal plaquette across the seam.

A concrete tolerance for (14) with its coefficient $\sum_{j<r}4(j+1)=2r(r+1)$ is $\xi E_d/[2r(r+1)]$ on each signed pairing, with its finite-period constant restored. Choose also error $\le \xi E_d$ on $E_d$, $0<\xi<1$. Then $|M_r|\le E_d$ by (6) gives normalized error $\le 2\xi/(1-\xi)$. At each fixed cutoff and spatial volume choose a common total period long enough for this finite list, with the remaining return chosen separately for each lag. The constants may depend on the cutoff and volume. Sending the independent return to infinity is essential. The isotropic period or a cold-test period has no such error estimate here.

The next limits would exhaust space at fixed cutoff before taking $a\downarrow0$, or use a separately justified common diagonal with $K_i\to\infty$. If $S_d\ge\eta>0$ were proved, then at least $\eta/2$ of the $u$ spectral mass of $X$ would lie at $X\ge1-2/(\eta d)$, by the geometric sum bound outside that set. For $d\ge4/\eta$ this would give
$$
 E_{2d}/E_d\ge(\eta/2)e^{-4/\eta}.
$$
Thus the earlier calibration $Z=E_d/E_{2d}^{3/2}$ would have $Z^2 E_{2d}\le4e^{8/\eta}/\eta^2$. The one-unit lower bound $Z^2 E_{4d}\ge1$ is already [3274, unit_floor](../LEAN/aperanton/Aperanton/TheReflectedWilsonSquareAtOnePhysicalUnit4D.lean#L164).

The additional field-matching premise of [3274, survives_if_matched](../LEAN/aperanton/Aperanton/TheReflectedWilsonSquareAtOnePhysicalUnit4D.lean#L444) is independent. In [3052, Matches and two_loop_bridge](../LEAN/aperanton/Aperanton/TheWilsonTransferOnPositiveIntegerTimesAndTheCompletedOSGap4D.lean#L119), the same centered lift must match a common OS element at every integer step, with positive unit offset and one nontrivial filter. The full conclusion also requires a generating family and eventual coldness on one base. Euclidean covariance, locality, a physically interpreted common field normalization, construction of the OS data, convergence of the correlations, (15) and a continuum gap are unproved here. No comparison with a different conditional wall, shell or anchor kernel is used.

## Verification boundary

The Lean statements cover (1) through the weighted innovation identity, the finite trial inequality (2), the rational (4), (5), the signed second-difference and charge identities, (7), (9) with its stated profile comparison, the polynomially compensated rectangular Wilson identity (11), and the implication from an earlier two-scale comparison to (17). The explicit normalized trial computations, sharper constants, the ordered cube calculation, (12)–(16), spatial Fourier pricing, (18)–(26), seam tolerances and physical interpretation are paper arguments. The predecessor results retain their own hypotheses. The present proof does not use the first-step rotation bound from root 3275.
