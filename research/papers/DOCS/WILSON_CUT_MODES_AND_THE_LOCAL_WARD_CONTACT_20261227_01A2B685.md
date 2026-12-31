# The Wilson edge after conditioning on the wires

**Finite SU(2) rectangles · 27 December 2026 · III · 01A2B685**

The target is [(33) of the single-reading paper](WILSON_THE_SINGLE_SHARP_READING_AND_TWO_CONDITIONAL_INCREMENTS_20261227_01A2B685.md#L600), E, at `3317b1a55c004a00b0b4b7c7a72eb98864c962f7`. I get two estimates for the actual source. The first pays for discarding all but a finite part of the physical time transfer spectrum at **every** prescribed step. The second suppresses the projection of the centered cell on the slow collar spectrum at late couplings. The remaining signed matrix element does not have a proved bound on the scale of (33).

The two spectra play different roles. The rank estimate concerns propagation between the two spatial cuts. The frequency in the sharp reading counts changes of sign between two conditional projections on the short field. No identification of their eigenvectors or gaps is used.

## 1. The source and the quantifiers

Take any base $M=2^j$, $j\ge22$, any rung $i\ge0$, and hold the following quantities fixed throughout that step.
$$
 N=2^i M,\qquad c_0=11/(6\pi^2),\qquad t_{-1}=.32957,\quad
 t_i=c_0[2+i\log 2+(51/121)\log(2+i\log2)],\quad U_*=t_i.
$$
Use each ordered $J=[l,u]\subset[t_{i-1},t_i]$ on which $.001\le A(t)\le.0125$ everywhere, $w=u-l<.153$. This includes a point, a descending interval of values of $A$ with ordered times, and every subinterval of a first crossing. The width bound follows from the concavity of the log for $i\ge1$ and direct substitution for $i=0$. No existence of such a nontrivial interval is assumed.

At each $t$, use Haar probability on every link, action $t\Sigma$, $\Sigma=\sum_p\chi_p$, $\chi=2\operatorname{Re}$ on unit quaternions. The volumes of the short and long tori are $8N^4$ and $16N^4$. The temporal periods are $N,2N$, respectively, with all spatial periods $2N$. For the symmetric one-step transfer $K$ integrate all time links and split the spatial Boltzmann weight equally between its two neighbors. In [the slab source](../LEAN/aperanton/Aperanton/NormalizedReplicaIdentityForTheWilsonMeasure4D.lean#L68) index $m$ means **$m+1$** steps. Set
$$
 H=\operatorname{Tr}K^N,\quad F=\operatorname{Tr}K^{2N},\quad
 A=\log(H^2/F),\quad L=K^{N/2},\quad L'=K^{3N/2}.
$$
Slice Haar is the reference on each cut. Use both complete spatial slices $X,X'$ at $-N/4,N/4$. The densities are $L^2/H$ and $LL'/F$ with products of kernel **values**. Integrating $LL'$ first joins the one slab to the adjacent one of the other three. The remaining double-slab square has integral $F$. Conditional on the cuts, keep the short bridge through zero with its weight divided by $L$. The other short bridge is filled from its original conditional. This gives the short-space likelihood and its split
$$
 D=HL'/(FL),\quad F^*=DH,\qquad
 \ell=E_H[D\mid Z],\qquad Y=D-\ell,\quad Y_V=\ell-1,\quad Y_0=D-1.
 \tag{1}
$$
Here and below $H$ as a probability means the normalized short law. $Z$ is the fixed original list on the two cuts of ordered spatial products of length $N$, on disjoint links, including the stipulated grid and its loops. No adaptive thinning or selection depending on the eigenmodes is allowed. There are at most $6(2N)^3$ products. One disintegration is obtained by solving for the final link of each product. Left or right multiplication and inversion preserve Haar. Integrate the other variables with the positive short density and divide by its marginal density. The cut conditional $K_z$ so obtained is common to all readings. The other cut conditional has density $D/\ell(z)$ against $K_z$ and $dF^Z=\ell\,dH^Z$. All these finite-volume normalizers are strictly positive. Continuity on the product record follows by compact integration. Derived loops can equivalently be read as functions of this record.

The mark $h=\sum_{p\subset[0,1]^4}\chi_p/48$ has 24 faces and $f=h-E_H h$. For $s=1/2$ the two local preparations have separate partitions $Z_\pm=E_H e^{\pm sf}$. With $a_s=sf/\sinh(sf)$, extended by one, acceptance gives fractions $A_s/Z_\pm$ and densities $q_\pm=a_se^{\pm sf}/A_s$ where $A_s=E_H[sf\coth(sf)]$. Indeed $a_se^{\pm sf}=sf\coth(sf)\pm sf$. Thus $f=A_s(q_+-q_-)/(2s)$ and $a_s\ge1/\sinh 1$. This difference is formed before bounding any reading, with its multiplier inside the $t$ integral. These shifts by $\pm1/96$ on the marked faces are local. For a physical derivative $\Sigma=12\sum_x h_x$ since each face is counted four times. Matching the common bridge and applying translation invariance on each torus gives
$$
 U=\langle Y,h\rangle_H,\quad V=\langle Y_V,h\rangle_H,\qquad
 A'=-192N^4(U+V).
 \tag{2}
$$
This uses **both** partition derivatives. A derivative of a moving observable would have another term.

### The finite test

Retain outgoing links at periodic sup radius $r$ of the base with $1+2k<r\le1+2k+2$, $k$ even for $P$ and odd for $Q$. Redraw the complement from the actual short conditional. Both projections integrate the center and together their free links cover every link. The rectangle has its own period in each coordinate. Put
$$
 S_c=Pf,\quad C=PQP,\quad B=I-C,\quad
 d=N/16-1,\qquad \beta=(3072\log N/N)^2.
$$
For $R=Y,Y_0,Y_V$, define $\int W\,d\nu_R=-\int_J\langle PR,W(B)S_c\rangle_H\,dt$. For total mass the contact identity of E (3) gives
$$
 m_{Y_0}=\frac{A(u)-A(l)}{192N^4},\qquad
 m_Y=m_{Y_0}+\int_J V\,dt,\qquad m_{Y_V}=-\int_J V\,dt .
 \tag{3}
$$
Indeed at the first projection only the free component at the cell needs redrawing. The other components fix the cell and integrate to one conditionally. The cuts are beyond the first separating collar. A single global redraw need not fix the cuts.

Use the **unchanged** constants $g,g_1,\xi,\delta,n,D_*$ of [E §1.1](WILSON_THE_SINGLE_SHARP_READING_AND_TWO_CONDITIONAL_INCREMENTS_20261227_01A2B685.md#L72) and [S (5)–(6)](WILSON_SIGNED_BANDS_BEYOND_THE_SHORT_HISTORIES_20261227_01A2B685.md#L110) at `b3549811fb18d1787a2c5086aa739b045a7442e6`. In particular $g=e^{-36U_*(4N^3+2N^2+N+1)}/[2(8N^4)^2]$, $g_1=g[2\sqrt\pi(12U_*)^{3/2}]^{4N^3+2N^2+N+1}$, $\xi=10^{-15}g^4/100$, $\delta=(\xi/[40(1+U_*)])^{D_*}$ and $n=2\lceil100/(\xi\delta^2)\rceil+1$. The estimates used here from those papers are the centered finite-volume floor $g_1$, moving-edge estimate, and taper estimate. They are paper inputs.
$$
 F_j(x)=\Pr\{\operatorname{Bin}(n,x)\le2j\},\quad
 \mu_j=\frac{2j+1}{n+1},\quad D_j=\frac{(2j+1)(2j+2)}{(n+1)(n+2)},\quad
 p_j=F_j(\beta),\quad G_j(R)=\int F_j\,d\nu_R .
$$
Take all indices $0\le j\le(n-1)/2$ with $g-\delta\le\mu_j\le\beta-\delta/4$. Let $j_*$ be the last such index with $\mu_j\le g_1/2$. Through that index the reading costs $<10^{-30}D_e$ for any restricted $e$ by the centered lower tail in E. Beyond it take exactly E §1.2's probability $a_{ej}$ on reference indices and put $\bar F_e=\sum_j a_{ej}F_j$, $H_e=F_e-\bar F_e$, $M_e(R)=\int\bar F_e\,d\nu_R$. Write $h_0=128\log N/N$.

| Mean | Reference interval before E's Chebyshev weighting and rounding | $\sigma_e$ | $M_e(Y)$ |
|---|---|---:|---|
| $\mu_e<4096/N^2$ | point $j_*$ | $+1$ | $G_{j_*}(Y)$ |
| $4096/N^2\le\mu_e<4h_0^2$ | $[\mu_e,(\sqrt{\mu_e}+h_0)^2]$, round up | $-1$ | $m_Y+E_e(Y)$ |
| $4h_0^2\le\mu_e\le\beta-\delta/4$ | $[(\sqrt{\mu_e}-h_0)^2,\mu_e]$, round down | $+1$ | $m_Y+E_e(Y)$ |

Here $|E_e|<10^{-6}N^{-5}$, $|V|\le4N^{-990}$. The rounding includes the $\delta/4$ displacement before taking the next mean. The starting means of the last two rows differ. The row coefficient
$$
 w_v={\bf1}_{v\le2e}-\sum_j a_{ej}{\bf1}_{v\le2j}
$$
has $\sigma_e w_v=|w_v|\le1$ even at equality. In particular $w_0=0$.

## 2. Where the two samples enter

For a fixed $t$ start both inputs at $P$, with label $+$. Use $Q,I-Q$ at the next split, then $P,I-P$, alternating for $n$ splits. For a word $\omega$ let $J_\omega$ be the product with latest choice on the left and $v$ its number of label changes. At each split with redraw $R$,
$$
 \langle (I-R)X,(I-R)Y'\rangle
   =\langle X,Y'\rangle-\langle RX,RY'\rangle.
$$
The original product is on **one field**, including in the complement branch. The recursion uses the same label on both inputs. The identity follows by taking out functions fixed by the exterior and normalizing the conditional. Dropping the first term would change the result. Summing both choices preserves the original pairing. Folding from the last split, as in E (29), gives
$$
 b=\sum_\omega |w_{v(\omega)}|J_\omega^*J_\omega f
    =P |H_e|(B)P f,\qquad \|b\|_2\le1 .
$$
For clarity, the anticommutator of the two reflections divided by two commutes with both. On the positive $P$ subspace it equals $2C-I$. Compression of a new label between two copies of the old one gives half of one plus this anticommutator for a stay, half of one minus it for a change. The factors commute back to the starting projection. Each of the $\binom nv$ positions of the changes has the same folded product. The absolute value here is on deterministic coefficients of one sign.

Now take $b^\partial=E_H[b\mid X,X']$, $\widetilde b=b^\partial-E_H[b^\partial\mid Z]$. Both short complementary bridges are included in this first conditional. In particular $\|\widetilde b\|_2\le1$. Expanding the four terms on the right proves
$$
 \mathcal C_e(J)=\int_J E_H[(D-\ell)b]\,dt
  =\frac12\int_J\int dF^Z(z)
        \iint\frac{D(x)-D(y)}{\ell(z)}
        [\widetilde b(x)-\widetilde b(y)]\,dK_z(x)dK_z(y)\,dt.
 \tag{4}
$$
The conditional cut samples enter only here. Their difference also cancels the wire mean of $b^\partial$. The signed observable is $G_e(Y)-M_e(Y)=-\sigma_e\mathcal C_e$. For $Y_V$ use $\int_J\int E_H[b^\partial\mid Z]\,d(F^Z-H^Z)\,dt$ in place of $\mathcal C_e$. Adding gives $Y_0$. These are signed identities before any error estimates.

## 3. Compress the actual transfer likelihood after subtracting the wire mean

Normalize the **time** transfer by its top eigenvalue, $T=K/\lambda_0$, with orthonormal real eigenfunctions $\psi_j$ and positive eigenvalues $\rho_j$ in decreasing order including multiplicities, $\rho_0=1$. Zero modes can be omitted. The compact positive operator is the usual Wilson one. For example each temporal factor before the time gauge average is a positive sum of tensor powers of the real quaternion inner product, by expanding $\exp(2t\,x\cdot y)$. Gauge averaging is an orthogonal projection commuting with the product kernel. The positive spatial half weights act on both sides. The continuous pointwise positive kernel has a simple top eigenvalue by taking absolute values in the Rayleigh quotient. Put
$$
 q_j=\rho_j^N,\quad x=\sum_{j>0}q_j,\qquad y=\sum_{j>0}q_j^2,\qquad
 a=\frac{\sqrt{1+x}}{1+y}.
$$
Here $q_j$ denotes a transfer weight, separate from $q_\pm$. From $e^A=(1+x)^2/(1+y)$ and $y\le\min(x,x^2)$ one gets $.0005\le x<.00629$, $a<1.004$. Indeed $x\le e^{.0125}-1<.013$, then $(1+x)^2/(1+x^2)$ is increasing there and its value at $.00629$ exceeds $e^{.0125}$.

In $L^2$ of the short cuts put
$$
 W_j(X,X')=\frac{\sqrt H}{L(X,X')}\psi_j(X)\psi_j(X').
$$
Two cancellations of $L$ prove orthonormality. The two kernel expansions give
$$
 1=\frac1{\sqrt{1+x}}\sum_{j\ge0}\sqrt{q_j}W_j,\qquad
 D=a\sum_{j\ge0} q_j^{3/2}W_j.
 \tag{5}
$$
Both are $L^2$ identities by the Hilbert–Schmidt expansions on slice Haar. In particular the second series has the actual $F$ normalizer. For any cut function $T_0$, subtract **its own** mean $\mathcal ZT_0=E_H[T_0\mid Z]$. The exact error before integrating in $t$ is
$$
 E_H[Yb]-\langle T_0-\mathcal ZT_0,b\rangle_H
 =\langle D-T_0,\widetilde b\rangle_H,\qquad
 \|(I-\mathcal Z)(D-T_0)\|_2^2
 =\|D-T_0\|_2^2-\|\mathcal Z(D-T_0)\|_2^2.
 \tag{6}
$$
This is where the common wire and cut normalizations are used. No bound is placed on two separate signed branches.

**Theorem 1.** For any integer $r\ge1$, let $b_*=q_{r+1}$ with zero padding, $\tau=b_*/2$, and take
$$
 D_r=a\left[\tau\sqrt{1+x}+
         \sum_{j=0}^{r}\sqrt{q_j}(q_j-\tau)W_j\right].
 \tag{7}
$$
This is a test function. It need not be positive. Define $\mathcal C_{e,r}$ by replacing $D-\ell$ by $D_r-\mathcal ZD_r$ in the first expression in (4). Then
$$
 \boxed{\displaystyle
 |\mathcal C_e(J)-\mathcal C_{e,r}(J)|
 \le\int_J\frac{a x^{3/2}}{\sqrt{27}\,r}\,\|\widetilde b\|_2\,dt .
 }\tag{8}
$$
In the replica expression the replacement in the **numerator** is $D_r(x)-D_r(y)$. Keep the original $F^Z$ and original $\ell(z)$ in that formula. Equivalently the retained scalar is
$$
 \mathcal C_{e,r}(J)=
 \int_J a\sum_{j=0}^{r}\sqrt{q_j}(q_j-\tau)
         \langle W_j,\widetilde b\rangle_H\,dt .
 \tag{9}
$$
This includes a shifted vacuum term. Retaining the excited terms alone is unjustified.

**Proof.** Subtract $\tau$ times the first series of (5) with the indicated normalization. Only omitted modes remain in $D-D_r$. With $s_*=\sum_{j>r}q_j$, orthonormality gives
$$
 a^{-2}\|D-D_r\|_2^2=\sum_{j>r}q_j(q_j-\tau)^2
 \le b_*^2s_*/4\le x^3/(27r^2).
$$
Indeed $rb_*+s_*\le x$. For $v=rb_*$ use
$4x^3-27v^2(x-v)=(2x-3v)^2(x+3v)$. Apply (6), then Cauchy to this single residual. The constant in (7) pairs to zero after wire subtraction. The interval estimate follows. The nonnegative scalar bound is tight from this mass and ordering information alone at $r$ equal leading weights and $r/2$ further equal ones, all equal to $2x/(3r)$ for even $r$. This scalar equality gives no Wilson counterexample.

At ties one may use any measurable orthonormal choice. For example the positive eigenvalues are ordered by the min-max principle. The eigenspace at a given ordered eigenvalue is the strong limit of bounded continuous functions of the operator and that eigenvalue, using $\exp(-k(T-\rho_j I)^2)$ as $k$ increases. Select and orthogonalize the first nonzero projected vectors of a fixed countable dense set in succession. A positive eigenmode has a continuous version $T\psi/\rho$. Thus finite truncations can be taken measurable in $t$, continuous on cuts at each $t$. Their $L^2$ errors are uniformly bounded. This suffices for the stated integrations even at crossings of eigenvalues.

### The scale, including the penalty

Choose
$$
 r_e=\left\lceil\frac{15000000000}{D_e}\right\rceil .
$$
The integrand error in (8) is at most $6.43\cdot10^{-15}D_e$ by squaring. Multiplication by $.153$ gives $.98379\cdot10^{-15}D_e$. I charge $.984\cdot10^{-15}D_e$. At $\mu_e\ge4096/N^2$, $r_e\le895N^4$ since $D_e\ge\mu_e^2$. At the small starting means the rank is allowed to grow according to the displayed formula. It is independent of the length of $J$ and of the endpoint signs.

The following single signed physical input would suffice at all $e>j_*$ and prescribed $J$, with $R=Y$ and $\epsilon=+1$ for the original upper test.
$$
 \boxed{\displaystyle
  -\epsilon\sigma_e\,\mathcal C_{e,r_e}(J)
   \le 7.398016\cdot10^{-12}D_e+.013p_e-\epsilon M_e(Y).
 }\tag{10}
$$
For $\epsilon=-1$ this is a separate test with the same ordered endpoints. Indeed $7.398016+.000984=7.399$. Equation (10) is sufficient. Replacing the coefficient by $7.399984$ gives the corresponding necessary test **if** (33) holds. The exact version keeps the signed residual in (6). There is no inference of (10) from its necessity on any particular crossing. The joined head has the **same** rank error by pairing $D-D_r$ against $b^\partial$ and using $D_r-1$. To have exact addition at finite rank, take the retained companion $\mathcal ZD_r-1$. For the true companion keep the residual $\mathcal Z(D-D_r)$. In (3) and (10) use the original $V$.

If a uniform allowance independent of actual endpoint values is preferred, sufficient coefficients for the left of (10) in units $10^{-12}D_e$ are as follows. These give up the nonnegative penalty.

| Reference | Sufficient coefficient | Basis |
|---|---:|---|
| point | $7.398015$ | $|G_{j_*}|<10^{-30}D_e$ |
| upper | $3.82794$ | $N^4D_e\ge4096^2$ |
| lower | $7.398015$ | $N^4D_e\ge(256\log N)^4$ |

Indeed the last two rows charge at most
$$
 \frac{23/384000+4wN^{4-990}+10^{-6}/N}{N^4D_e}.
$$
The first summand uses $.0125-.001$ divided by $192$. Substituting $N\ge2^{22}$ gives $<3.5700700\cdot10^{-12}$ for the upper and $<2.60\cdot10^{-19}$ for the lower. This estimate uses no lower bound on the width of a complete crossing. All terms vanish on a point except the nonnegative allowance.

There is no need to split off the high frequencies of $H_e$ in (8). For the original final reading recombine $H_e+\bar F_e=F_e$ **before** using the high-frequency charge $.013p_e$. If $H_e$ is isolated the corresponding charge is $.013\max(p_e,\sum_j a_{ej}p_j)\le.013\xi$. Upward rounding makes the distinction material. For the sharp spectral cumulative function one uses E (4) at the largest $\mu_e\le z-\delta/4$ on $g\le z\le\beta$. There the reconstruction error is at most $2\xi$ and the second-moment error at most $3\xi$. The penalty is at most $.013\xi$. Dividing their combined cost by $z^2\ge g^2$ is within the separate $10^{-15}$ reserve. Below $g$ the centered spectral floor applies directly. Thus (10) would give the $7.4\cdot10^{-12}$ test without dividing a fixed absolute error by $z^2$ at zero.

### How much of the forgotten likelihood survives

The normalized forgotten likelihood cannot itself pay this bound by a small raw conditional norm. Write $x_3=\sum_{j>0}q_j^3$ and $p_k$ for the wire density at period $kN$. Cancel the short cut kernel in $D^2\,dH$. The remaining square closes a period $3N$ torus, so
$$
 \operatorname{Var}_H(D\mid Z)=
 \frac{(1+x)(1+x_3)}{(1+y)^2}\frac{p_3}{p_1}
    -\left(\frac{p_2}{p_1}\right)^2 .
$$
By [R (4)–(5)](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L47) at `fd7daf63999ff91d732f2b8907cb7530428dfd3d`, each density is within $N^{-990}$ of one. Consequently this variance is at least $x-2.1x^2>.0004994$ uniformly on the prescribed strip. Use $(1+y)^{-2}\ge1-2y$, $y\le x^2$, and the monotonicity of $x-2.1x^2$ in this range. This is a statement on the actual wire fibres. It does not determine the sign or size of (9).

## 4. A local Ward estimate on the slow subspace

**Theorem 2.** On the short Wilson rectangle as $i\to\infty$, uniformly for $t\in[t_{i-1},t_i]$ and all the allowed bases,
$$
 \boxed{\displaystyle
 \|{\bf1}_{[0,\beta]}(B)S_c\|_2
       =O\left(t^{-13/12}(\log t)^{5/6}\right).
 }\tag{11}
$$
No defect restriction is needed here. The constants are absolute at sufficiently large coupling. The proof does not give a numerical onset. It uses the linear curl on an open block to construct a score for the nonlinear Wilson density.

### 4.1 Local moments

Put $d_p=2-\chi_p=|1-U_p|^2$ and $E=\sum_p d_p=12\sum_x(1-h_x)$. Write $Z_E(t)$ for the Haar integral of $\exp(-tE)$ and $\mathcal V=8N^4$. By [the schedule paper (13a)](WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md#L755) at `dc44854a9417228071ec02482268e5543d906951`,
$\mathcal V^{-1}\log[Z_E(t/2)/Z_E(t)]\to(9/2)\log2$. The shortest side divided by $t$ tends uniformly to infinity. Only a bounded upper estimate here is needed.

Spreading a single cell mark gives
$$
 E_H\exp(t d_p/8)\le E_H\exp(6t(1-h_x))
 \le [Z_E(t/2)/Z_E(t)]^{1/\mathcal V}\le C
 \tag{12}
$$
for a cell $x$ containing $p$. For the second inequality treat one coordinate as time. The product of marks already spread in earlier coordinates occupies one step in this coordinate. Its inserted layer kernel $K_1$ is symmetric by reflection through the middle of the step. Reflection exchanges the two spatial half weights, inverts time links and preserves the sum of the real face traces in each cell. Both the unmarked $K_0$ and marked kernels are continuous Hilbert–Schmidt. For the even period $m$, trace Hölder bounds
$\operatorname{Tr}(K_1 K_0^{m-1})\le(\operatorname{Tr}K_1^m)^{1/m}(\operatorname{Tr}K_0^m)^{1-1/m}$ since the $m$th powers of the absolute eigenvalues equal their $m$th powers. Dividing by the unmarked trace spreads the marks to every layer. Repeat through all coordinates. The product of all marks is $e^{tE/2}$. No positivity of the marked operator is needed.

### 4.2 Entropy of one block

Write $m=\lceil(\sqrt t\log t)^{1/3}\rceil$ in the rest of this section, unrelated to a slab index. Tile the torus by vertex-disjoint open blocks with $m$ vertices per side, leaving final remainders. If there are $b_0$ complete blocks, at most $O(b_0m^3)$ links and faces are noninternal since $N\gg m^2$. In each block take the tree whose paths walk in increasing coordinate order from the lower corner. Let $g_x$ be the path product to $x$. The gauged links $U'_e=g_x U_e g_{x+\hat e}^{-1}$ equal one on this tree. The change to the nonroot $g_x$ is triangular Haar preserving. For fixed tree the other internal links are Haar translates. Leave noninternal links in original coordinates.

Put $X_e=\sqrt t\log U'_e$ on the principal quaternion chart, zero on the tree, ignoring the Haar-null antipodes. Let $F_p=\sqrt t\,\operatorname{Im} U'_p$ in the frame of the positive base of each internal plaquette. Write $d$ for the real incidence curl on tree-fixed edges, color by color. For all fixed finite $k\ge1$,
$$
 \|X_e\|_k\le C_k m,\qquad \|F_p\|_k\le C_k,\qquad
 \|F_p-(dX)_p\|_k\le C_k m^2/\sqrt t,\qquad
 t d_p-|F_p|^2=t d_p^2/4.
 \tag{13}
$$
Commute the added step in the tree loop past at most $3m$ later steps. This gives a product of conjugated plaquettes or inverses. The distance to one is subadditive and the principal angle is at most $\pi/2$ times this distance. Apply (12) and Minkowski. The four-exponential Taylor remainder is bounded by $C\sum_{e\in p}|X_e|^2/t$ before scaling, uniformly on the chart. The last identity follows from the unit quaternion equation.

Compare with independent Gaussians $\gamma$ of density proportional to $\exp(-\|dX\|^2)$ on all nontree vectors of each block and independent Haar for the other variables. The linear strip argument gives injectivity of $d$ in tree gauge. Under $\gamma$, $dX$ has covariance $I/2$ on its image and each $X$ component reads a signed sum of at most $3m$ distinct curl coordinates. Its row norm on the image is at most $\sqrt{3m}$. For the actual single-block marginal $\mu_b$ of these coordinates,
$$
 D_{\rm KL}(\mu_b\Vert\gamma)\le C m^4 \Delta,\qquad
 \Delta=\frac{\log t}{m}+\frac{m^2}{\sqrt t}+\frac{m^4}{t}.
 \tag{14}
$$

To check the normalizer put $n_0=4(m-1)m^3-m^4+1$ and
$$
 Z_G=(2\pi^2t^{3/2})^{-n_0}\int_{\mathbb R^{3n_0}}e^{-\|dX\|^2}\,dX .
$$
The product reference has the same chart prefactor on each block when divided by $Z_G$. The extra Wilson Jacobian is $\prod_e(\sin\theta_e/\theta_e)^2\le1$, $\theta_e=|X_e|/\sqrt t$. Thus the full relative entropy is at most
$$
 b_0\log Z_G-\log Z_E(t)+ E_H\left[\sum_{\text{blocks}}\|dX\|^2-tE\right].
$$
Dropping noninternal deficits and applying (13) bounds this expectation above by $Cb_0m^4(m^2/\sqrt t+m^4/t)$.

For the lower bound on $Z_E(t)$ restrict the reference in three steps.

* In $dX$ space project onto the span of the rows reading nontree edges with both ends on the boundary. Its dimension is $O(m^3)$. Restrict this projection to a ball of radius $c/\sqrt m$. An inscribed cube gives cost $O(m^3\log m)$ in negative log probability. The indicated edge coordinates are now bounded by a fixed constant. In the independent Gaussian complement each edge component has standard deviation $O(\sqrt m)$, each curl component $O(1)$. The shifts from the small projection are bounded.
* In each block restrict to $|X_e|\le\sqrt t/2$ for all its internal edges. Conditional probability is at least $1-Cm^4e^{-ct/m}\ge1/2$ by a union bound. The resulting $k$-norms are $O_k(\sqrt m)$ for each $X_e$ and $O_k(1)$ for each curl.
* Restrict original noninternal links and boundary site products $g_x$ within $c/\sqrt t$ of one. Haar volume costs $O(b_0m^3\log t)$ in total. After undoing the gauge, every noninternal plaquette sees only these links or boundary edges of blocks and costs $O(1)$ in the exponent.

The log Jacobian is bounded below by $-C\sum_e |X_e|^2/t$. Under this restricted reference, $t d_p=|\sqrt t(U'_p-1)|^2$ and the full quaternion Taylor bound give $E\big|t d_p-|(dX)_p|^2\big|\le C(m/\sqrt t+m^2/t)$. Jensen on the restricted reference proves $\log Z_E(t)\ge b_0\log Z_G-Cb_0m^4\Delta$. Entropy relative to a product dominates the sum of marginal entropies by the chain rule and convexity. The block marginals agree by translation since each reads only its own internal tree. This proves (14).

### 4.3 Internal curls and the score

Let $D_0$ be the curl of all block links whose incident plaquettes are internal. Such links have strictly interior transverse coordinates and may include tree edges. Write $\Pi$ for the orthogonal projection onto $\operatorname{im}D_0$ in face space and $D_0^+$ for the Moore–Penrose inverse. Then
$$
 \operatorname{im}D_0\subset\operatorname{im}d,\qquad
 \operatorname{codim}_{\operatorname{im}d}\operatorname{im}D_0=O(m^3),\qquad
 \|D_0^+\|\le m .
 \tag{15}
$$
The full open curl has the same image as the tree-fixed curl by subtracting a gradient. Only $O(m^3)$ columns are removed. For the norm use the interval complex of functions on $m-2$ interior vertices extended by zero to both endpoints, mapped by difference to $m-1$ edges. Its squared nonzero singular values are $4\sin^2(k\pi/(2(m-1)))$, $1\le k\le m-2$, by the sine vectors. In the fourfold graded tensor product the relative 1-cochains are exactly the listed links. The omitted boundary faces have zero curl there. The Laplacian is the sum of the four interval Laplacians since mixed terms cancel in pairs. On 1-cochains perpendicular to the kernel of curl the gradient adjoint vanishes. The squared curl there is thus bounded below by the first positive interval eigenvalue.

For the Gaussian the logarithm of the exponential moment of $\|(I-\Pi)dX\|^2/2$ is $O(m^3)$ by codimension, summing colors. The entropy inequality $E_\mu g\le D_{\rm KL}(\mu\Vert\gamma)+\log E_\gamma e^g$ follows by Jensen. Equations (13)–(15) yield
$$
 m^{-4}\sum_p E_H |((I-\Pi)F)_p|^2\le C\Delta .
 \tag{16}
$$

Fix color $a$ with imaginary quaternion unit $u_a$. For an internal link $e$ based at $x$ differentiate the left change
$U_e\mapsto g_x^{-1}\exp(su_a)g_x U_e$
at zero, writing $\partial_e$. The tree to $x$ never uses that forward link, so the generator is independent of the differentiated variable. Haar integration by parts applies even on tree edges. If a frame changes because of this link, the frame contribution conjugates the gauged holonomy by $\exp(su_a)$. Its $a$ component is fixed under that conjugation. Thus
$$
 \begin{split}
 t^{-1/2}\partial_e F_p^a&=(D_0)_{pe}+E_{pe},\\
 \sqrt t\,\partial_e\Sigma&=-2(D_0^\mathsf{T} F^a)_e+R_e,\qquad
 \|R_e\|_k+\|E_{pe}\|_k\le C_k m/\sqrt t .
 \end{split}\tag{17}
$$
The first line vanishes off incidences. For an incidence insert $u_a$ or $-u_a$ before the forward link or after the inverse in the gauged word. At identity this gives the curl sign, with error bounded by a constant times the sum of the four link distances. In the trace derivative cyclically move the generator to the start. The imaginary vector in that word differs from $F_p$ by a rotation through a product of at most four gauged links. Its error is bounded by the sum of link distances times $C|F_p|$. Apply (13) at $2k$ and sum over the six faces of a link to get the second line, including the factor two.

Let $v$ be centered, real, of norm at most one, in the range of $\mathbf{1}_{[0,\beta]}(B)$. Then $Pv=v$ and $\|v-Qv\|_2\le\sqrt\beta$. The exact contact
$$
 W_{ep}=t^{-1/2}\partial_e F_p^a+\sqrt t\,(\partial_e\Sigma)F_p^a
$$
has mean zero conditional on all links except $e$ by differentiating the product with the full Wilson density. Its second moment is bounded by (13),(17). At least one of $Pv,Qv$ omits $e$. Therefore $|E_H[vW_{ep}]|\le C\sqrt\beta$. No derivative of the spectral projection or of $v$ is involved.

### 4.4 Return to the actual cell

Set $G=(D_0^+)^\mathsf{T}R$. By (15),(17),
$$
 m^{-4}\sum_p E_H|G_p|^2\le Cm^4/t,\qquad
 \|G_p\|_4\le Cm^4/\sqrt t .
$$
The latter uses the $\ell^1$ norm $\le Cm^3$ of a column of $D_0^+$. In each orientation choose a face $p$ whose sum over colors of the errors in (16) and of $E_H|G_p|^2$ is at most $C(\Delta+m^4/t)$. This follows by averaging since there are $(m-1)^2m^2$ faces of that orientation. Translate the **block** so that this face is the desired marked face. Its error estimates persist by translation of the measure. The slow test and collar center are unchanged.

Weight the exact contacts by the column $D_0^+{\bf e}_p$. The constant derivative becomes $\Pi_{pp}$ and vanishes against centered $v$. Only four entries contribute derivative errors at cost $Cm^2/\sqrt t$. The score contributes $-2(\Pi F^a)_p F_p^a+G_p F_p^a$. Consequently
$$
 |E_H[v |F_p|^2]|
 \le C\left(m^3\sqrt\beta+\frac{m^2}{\sqrt t}
       +\sqrt{\log t}\left(\sqrt\Delta+\frac{m^2}{\sqrt t}\right)\right).
 \tag{18}
$$
For the last term split at $|F_p|\le C_1\sqrt{\log t}$. On that set use the selected second moments of $(I-\Pi)F$ and $G$. Outside, apply Hölder with exponents $2,4,4$ to $v$, the error, and the restricted $F_p$. The fourth norms of the errors are bounded by $C(m^2+m^4/\sqrt t)$ by row Cauchy and (13),(17). Equation (12) makes the remaining fourth norm $O(t^{-10})$ with $C_1$ sufficiently large.

Finally $\|t d_p-|F_p|^2\|_2=O(t^{-1})$. Since $m\asymp t^{1/6}(\log t)^{1/3}$, $\Delta=O(t^{-1/6}(\log t)^{2/3})$ and $m^3\sqrt\beta$ tends to zero faster than every power of $1/t$ on this schedule. Sum over the 24 marked faces and divide by $48t$. Take the supremum over such $v$ to prove (11), since the centered space is invariant and $S_c$ is centered.

## 5. Applying the rate and testing its limits

Apply (11) to the low part of the **already subtracted** multiplier, leaving the high part as in §3. On any late admissible interval this gives
$$
 |\mathcal C_e(J)|\le
 C w\,l^{-13/12}(\log l)^{5/6}+.013\max(p_e,\sum_j a_{ej}p_j).
 \tag{19}
$$
Here $\|Y\|_2<.08$ and $\|H_e\|_\infty\le1$. For the final signed reading itself the corresponding bound uses $.013p_e$. Equivalently one may use (11) in (8) since $\|\widetilde b\|\le\|b\|\le\|\mathbf{1}_{[0,\beta]}(B) S_c\|+\xi$. A uniform statement with no implicit constant follows for narrow intervals from $|\mathcal C_e|\le.08w$ and the uncompressed allowances of E. The late estimate shows that for any fixed $c>0$, all sufficiently late intervals with
$$
 w\le c D_e\,l^{13/12}(\log l)^{-1}
$$
pass (33) in both signs. Indeed the coefficient after division tends to zero like $(\log l)^{-1/6}$, and one can use the final reading with its identical penalty. The onset may depend on $c$, uniformly in the other indices. This also covers $w=0$.

For comparison, at the first upper mean the nominal scale is $4096^2/N^4$. Against the conservative upper budget in §3, the low-frequency estimate divided by that allowance at this scale is
$$
 \frac{C w\,N^4}{3.82794\cdot10^{-12}\,4096^2}
 \, l^{-13/12}(\log l)^{5/6}.
$$
For fixed base, $l$ grows linearly with the rung whereas $N^4$ grows exponentially. This compares two **upper estimates**. It supplies no lower bound on the physical signal. Even the gain from the local Ward cancellation is insufficient for arbitrary widths. Below the first upper mean the prescribed $D_e$ may be much smaller still. The concrete remaining input is (10), or (9) with its signed residual from (6) and the original (33) budget. It is a bound on a weighted sum of folded, wire-centered cut matrix elements **after** coupling integration. The absolute scalar cost of the forgotten likelihood, an unsigned annulus comparison, or a necessary signal conditional on a complete crossing does not prove that bound.

## 6. Formal scope

The three Lean modules separate the conditional identities from the estimate still needed.

* [WilsonRectanglePairedCollarIncrements4D](../LEAN/aperanton/Aperanton/WilsonRectanglePairedCollarIncrements4D.lean) uses the rectangular Wilson expectation and the normalized regional conditional. It proves coverage, the odd contact, the one-link orthogonality implication, the signed recursion, conservation and the adjoint fold. The one-link implication takes conditional orthogonality as a hypothesis.
* [WilsonEdgeOnTwoConditionedCuts4D](../LEAN/aperanton/Aperanton/WilsonEdgeOnTwoConditionedCuts4D.lean) defines the two cuts, the straight product record, the pointwise slab likelihood and the final complement redraw. It proves the endpoint normalization against the existing Wilson endpoint measure by gluing three slabs against one. Given a disintegration of the short law on exterior functions with the specified wire support and conditional likelihood means, it proves the two-draw formula, after-folding identity and joined split. The disintegration is an explicit structure parameter. The Haar construction in §1 and transport of the cut origin by translation are on paper.
* [WilsonSignedWireBudget4D](../LEAN/aperanton/Aperanton/WilsonSignedWireBudget4D.lean) proves a squared bilinear bound on the paired recursion, the centered cell cap, exact loss from removing the wire mean, the signed remainder inequality for a continuous cut test, both row signs, integration of the paired identity, the finite shifted-weight and rank inequalities and the price and payoff arithmetic. The payoff theorem takes the retained inequality and error as hypotheses.

Roots 2944–2946 built as individual Lake targets. The complete 2946-import candidate root elaborated with the combined probes. Of 89 declarations queried, one used no axioms and 88 used only the standard set of propext, Classical.choice and Quot.sound or a subset. The negative control deleting the original product from the contact identity failed with one type mismatch. The probes and answers are in the three matching directories under [Probes](../LEAN/aperanton/Probes).

The transfer spectral expansion, application to the ordered infinite sequence, Chebyshev taper and spectral reconstruction, and the block entropy and Ward estimate are paper arguments. The formulas concern finite-volume Wilson probabilities. A uniform proof or physical refutation of (33) for general interval widths, the global cold schedule, the remaining expansion and continuum inputs, and a mass gap are all outside these results.
