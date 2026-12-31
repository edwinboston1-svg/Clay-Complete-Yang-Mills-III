# The single sharp Wilson reading and two conditional increments

**27 December 2026 · Finite rectangular SU(2) · III · 01A2B685**

This paper continues [the signed band paper, equations (26)–(27)](WILSON_SIGNED_BANDS_BEYOND_THE_SHORT_HISTORIES_20261227_01A2B685.md#L550), abbreviated S, at `b3549811fb18d1787a2c5086aa739b045a7442e6`. The other two references are [the finite test](WILSON_TWO_REAL_TILTS_AND_THE_SIGNED_HISTORY_TEST_20261227_01A2B685.md#L475), T, and [the slow cutoff](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L246), R. I use their same step, probability measures and signed responses.

**Status.** S (26)–(27) remain open in general. I obtain the following results.

* The one-sided averaging indices fail the ordinary power test. The **actual ordinary-lag coefficients** of the binomial readings pass it. There is a factor of $I-C$ on each branch. Removing those factors can cost at least $0.8/\mu_e^2$ in the scalar multiplier at the edge. Section 2 proves both statements.
* Section 3 replaces the large alternating coefficients by two increments of bounded conditional reflection operators. After a finite truncation, a single signed sum of their covariances suffices. Its errors are less than $2\cdot10^{-20}D_e$. There is an exact version with the terminal term.
* Section 4 shows why a proposed simplification to two fixed ordinary increments loses a substantial **signed** contribution even after one subtracts the proved taper. This uses a uniform polynomial estimate for the original taper times the delayed multiplier. On a stipulated complete change the omitted contribution alone would need more than $4.47\cdot10^{-12}$ in the normalized edge test. With the original endpoint restored it would need more than $8.0429\cdot10^{-12}$. Even an oriented change of $2.61\cdot10^{-6}$ would force the omitted edge term above $10^{-15}$ on this scale. No such change is asserted. A different short polynomial on each branch does preserve the higher edges within $10^{-25}D_e$ (§4.3).
* Section 5 proves a separate obstruction to sampling the ordinary power expansion. It survives summation of the signed coefficients on the paths. Its scope is the cost of a particular method.
* Section 6 gives a finite contraction on each branch using the normalized projections and their complements. The final physical inequality (33) keeps only a signed conditional covariance of the cut fields with the cell response.

## 1. What is being paired

Use a fixed base $M=2^j$, $j\ge22$, all rungs $i\ge0$, and on each rung
$$
 N=2^i M,\qquad c_0=\frac{11}{6\pi^2},\qquad
 t_{-1}=.32957,\qquad t_i=c_0\left(2+i\log2+\frac{51}{121}\log(2+i\log2)\right).
$$
Fix $U_*=t_i$. Every $J=[l,u]\subset[t_{i-1},t_i]$ with $1/1000\le A(t)\le1/80$ throughout is tested at this same $N$, with $w=u-l<.153$. Points give zero. The signs $\epsilon=\pm1$ use ordered endpoints in both cases. No monotonicity, full rise or first failure is needed to state the test.

Use Haar probability and $e^{t\chi}$ on each positive face, $\chi=2\operatorname{Re}$ for unit quaternions. The short periods are $(N,2N,2N,2N)$ and the long periods $(2N,2N,2N,2N)$. With the raw symmetric transfer $K$, including both half spatial weights, put
$$
 H=\operatorname{Tr}K^N,\quad F=\operatorname{Tr}K^{2N},\quad
 A=\log(H^2/F),\quad L=K^{N/2},\quad L'=K^{3N/2}.
$$
At the cuts $-N/4,N/4$ the densities of the complete spatial fields $(X,X')$ are $L(X,X')^2/H$ and $L(X,X')L'(X,X')/F$. The bridge through zero divides its step product by $L(X,X')$. Write $H,F$ also for normalized laws when used as measures. On the full short field set
$$
 D=\frac{HL'}{FL},\qquad F^*=DH,\qquad
 \ell=\mathbb E_H[D\mid Z],\qquad Y=D-\ell,\quad Y_0=D-1,\quad Y_V=\ell-1 .
$$
The ratio uses pointwise kernel values. The omitted short bridge under $F^*$ is refilled by its original short conditional. The observation $Z$ consists of the same fixed link-disjoint straight spatial products of length $N$ on the two cuts, including the specified grid and its loops, with at most $6(2N)^3$ products. Both $F^*$ and $\ell H$ have wire marginal $F^Z$, with conditional likelihood ratio $D/\ell$. For an arbitrary integrable field test $b$ the forgotten pairing is
$$
 \langle Y,b\rangle_H
 =\int \left[\mathbb E_{F^*}(b\mid Z)-\mathbb E_H(b\mid Z)\right]dF^Z .
 \tag{1}
$$
The companion is $\langle Y_V,b\rangle_H=\int\mathbb E_H(b\mid Z)d(F^Z-H^Z)$. Their sum is $\mathbb E_{F^*} b-\mathbb E_H b$.

For the [24-face cell](../LEAN/aperanton/Aperanton/ContinuumO4Restoration4D.lean#L644) at zero write $h_c=\sum_{p\in{\rm cell}}\chi_p/48$, $f=h_c-\mathbb E_H h_c$. Let $U=\langle Y,h_c\rangle_H,\ V=\langle Y_V,h_c\rangle_H$. The two local preparations have densities $e^{\pm sf}/Z_\pm$ with $s=1/2,\ Z_\pm=\mathbb E_H e^{\pm sf}$. Accept with probability $a_s(f)=sf/\sinh(sf)$, continuously extended by one. The accepted densities are
$$
 q_\pm=\frac{a_s(f)e^{\pm sf}}{A_s},\qquad A_s=\mathbb E_H[sf\coth(sf)],
 \qquad f=\frac{A_s}{2s}(q_+-q_-).
$$
Indeed the odd part of the accepted numerator is $\pm sf$ with mean zero. The acceptance fractions are $A_s/Z_\pm\ge1/\sinh1$ since $|sf|\le1$. The shifts are $\pm1/96$ on the 24 faces. Keep $A_s$ inside the coupling integral. For the physical derivative the score before centering is $12\sum_x h_{c,x}$ on each torus by the four copies of each face. Consequently $A'=-192N^4(U+V)$. This counts both volumes in [the source log ratio](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L64).

At coupling $t$, $P,Q$ are the orthogonal conditional projections of $H$ retaining respectively the even and odd collars $1+2j<r\le1+2j+2$ in periodic sup radius of the outgoing base. The center is free in both. Use [the original mask](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L173) and [the cycle](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L762) on this rectangle as in S. Put
$$
 C=PQP,\quad B=I-C,\quad S_c=Pf,\quad
 d=N/16-1,\quad \beta=(3072\log N/N)^2,\qquad x=1-c .
$$
In scalar multipliers $c$ denotes the eigenvalue of $C$ and $x$ that of $B$. For $R_0\in\{Y,Y_0,Y_V\}$ define
$$
 \int W\,d\nu_{R_0}=-\int_l^u\langle PR_0,W(B)S_c\rangle_H\,dt,\qquad m_{R_0}=\int d\nu_{R_0}.
$$
All operators, densities and conditional inner products inside the integral are at its coupling. Since $S_c=PS_c$, inserting $P$ on the first side leaves the pairing unchanged. In particular
$$
 m_{Y_0}=\frac{A(u)-A(l)}{192N^4},\qquad
 m_Y=m_{Y_0}+\int_l^u V\,dt,\qquad
 \nu_{Y_0}=\nu_Y+\nu_{Y_V}.
 \tag{2}
$$
The plus sign on $V$ comes from the external minus. Write $\nu=\nu_{R_0}$ when the reading is clear.

### 1.1 Inherited estimates and resolution

I use the following proved finite-volume inputs of [S §§1–2](WILSON_SIGNED_BANDS_BEYOND_THE_SHORT_HISTORIES_20261227_01A2B685.md#L63).
$$
 \|R_0\|_2<.08,\quad \|S_c\|_2\le1,\quad
 \|\nu\|_{\rm TV}<.013,\quad |V|\le4N^{-990},\quad
 \int p(x)d\nu=m_{R_0}p(0)\quad(\deg p\le d).
 \tag{3}
$$
The norm estimate uses $\mathbb E_H D^2=H\operatorname{Tr} K^{3N}/F^2\le e^{A/2}$ and orthogonal splitting. For the contact identity a reduced conditional update only needs the free components touching the test. Faces join bases at most one sup step apart. The contacted prefix has radius at most $3+4k\le N/4-1$ for $k\le d$ cycles, so the reduced updates fix every cut test. This gives (3) first for $c^k$ at each $t$, then for polynomials and their coupling integrals.

Use exactly [S (6)](WILSON_SIGNED_BANDS_BEYOND_THE_SHORT_HISTORIES_20261227_01A2B685.md#L128). With $L_{\rm cut}=4N^3+2N^2+N+1$ set
$$
 g=\frac{e^{-36U_* L_{\rm cut}}}{2(8N^4)^2},\qquad
 g_1=g[2\sqrt\pi(12U_*)^{3/2}]^{L_{\rm cut}},\qquad
 \eta=10^{-15},\quad \xi=\eta g^4/100,\quad
 \delta=\left(\frac{\xi}{40(1+U_*)}\right)^{D_*},\quad
 n=2\left\lceil\frac{100}{\xi\delta^2}\right\rceil+1 .
$$
Here $D_*$ is the [explicit integer recurrence of S](WILSON_SIGNED_BANDS_BEYOND_THE_SHORT_HISTORIES_20261227_01A2B685.md#L110). The gauge-averaged splice gives $B\ge g_1 I$ on the centered space. The separate moving-edge bound of S (5) bounds the coupling length on which a centered spectral value is within $b<1/4$ of any fixed $z\in[0,\beta]$ by $300U_*b^{1/D_*}$. Its proof uses a normalized Hilbert–Schmidt kernel, the determinant equal to one at zero coupling, an explicit trace norm bound on disks and real sublevel interpolation. Analyticity by itself would give no such uniform modulus. The estimate applies to every subinterval and to any additional fixed multiplier of norm at most one by charging $.08$ on the exceptional set. We will use $\delta<\xi<N^{-1000}$ and $n>g^{-8}$.

### 1.2 Exact sharp and averaged readings

For $0\le j\le(n-1)/2$ define
$$
 F_j(x)=\sum_{v=0}^{2j}\binom n v x^v(1-x)^{n-v},\quad
 G_j=\int F_j\,d\nu,\quad
 \mu_j=\frac{2j+1}{n+1},\quad D_j=\frac{(2j+1)(2j+2)}{(n+1)(n+2)},\quad p_j=F_j(\beta).
$$
Thus $F_j(x)=b_j([x,1])$ for $b_j={\rm Beta}(2j+1,n-2j)$ by differentiation. Its mean and second moment are $\mu_j,D_j$. The symbol $D_j$ is unrelated to the likelihood $D$. The single sharp **reading** $G_e$ has a smooth binomial multiplier. The spectral step itself is reconstructed using (3) and the separate resolution estimates. The restricted list is
$$
 \mathcal I=\{j:g-\delta\le\mu_j\le\beta-\delta/4\}.
$$
For $e\in\mathcal I$, $p_e\le\xi$. For $z\in[g,\beta]$ use the largest mean below or equal to $z-\delta/4$, which is at least $z-3\delta/4$. Beta variance at most $1/(4(n+2))$ bounds the probability outside $\delta/4$ of the mean by $\xi$. Thus for $|W|\le1$ fixed in spectral coordinates,
$$
 \left|\int F_e W\,d\nu-\int_{[0,z]}W\,d\nu\right|\le2\xi,\qquad |D_e-z^2|\le3\xi
 \tag{4}
$$
for that choice. This follows by beta averaging, the moving-edge length bound and $.026\xi$ for the exceptional beta mass. It includes $z=\beta$. Below $g_1$ the centered reading is zero. In particular for $W=1$, dividing the reconstruction error only on $z\ge g$ costs less than $\eta$ in the normalized maximum [S (8)](WILSON_SIGNED_BANDS_BEYOND_THE_SHORT_HISTORIES_20261227_01A2B685.md#L142). At any restricted $e$ the part of $G_e$ from $x>\beta$ is bounded by $.013p_e$ by monotonicity of $F_e$. The target in this paper is
$$
 \epsilon G_e(J)\le \kappa D_e+.013p_e,\qquad
 \kappa=7.399\cdot10^{-12}.
 \tag{5}
$$
The original sign is $+1$ for $Y$. The other sign is tested separately. Only the final scalar can be tested against zero.

Put $j_*=\max\{j\in\mathcal I:\mu_j\le g_1/2\}$. Through $j_*$, $|G_j|\le .013e^{-ng_1^2/2}$ by the binomial lower tail on $x\ge g_1$. This also holds with any $|W|\le1$. This cost is below $10^{-30}D_e$ for any restricted $e$, since $ng_1^2/2>\sqrt n$ and $D_e\ge1/n^2$. Below, take $e>j_*$ and put $h=128\log N/N$. Use exactly these averaging laws $a_{ej}$.

1. If $\mu_e<4096/N^2$, use unit mass at $j_*$. This is S (26).
2. For $4096/N^2\le\mu_e<4h^2$, use the **upper** interval $[\mu_e,(\sqrt{\mu_e}+h)^2]$. Round up.
3. For $4h^2\le\mu_e\le\beta-\delta/4$, use the **lower** interval $[(\sqrt{\mu_e}-h)^2,\mu_e]$. Round down.

For either interval let $[a-b,a+b]$ be its image under $\theta(x)=2\arcsin\sqrt x$. With $l_0=d-1$ and $\mathsf T$ the first-kind Chebyshev polynomial put
$$
 q(x)=\sum_{\pm}\mathsf T_{l_0}\left(\frac{\cos((\theta(x)\pm a)/2)}{\cos(b/2)}\right)^2.
$$
Use $q(x)dx$ restricted and normalized on the indicated interval. For upward rounding take the least mean at least $x+\delta/4$, for downward rounding the greatest mean at most $x-\delta/4$. The shift has magnitude at most $3\delta/4$. The weights are the probabilities of the resulting indices. The proofs work with any of the allowed roundings of S. These indices lie strictly on the chosen side. In particular the upper interval lies inside the range of S (19).

Write
$$
 \bar F_e=\sum_j a_{ej} F_j,\quad M_e=\int\bar F_e\,d\nu,\quad H_e=F_e-\bar F_e,\qquad
 B_e(J)=\int H_e\,d\nu=G_e-M_e .
 \tag{6}
$$
The two endpoints are $G_e$ and $M_e$. For case 1 the latter is $G_{j_*}$. For cases 2 and 3 it is $m_{R_0}+E_e$, with $|E_e|<10^{-6}N^{-5}$ by [S (19)](WILSON_SIGNED_BANDS_BEYOND_THE_SHORT_HISTORIES_20261227_01A2B685.md#L363). For $Y$ use **both** terms of (2). Thus the right side for $\epsilon B_e$ is exactly $\kappa D_e+.013p_e-\epsilon M_e$.

The entire region $x>\beta$ of $B_e$ costs at most $.013\max(p_e,\sum_j a_{ej}p_j)\le.013\xi$, since both compared functions are nonnegative decreasing. For the final reading use $H_e+\bar F_e=F_e$ first, which costs only $.013p_e$. Retaining an entire finite multiplier requires no separate tail charge. There is no assumption that the taper penalty is dominated by $p_e$ in the upper case.

## 2. The mean-index diagnostic and the actual signed heads

For a common contraction with spectral variable $c$,
$$
 c^e-\sum_j a_{ej}c^j
 =(\textstyle\sum_j a_{ej}j-e)(1-c)+O((1-c)^2).
$$
The ordinary power comparison fails the quadratic test in **each** of the three cases above since the probability lies strictly on one side. That would be the wrong history for (6).

For the actual multiplier write $k=(n-2j-1)/2$ and $A_{j,k}=(2j)!(2k)!/n!$. The paired heads before expanding are
$$
 T_v=QC^k(I-vC)^jP,\qquad
 G_j=-\int_J\frac1{A_{j,k}}\int_0^1 v^{2k}
             \langle T_v R_0,T_v f\rangle_H\,dv\,dt .
$$
Both conditional continuations start at **one** $H$ field. Their randomness is independent conditional on that field. Refolding the last $Q$ on the two even inputs inserts one $PQP=C$. Substituting $y=1-vc$ gives
$$
 F_j(1-c)=\frac1{A_{j,k}}\int_0^1 v^{2k}c^{2k+1}(1-vc)^{2j}dv
 =\sum_{r=0}^{2j}\frac{(-1)^r\binom{2j}r}{A_{j,k}(2k+r+1)}c^{2k+r+1}.
 \tag{7}
$$
These ordinary-lag coefficients are signed. They sum to one. Their lag-weighted sum is $(1-1)^{2j}/A_{j,k}=0$ for $j\ge1$. In fact $1-F_j(x)$ starts at degree $2j+1$ in $x$. All indices used here exceed one. Thus **the index means disagree, while the signed ordinary-lag first moments agree**.

For a direct check on the two normalized preparations, let the probability $P_{\pm,r}$ have density $C^rPq_\pm$ with respect to $H$. Write $p_{\pm,r}=dP_{\pm,r}^Z/dH^Z$ and $\eta_{\pm,r}=\mathbb E_{P_{\pm,r}}[D/\ell\mid Z]$. The two uncentered ordinary-lag readings against $Y,Y_V$ are
$$
 \int p_{\pm,r}(\eta_{\pm,r}-1)dF^Z,\qquad
 \int p_{\pm,r}\,d(F^Z-H^Z).
$$
This follows by conditioning on $Z$. Subtract minus from plus and multiply by $A_s/(2s)$ at the same $t$ before taking the external negative and integrating. These are the ordinary ingredients of (7). The signed polynomial or a reflection is not a probability density.

### 2.1 Summation by parts at the count boundary

For each integer $v$ put
$$
 w_{e,v}={\bf1}_{v\le2e}-\sum_{j:2j\ge v}a_{ej},\qquad
 b_{n,v}(x)=\binom nv x^v(1-x)^{n-v}.
$$
For the lower average, $w_{e,v}=\sum_{j:2j<v}a_{ej}$ up through $2e$, zero thereafter. For the upper average it is zero through $2e$ and $-\sum_{j:2j\ge v}a_{ej}$ thereafter. For the point reference it is the indicator of $2j_*<v\le2e$. In particular $w_{e,0}=w_{e,1}=0$ and the last nonzero $v$ leaves a positive $n-v$. By interchanging finite sums,
$$
 H_e(x)=\sum_v w_{e,v}b_{n,v}(x)=x^2 Q_e(x),\qquad
 Q_e(x)=\sum_{v\ge2} w_{e,v}\frac{n(n-1)}{v(v-1)}b_{n-2,v-2}(x).
 \tag{8}
$$
Hence
$$
 \boxed{\displaystyle
 B_e(J)=-\int_l^u\langle BPR_0,Q_e(B)BS_c\rangle_H\,dt .}
 \tag{9}
$$
Each branch has its own actual conditional increment, with $B=I-C$ using the same short law. To implement a monomial of $Q_e$ distribute its powers between the branches and take the product of the two conditional expectations on their common field. Formula (1) follows on moving the first branch back by adjunction. A pair of independent starting fields would replace the inner product by a product of means and generally give the wrong value.

There is a second endpoint check. If $H_e(1-c)=\sum_{r=0}^n b_r c^r$, then $\sum b_r=\sum rb_r=0$. Put $u_r=\sum_{k=0}^r(r-k+1)b_k$. Both $u_{n-1}$ and $u_n$ vanish, as do $u_{-2},u_{-1}$ by empty sums. For $L_r=-\int_J\langle PR_0,C^r S_c\rangle\,dt$ one gets
$$
 B_e=\sum_{r=0}^{n-2}u_r(L_r-2L_{r+1}+L_{r+2}).
$$
The second difference includes its two ends. The contact part $r+2\le d$ is zero, but the first two straddling terms may not be deleted. This derivation would have left a first-order boundary term for the ordinary one-sided power comparison.

### 2.2 Why the factor alone is insufficient

At either true taper, the coefficient remaining after division by $x^2$ has
$$
 \|Q_e\|_{\infty,[0,1]}\ge .8/\mu_e^2 .
 \tag{10}
$$
Here is an explicit estimate. The normalized window density is at most $N^{18}$, since $h\le b\le1.001h$ by differentiation of $2\arcsin\sqrt x$ in $\sqrt x$, $q\le2e^{2l_0 b}$ by the Chebyshev formula and its window integral exceeds one by the central interval bound proved in §4.1. At $x=\mu_e-2\delta$ for the lower taper the sharp survival probability is at least $1-\xi$. All pre-rounded means below $\mu_e-4\delta$ give survival at most $\xi$. The remaining weight is at most $4\delta N^{18}$. For the upper taper use $x=\mu_e+2\delta$ and reverse the inequalities. Thus $|H_e(x)|\ge1-2\xi-4\delta N^{18}$ and (10) follows. With the point reference and $\mu_e-\mu_{j_*}\ge4\delta$ the same conclusion follows at $\mu_e-2\delta$. For a narrower first interval the argument does not apply. Equation (10) is a scalar multiplier estimate. An actual spectral value near its maximum has not been presumed.

For a wire substitution, put $M_a(W)=\int W c^a d\nu_{Y_V}$. If using [S (12)](WILSON_SIGNED_BANDS_BEYOND_THE_SHORT_HISTORIES_20261227_01A2B685.md#L236), keep
$$
 B_e(Y)=B_e(Y_0)-2M_a(H_e)+M_{2a}(H_e)+\mathcal E,\qquad
 |\mathcal E|\le N^{-2800}(D_e+\textstyle\sum a_{ej}D_j).
$$
Use $a\le e^{1.3N\alpha}$, or $a\le e^{3.9N\alpha}$ for the 48-wire grid alone, $\alpha=\operatorname{arsinh}(1/(8U_*))$. For the point or lower average the moment sum is at most $D_e$. For the upper average the ratio of the sum to $D_e$ is at most $2(1+2\log N)^4$ by $\sqrt{\mu_e}\ge64/N$ and (4)'s beta variance estimate. Thus even the combined error is below $10^{-30}D_e$. Upon restoring the averaged endpoint, its two delayed terms must likewise be restored. The following calculation uses $Y$ exactly, so there is no wire replacement error.

## 3. Two bounded branch increments with an explicit terminal cost

The conditional reflections permit summation without the ordinary alternating coefficients of (7). No new stochastic transition is being posited. In the short $L^2$ space let
$$
 U_c=(2P-I)(2Q-I),\quad T_m=P U_c^m P\big|_{\operatorname{ran}P}
       =\mathsf T_m(2C-I)\big|_{\operatorname{ran}P},\quad m\ge0 .
 \tag{11}
$$
Both reflections are orthogonal. Indeed $U_c+U_c^{-1}$ commutes with $P$ and its half restricts to $2C-I$ there. Conjugating $U_c$ by $2P-I$ gives its inverse, so the two opposite powers have equal compression. The cosine recurrence proves (11). Each branch therefore uses the actual two conditional projections and is a contraction before differencing.

Define
$$
 r_m=-\int_J\langle PR_0,T_m S_c\rangle_H\,dt,\qquad
 q_m^*=r_m-m_{R_0},\qquad
 I_m(J)=\int_J\langle(I-T_m)PR_0,(I-T_m)S_c\rangle_H\,dt .
$$
At frequency zero the scalar is $m_{R_0}$. We have $q_m^*=0$ for $m\le d$ by (3), and $I_m=0$ for $2m\le d$. Both heads in $I_m$ have an increment. At $x=\sin^2(\theta/2)$ its multiplier on each is $1-\cos(m\theta)\le\min(2,2m^2x)$, using $|\sin(mv)|\le m|\sin v|$. Using $I-U_c^m$ on each side without compression would instead give $2(1-\cos m\theta)$ in the paired product, losing one order.

The identity $T_m^2=(I+T_{2m})/2$ gives the exact recursion
$$
 I_m=2q_m^*-\tfrac12q_{2m}^*,\qquad
 q_m^*=\frac12\sum_{r=0}^{L-1}4^{-r} I_{2^r m}+4^{-L}q_{2^L m}^* .
 \tag{12}
$$
The sign here includes the minus in the definition of $\nu$.

For each index put
$$
 a_{j,m}^{\,c}=\frac{2}{\pi m}\int_0^1\sin(m\theta(y))\,db_j(y),\qquad
 A_{e,m}=a_{e,m}^{\,c}-\sum_j a_{ej}a_{j,m}^{\,c}\qquad(m\ge1).
$$
These are the positive-frequency cosine coefficients of $F_j$ and $H_e$, respectively. Integrate the indicator of $0\le\theta\le\theta(y)$ against $\cos(m\theta)$ and use Fubini. The constant coefficients are $\int\theta(y)db_j(y)/\pi$ and the corresponding difference. All frequencies above $n$ vanish by polynomial degree. Evaluation at $\theta=0$ gives the sum of all coefficients including the constant, one for $F_j$ and zero for $H_e$. Thus
$$
 B_e=\sum_{m=d+1}^n A_{e,m}q_m^*,\qquad
 G_e=m_{R_0}+\sum_{m=d+1}^n a_{e,m}^{\,c}q_m^*.
 \tag{13}
$$
In the first equality the contact contribution before centering is exactly $-m_{R_0}\sum_{m>d} A_{e,m}$. It is included in $q_m^*$. The second equality also proves why adding back $M_e$ cancels the whole tapered part, including its numerical error, if one works with the single coefficient list $a_{e,m}^{\,c}$.

### 3.1 The finite remainder

For any list $a_m$ just used, either a single list or a difference against a probability, put
$$
 \mathcal L(a;M',L,J)=
 \frac12\sum_{m=d+1}^{M'}a_m\sum_{r=0}^{L-1}4^{-r} I_{2^r m}(J).
$$
For the full list the signed response $\sum_{m>d}a_mq_m^*$ is exactly this scalar plus
$$
 \mathcal R(a)=
 4^{-L}\sum_{m=d+1}^{M'} a_m q_{2^L m}^*
       +\sum_{m=M'+1}^n a_m q_m^* .
 \tag{14}
$$
In particular all terms through $d$ have already been paid. The two heads for a given $m,r$ must use the same frequency $2^rm$ at the same coupling. Dyadic multiples may exceed $n$. The maximum degree of one reflected branch is $2^{L-1}M'$ for $L\ge1$, with $2^L M'$ for the last terminal reading.

**Terminal estimate.** On every interval of positive integer frequencies $[p,q]$,
$$
 \left|\sum_{m=p}^q\frac{\sin(my)}m\right|\le1+\pi .
$$
Reduce by periodicity and sign to $0<y\le\pi$. Through $1/y$ each term costs at most $y$. For the tail start at $k>1/y$ and apply summation by parts using the geometric partial-sum bound $1/\sin(y/2)$, at cost at most $1/(k\sin(y/2))\le\pi$. At $y=0$ the sum is zero. Product-to-sum now bounds $\sum a_m\cos(mv)$ on this frequency interval by $4(1+\pi)/\pi$ for either list, even at $v=2^L\theta$. Evaluate also at zero for the centering. The first term in (14) thus costs at most $.013\cdot8(1+\pi)4^{-L}/\pi<.14\cdot4^{-L}$. This charge has no harmonic-series loss.

**Frequency estimate.** For $F_j(\sin^2(\theta/2))$ the modulus on the line of imaginary part $y$ is at most $(\cosh y)^n$ by the binomial theorem. Translation through $m/n$ towards decay bounds the cosine coefficient by $2e^{-m^2/(2n)}$. Thus the second term costs at most $.104n\exp[-(M')^2/(2n)]$ if $M'<n$, using $|q_m^*|\le.026$. It is zero at $M'=n$. With $\tau=10^{-20}$ choose
$$
 M'_e=\min\left(n,\left\lceil\sqrt{2n\log(n/(\tau D_e))}\right\rceil\right),\qquad
 L_e=\left\lceil\log_4(1/(\tau D_e))\right\rceil .
 \tag{15}
$$
Together the two remainders are bounded by $.244\tau D_e<2\cdot10^{-20}D_e$. This is a relative allowance at every positive mean including the bottom retained index. For each fixed branch a quadratic zero is genuine. The constants $m^4$ of its small-frequency expansion grow, so there is no uniform $O(x^2)$ inference after summation. The high spectral part of a single dyadic term can fold back into the low part. Apply the $.013p_e$ deduction to the recombined original multiplier only.

### 3.2 A single sufficient physical lemma

Use $a_m=A_{e,m}$ and $\gamma_e=G_{j_*}$ below $4096/N^2$. At and above this value use $a_m=a_{e,m}^{\,c}$ and
$$
 \gamma_e=m_Y=\frac{A(u)-A(l)}{192N^4}+\int_l^u V\,dt .
$$
Equivalently, to keep the displayed taper in the high range use $A_{e,m}$ and $\gamma_e=M_e=m_Y+E_e$. Let $\mathcal L_e=\mathcal L(a;M'_e,L_e,J)$. A sufficient estimate for the actual pair of reflected Wilson branches is
$$
 \boxed{\displaystyle
 \epsilon\mathcal L_e
 \le (\kappa-2\cdot10^{-20})D_e+.013p_e-\epsilon \gamma_e .}
 \tag{16}
$$
Using the exact signed $\mathcal R$ from (14) on the left and $\kappa$ on the right gives an equivalent condition with no slack. In the low case one can replace $-\epsilon G_{j_*}$ by $-10^{-30}D_e$ for sufficiency. The high single-list form of (16) has no unknown taper error. The $10^{-15}$ of the sharp reconstruction is separate and fits exactly within $7.4\cdot10^{-12}-\kappa$. No coupling mesh is used.

The single functional in (16) can be integrated as a primitive on each admissible component. With $\dot{\mathcal L}_e$ and $\dot \gamma_e$ denoting their integrands, set $P_e(v)=\int_{l_0'}^v(\dot{\mathcal L}_e+\dot \gamma_e)\,dt$ from the component's left end $l_0'$. The maximum of $\epsilon P_e(v)-\min_{l_0'\le u'\le v}\epsilon P_e(u')$ tests all ordered endpoints. No separate maximization of the heads, frequencies, center or wire term is called for. Section 6 gives a version permitting cancellations across frequency ranges even when estimates of separate absolute integrals fail.

## 4. A signed obstruction to keeping only two ordinary increments

Let $0\le a_1,a_2\le A_*=\lfloor2.99\log N/\beta\rfloor$ be integer delays, fixed across the coupling integral and across the two endpoints of a reading. They may differ. Define
$$
 W(x)=c^{a_1}+c^{a_2}-c^{a_1+a_2},\qquad
 T_e^{\rm inc}=\int H_e(1-W)\,d\nu,\qquad
 C_e^{\rm rem}=\int H_e W\,d\nu .
 \tag{17}
$$
Here $1-W=(1-c^{a_1})(1-c^{a_2})$ and $0\le W\le1$. Even if both branches use genuine ordinary increments, $B_e=T_e^{\rm inc}+C_e^{\rm rem}$. For equal delays the second term is exactly the two delayed readings applied to the difference $H_e$. For unequal delays it has three terms. This section quantifies the cost of omitting it, using the actual averaging weights.

### 4.1 The taper after both delays

**Lemma.** On every admissible interval, in cases 2 and 3 of §1.2, for all three signed measures,
$$
 \left|\int \bar F_e W\,d\nu-m_{R_0}\right|<10^{-10}N^{-4}.
 \tag{18}
$$
For case 1 the absolute delayed reference is at most $.013 e^{-ng_1^2/2}$. In particular (18) applies also at $W=1$. The original contact identity alone could not be applied to the full product because the degrees add.

**Proof.** Put $Z_q=\int_0^1 q(x)\,dx$ and $P_q(x)=\int_x^1 q(u)\,du/Z_q$, using the same $q$ as in §1.2 without truncating its window. Its degree is at most $d$. On the central angular interval $|\theta-a|\le b/4$ the log of the minus argument in $q$ is at least $15b^2/128$ by $\tan y\ge y$. Since $\log\cosh y\le y^2/2$, this gives
$$
 Z_q\ge \frac{3b^2}{32\pi}\exp(\sqrt{15}\,l_0b/4)
$$
by integrating over $x$ length at least $3b^2/(8\pi)$. Outside the angular window $q\le2$. Thus replacing the restricted probability by the full one costs at most $64\pi N^{-7.74}/(3h^2)$ in tail probability, as in S. For the rounding and beta smoothing, at fixed $x$ the initial points within $\delta$ of it cost at most $2\delta N^{18}$ by the density bound of §2.2. At the others, the indicator and its beta replacement differ by at most $\xi$ by the variance estimate. Therefore
$$
 \|\bar F_e-P_q\|_\infty\le64\pi N^{-7.74}/(3h^2)+N^{-900}.
 \tag{19}
$$
This estimate is uniform on the entire spectral interval.

To free degrees **without changing the window**, set $m=\lceil.97l_0\rceil$, $v=d-m$. Let hats denote complex Fourier coefficients in $\theta$. The absolute coefficients of $q$ are bounded termwise by those of
$$
 1+\mathsf T_{2l_0}(\sec(b/2)\cos(\theta/2)).
$$
Indeed the two shifts average the coefficients with phases of modulus one after the square identity. The unshifted coefficients are nonnegative. To verify this last fact, expand $\mathsf T_{2l_0}(ay)$ in $a-1\ge0$ at one. The initial Chebyshev polynomial and each derivative at $y=\cos(\theta/2)$ have nonnegative cosine coefficients. Differentiation of $\mathsf T_k$ gives $kU_{k-1}$, a sum of cosines with positive coefficients by the sine quotient, so induction applies. The extra powers of $y$ preserve this property. Only integer frequencies in $\theta$ survive by parity.

Exponential weighting at imaginary angle $4b$ now gives
$$
 \sum_{|k|\ge m}|\widehat q_k|
 \le 2e^{-4bm}\cosh(2l_0\operatorname{arcosh}(\cosh(2b)/\cos(b/2)))
 \le2e^{.245l_0 b}.
$$
For the last step $b<.0005$ and $2\operatorname{arcosh}(\cosh(2b)/\cos(b/2))\le4.125b$. For example use $\cosh(2b)\le1+2.00001b^2$, $\cos(b/2)\ge1-b^2/8$ and $\cosh(2.0625b)\ge1+(2.0625b)^2/2$. Since $\partial_\theta P_q=-q\sin\theta/(2Z_q)$, truncating $P_q$ at degree $m$ costs at most
$$
 E_q\le \frac{1}{2mZ_q}\sum_{|k|\ge m}|\widehat q_k|
 \le\frac{64\pi}{3mh^2}N^{-5.78}.
 \tag{20}
$$
Here $(\sqrt{15}/4-.245)l_0h>5.78\log N$ already at $N=2^{22}$.

Truncate each of the three powers in $W$ at degree $v$. For a positive lag $k$ exceeding $v$, the coefficients of $c^k$ are $4^{-k}\binom{2k}{k+j}$. The estimate of [S §3](WILSON_SIGNED_BANDS_BEYOND_THE_SHORT_HISTORIES_20261227_01A2B685.md#L288) bounds both tails together by $\sqrt{1+1/(2k)}e^{-q'}/\sqrt{\pi q'}$ with $q'=v^2/(k+1/2)$. It follows from the central Gaussian integral and the successive ratios. If $k\le v$ there is no error. Since $k\le2A_*$,
$$
 \frac{v^2}{2A_*+1/2}\ge5.53\log N .
$$
Indeed $v\ge .03(N/16-2)$ and $2A_*\le5.98N^2/(3072^2\log N)$, giving more than $5.53$ after division by $\log N$ at the minimum size, with the lower bound increasing. Thus $E_W\le3N^{-5.53}$.

The product of the truncations has degree at most $d$. Apply (3), charging its error also at zero, where the exact product is one. The total bound on (18) is at most
$$
 .013\left(\frac{64\pi N^{-7.74}}{3h^2}+N^{-900}\right)
 +.01301\left(\frac{64\pi N^{-5.78}}{3mh^2}+6N^{-5.53}\right).
$$
Use $|m_{R_0}|<.000060/N^4$. Multiplication by $N^4$ gives less than $3.2\cdot10^{-11}$ at the minimum size and decreases using $m\ge.97(N/16-2)$. This proves the claimed relaxed bound. At $N=4194304$ the parameters are $A_*=365510$, $m=254278$, $v=7865$. The proof works at unequal delays including zero. It does not extend the deterministic delay bound to the unbounded support of a geometric clock.

If a geometric waiting time is included, the clock on $0,1,\ldots$ of mean $q_c=(N/2048)^2/25$ inserts $(I+q_c B)^{-1}$. It is $167772.16$ cycles in mean at the minimum size. For the lag readings of §2.1 one recovers $L_r=(1+q_c)\widetilde L_r-q_c\widetilde L_{r+1}$ exactly, with tildes denoting this insertion, since $I+q_cB=(1+q_c)I-q_cC$. If a clock is placed independently on each branch both inverse factors are needed. The charge (18) is for the stated deterministic lags after any exact removal. Dropping the second reading would change the test.

### 4.2 The omitted term in the actual signed response

For $X_e$ a signed reading define
$$
 \mathcal K(X)=\max_{e>j_*,\ e\in\mathcal I}
 \frac{(\epsilon X_e-.013p_e)_+}{D_e},\quad
 C_*=7447000,\qquad Z_*=4096^2,\qquad
 J_A=\epsilon(A(u)-A(l))/192 .
$$
Here the two endpoints and $W$ are common across the maximum. With $R_0=Y$ or $Y_0$, whenever $J_A\ge0$,
$$
 \begin{aligned}
 \mathcal K(C^{\rm rem}+M)&\ge
 \frac{J_A-10^{-14}}{C_*}-\frac{2\cdot10^{-10}}{Z_*},\\
 \mathcal K(C^{\rm rem})&\ge
 \frac{J_A-10^{-14}}{C_*}-\frac{J_A+2\cdot10^{-10}}{Z_*}.
 \end{aligned}
 \tag{21}
$$
These inequalities concern the original history list. In the maximum the same two delays must be used for every index on the step. The upper and lower taper choices are made before the test. In particular, on an oriented change at least $.01058$ the first quantity would exceed $7.399\cdot10^{-12}$. On a change $.0115$ the two lower bounds exceed $8.0429\cdot10^{-12}$ and $4.47\cdot10^{-12}$, respectively. These conclusions apply separately to the joined and forgotten readings. The witness index need not be the same for them.

**Proof.** The delay multiplier is not in general a probability mixture of powers. We verify the monotonicity needed in [R (14a)](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L246) directly. With $s_j=c^{a_j}$,
$$
 0\le-\frac{W'(x)}{W(x)}
 =\frac{a_1 s_1(1-s_2)+a_2 s_2(1-s_1)}
 {(1-x)(s_1+s_2-s_1s_2)}
 \le\frac{A_*}{1-x}\quad (0\le x\le\beta).
$$
Here is the averaging argument with its upper endpoint. Put $p=N/2048$, $r=63p$, $T=r(r+1)$. Use the polynomial
$$
 f_0(z)=\sum_{j<r}(2j+1)(1-j(j+1)/T)^2 L_j(1-2z),\quad
 q_0=f_0^2/\int_0^1 f_0^2,\quad P_0(z)=\int_z^1 q_0(y)\,dy
$$
with $L_j$ ordinary Legendre polynomials. The [coefficient calculation in R](WILSON_SIGNED_RESPONSE_AT_THE_SLOW_CUTOFF_20261227_01A2B685.md#L196) gives $\int z^2 q_0<6.668/r^4<C_*/N^4$. In detail $\int f_0^2\ge T/5-r$ by the decreasing left sum in $j(j+1)$, and
$$
 \int z^2 f_0^2=\frac4{T^4}
 \left[\frac{r^2(r^4+r^2+1)}3+\frac{r^6}{2r+1}\right]
$$
by the three-term recurrence and squared norms $1/(2j+1)$. Set
$$
 L(z)=\left[\frac{\mathsf T_p((1+\beta-2z)/(1-\beta))}
 {\mathsf T_p((1+\beta)/(1-\beta))}\right]^2,\qquad P_1=P_0L.
$$
Then $\deg P_1=d,\ P_1(0)=1,\ |P_1|\le4N^{-6}$ above $\beta$. On $[0,\beta]$,
$$
 -L'/L\ge 2p\tanh(2p\operatorname{artanh}\sqrt\beta)/\sqrt\beta
       \ge \frac{2.99\log N}{\beta(1-\beta)} .
$$
For the first inequality use $\cosh y=(1+\beta-2z)/(1-\beta)$ and the decreasing ratio $\tanh(py)/\sinh y$. The second uses $2p\sqrt\beta=3\log N$ and $\beta<.000125$. Hence $P_1/W$ is decreasing and between zero and $P_0$. Let $\sigma$ have density $-(P_1/W)'$ on $[0,\beta]$ and **atom $(P_1/W)(\beta)$ at $\beta$**. Its mass is one and its second moment is at most $C_*/N^4$ by integrating $2zP_1/W$. By (3) and Fubini,
$$
 \left|m_{R_0}-\int_{[0,\beta]}
        \left(\int_{[0,z]}W\,d\nu\right)d\sigma(z)\right|
 \le .052N^{-6}.
 \tag{22}
$$
No low-band value has been given a sign.

For $z<g$ the inner reading is zero. On $[g,\beta]$ round down by (4). Indices through $j_*$ contribute at most $.013e^{-ng_1^2/2}$, plus the rounding error. All retained $D_e$ have total integral at most $C_*/N^4+3\xi$. Put $G_e^W=\int F_e W\,d\nu$. If $\mathcal K(G^W)\ge1$ the lower bound below is automatic. Otherwise the integrated penalty and reconstruction errors are below $6\xi+.013e^{-ng_1^2/2}$. Consequently
$$
 \mathcal K(G^W)\ge (J_A-10^{-14})/C_* .
$$
Indeed $.052N^{-2}<3\cdot10^{-15}$ at the minimum size, and (2) contributes at most $4wN^{4-990}$ for the wire. The other errors times $N^4$ are below $10^{-15}$.

Finally $G_e^W=C_e^{\rm rem}+\int\bar F_e W\,d\nu$. In case 1 this averaged term is negligible at the **actual** $D_e$ scale. In cases 2 and 3, $D_e\ge Z_*/N^4$. Equation (18) with and without the delays bounds $|\int\bar F_e W\,d\nu-M_e|$ by $2\cdot10^{-10}N^{-4}$, and bounds $\epsilon\int\bar F_e W\,d\nu$ by $(J_A+2\cdot10^{-10})N^{-4}$. This proves (21).

There is a much smaller threshold for a proposed remainder allowance. If $\mathcal K(C^{\rm rem})\le10^{-15}$, the second line of (21) implies
$$
 \epsilon(A(u)-A(l))
 \le 192\frac{10^{-15}+10^{-14}/C_*+2\cdot10^{-10}/Z_*}{1/C_*-1/Z_*}
 <2.602\cdot10^{-6}.
$$
For example a rise of $2.61\cdot10^{-6}$ in the chosen direction would already force $\mathcal K(C^{\rm rem})>1.003\cdot10^{-15}$. This statement is conditional on that motion and applies with the high-band deduction still present.

Thus simply pairing two short ordinary increments and charging the difference from the original edge to the $10^{-15}$ reconstruction allowance is untenable under the stated endpoint change. That allowance is already spent on a different approximation. A negative contribution of $T_e^{\rm inc}$ can cancel a positive delayed remainder. No lower bound on $B_e$ follows by discarding it.

### 4.3 A short pair of increments that does preserve the higher edges

There is a useful positive alternative when $\mu_e\ge h^2$. This includes the entire lower-taper range and part of the upper-taper range. Let
$$
 p_0=(d-1)/2,\qquad y_0=h^2/2,\qquad
 P_*(x)=\frac{\mathsf T_{p_0}((1+y_0-2x)/(1-y_0))}
              {\mathsf T_{p_0}((1+y_0)/(1-y_0))},\qquad
 \Lambda=1-P_*.
$$
The operator $\Lambda(B)$ is a signed polynomial in the same cycle with zero value at $x=0$. It is a sum of ordinary increments since its coefficients in $c$ sum to zero. It can be evaluated by the cosine recurrence. It has degree $p_0$ and norm at most $1+2N^{-5.65}$. In fact $0\le P_*\le1$ on $[0,y_0]$ and above this interval
$$
 |P_*|\le2e^{-2p_0\sqrt{y_0}}\le2N^{-5.65}.
$$
The exponent follows from $2p_0\sqrt{y_0}/\log N=4\sqrt2(1-32/N)$. By (3),
$$
 \int \Lambda^2\,d\nu=0,\qquad \int(1-\Lambda^2)\,d\nu=m_{R_0}.
$$
For $x\le y_0$, $1-F_e(x)\le\xi$ by beta concentration. For $x\ge y_0$, $|1-\Lambda^2|\le5N^{-5.65}$. Consequently
$$
 \begin{aligned}
 G_e &=m_{R_0}-\int_J
       \langle \Lambda(B)PR_0,F_e(B)\Lambda(B)S_c\rangle_H\,dt+\rho_e,\\
 \rho_e &=-\int(1-F_e)(1-\Lambda^2)\,d\nu,\qquad
 |\rho_e|\le .013(\xi+5N^{-5.65})<10^{-25}D_e .
 \end{aligned}
 \tag{22a}
$$
For the last comparison $D_e\ge h^4$, and $.013\cdot5N^{-5.65}/h^4<5.4\cdot10^{-26}$ at the minimum and decreases. The endpoint $m_{R_0}$ is essential. This calculation pays the full spectrum, including any spill above $\beta$.

For the same $\mu_e\ge h^2$ all tapered means are at least $h^2-\delta$. This follows for the lower taper from $\sqrt{\mu_e}\ge2h$ and for the upper one from its direction. Thus on $[0,y_0]$, $|H_e|\le\xi$ since both survivals are in $[1-\xi,1]$. We also have
$$
 \left|B_e+\int_J\langle\Lambda(B)PR_0,H_e(B)\Lambda(B)S_c\rangle_H\,dt\right|
 <10^{-25}D_e .
 \tag{22b}
$$
This is a source-matched replacement by a fixed polynomial increment on each head with a paid error. The high-cut version (22a) even removes the need to compute $E_e$. At the first size $p_0=131071$. Crucially the multiplier $F_e$ or $H_e$ between the branches still has high degree. A proof of smallness for the unfiltered contact would just give zero. At the smaller means the preceding support calculation is unavailable.

## 5. A separate obstruction for ordinary trajectory sampling

An exact identity for a conditional expectation can still have prohibitively large cost as an ordinary trajectory estimate. The following lower bound applies **after summing the signed polynomial on the two paths**. It does not apply to the norm-preserving decomposition of §6.

In (7) the coefficient of $c^n$ is $\binom{n-1}{2j}$, by the alternating partial sum of the binomial row. For $H_e(1-c)=\sum b_r c^r$,
$$
 |b_n|=\left|\binom{n-1}{2e}-\sum_j a_{ej}\binom{n-1}{2j}\right|
 >2^{\sqrt n}.
 \tag{23}
$$
In fact $(2j+1)/(n+1)\le\beta$ and successive positive leading coefficients on this list increase by a factor exceeding $10^6$, by taking their ratio. All indices lie on one side of $e$ in the average. Further $2e\ge(n+1)g_1/2-1>2\sqrt n$ by $n>g^{-8}$ and the lower bound $\binom{n-1}{2e}\ge((n-1)/(2e))^{2e}$ suffices. There is no such leading-coefficient argument for arbitrary two-sided weights.

Here is a precise class of estimates on the actual short field. At each $t$ start two independent continuations from the same $H$ field. Let $X_0,Y'_0$ be their states **after one cycle each**, then run both forward by ordinary $C$ transitions. For any real matrix indexed by $0\le a,b\le n-2$ with
$$
 \sum_{a,b}\Theta_{ab} c^{a+b+2}=H_e(1-c)
$$
consider the signed scalar $Z_\Theta=\sum_{a,b}\Theta_{ab}r(X_a)s(Y'_b)$. Such matrices exist because the minimum lag in (7) exceeds two. Use either $(r,s)=(R_0,f)$ or $(PR_0,S_c)$. Reversibility and conditional independence give $-\int_J\mathbb E Z_\Theta\,dt=B_e$ in both cases. Coefficients can depend on $t$ provided the same polynomial identity holds there. For $R_0=Y,Y_0$ we have the two bounds
$$
 \begin{aligned}
 \int_J\mathbb E|Z_\Theta|\,dt&\ge 2^{\sqrt n/2} w
                 &&\text{for the raw fields},\\
 \int_J\mathbb E|Z_\Theta|\,dt&\ge 2^{\sqrt n/2}|m_{R_0}|^2/w
                 &&\text{for the projected fields, }w>0 .
 \end{aligned}
 \tag{24}
$$
The second assertion can vanish. No lower bound on the projected signal has been presumed.

**Proof.** Write $a_*=96N^4$ for the absolute action bound. Given the even field, the odd field after the first $P$ dominates its stationary marginal by the factor $e^{-4ta_*}$, since the ratio is $H f_{eo}/(f_e f_o)$ for the integrated unnormalized weights. Each factor is between $e^{-ta_*}$ and $e^{ta_*}$. Then $Q$ fills the complement by its stationary conditional and $P$ preserves $H$. Thus $C$ from every input dominates $e^{-4ta_*}H$. Applied only at the two first cycles this gives joint trajectory domination by $e^{-8ta_*}$ times two independent stationary paths, however long the later paths are. This use of a small common component is a lower bound on a sampling cost.

For any centered field $r$ the stationary covariance matrix at lags $0,\dots,n-2$ has entries $\langle r,C^{|a-b|}r\rangle$. It dominates $(g_1/2)\|r\|_2^2 I$. Indeed for $0\le c\le1-g_1$ the Toeplitz matrix $c^{|a-b|}$ has Fourier density $(1-c^2)/|1-ce^{iy}|^2\ge(1-c)/(1+c)\ge g_1/2$. Integrate the resulting quadratic form over the spectral measure of $r$. Tensor the two estimates on independent paths. Consequently
$$
 \mathbb E Z_\Theta^2\ge e^{-8ta_*}\frac{g_1^2}4
 \|r\|_2^2\|s\|_2^2\sum_{a,b}\Theta_{ab}^2 .
$$
The full short and long normalized densities relative to their Haar laws are bounded between $e^{-2ta_*}, e^{2ta_*}$ and $e^{-4ta_*}, e^{4ta_*}$ respectively. The same is true of their endpoint marginals. Hence $D,\ell\le e^{6ta_*}$ and $|Z_\Theta|\le2e^{6ta_*}\sum|\Theta_{ab}|$ also after conditioning. Use $\mathbb E|Z_\Theta|\ge\mathbb E Z_\Theta^2/\|Z_\Theta\|_\infty$, Cauchy on the matrix entries and $\sum|\Theta_{ab}|\ge |b_n|$ to get
$$
 \mathbb E|Z_\Theta|\ge
 \frac{e^{-14ta_*}g_1^2}{8(n+1)^2}\|r\|_2^2\|s\|_2^2\,2^{\sqrt n}.
 \tag{25}
$$

For the raw fields, $\|f\|^2\ge e^{-2ta_*}/96$ by minimizing the squared deviation over the center and comparing with Haar. Each of the 24 distinct Haar characters has mean zero and second moment one, and different faces are orthogonal by integrating a link unique to one face. For $p_j'$ the decreasing eigenvalue weights of $K^N/H$, let $P_*=\sum(p_j')^2=e^{-A}$. Then
$$
 \|Y_0\|_2^2=\frac{\sum(p_j')^3-P_*^2}{P_*^2}
 \ge p_0'(1-p_0')(2p_0'-1)^2 .
$$
Indeed the numerator is the variance of $p_j'$ under these weights, and $p_j'\le1-p_0'$ for $j>0$. Use $e^{-A}\le p_0'\le e^{-A/2}$ on the strip, giving more than $.00046$ even after subtracting $\|Y_V\|^2\le16N^{-1980}$ for $Y$. For the projected fields use $\|PR_0\|_2^2\|S_c\|_2^2\ge|\langle PR_0,S_c\rangle|^2$ and Cauchy in $t$.

Finally $n>N^{1000},\ g_1>n^{-1/8},\ t<N$. Even $16ta_*+4\log(n+1)+20<(\log2)\sqrt n/2$ at these sizes, so (25) implies (24). No application of this inequality to the absolute value of the signed **expectation** would be valid. Exact conditional evaluation, changed representations and cancellation across couplings are outside the claimed obstruction.

## 6. An exact contraction on both branches and the remaining physical lemma

There is a second way to evaluate (9). It avoids the coefficient growth of §5, has no dyadic terminal, and requires neither a spectral projector in the observable nor an unbounded clock. The only conditional laws used in the calculation are the normalized short Wilson projections and the original cut laws.

### 6.1 Splitting the even and odd counts

Write $\sigma_e=+1$ for a lower or point reference, $\sigma_e=-1$ for an upper reference. All nonzero $w_{e,v}$ in (8) have this one sign. Put $t_v=\lfloor v/2\rfloor,\ s_v=\lfloor(n-v)/2\rfloor$. For $g_0$ a real field define
$$
 \mathcal A_{e,v}g_0=
 \sqrt{|w_{e,v}|\binom n v}\,
 \begin{cases}
 Q\, B^{t_v}C^{s_v}P g_0,&v\ \text{even},\\
 (I-Q) B^{t_v}C^{s_v}P g_0,&v\ \text{odd}.
 \end{cases}
 \tag{26}
$$
The two heads use the **same row** $v$. Both have $t_v\ge1$ on the support. Their directions at the last redraw matter. On even inputs $PQP=C$ and $P(I-Q)P=B$. Since $n$ is odd, $t_v+s_v=(n-1)/2$. Rejoining contributes one extra $C$ at an even count and one extra $B$ at an odd count. Consequently
$$
 \sum_v\mathcal A_{e,v}^*\mathcal A_{e,v}
 =P|H_e|(B)P,\qquad
 \sum_v\|\mathcal A_{e,v}g_0\|_2^2\le\|Pg_0\|_2^2 .
 \tag{27}
$$
The absolute sign on the multiplier here uses its **known deterministic sign**. It never takes the positive or absolute part of a measured cross term. In particular the following is an exact signed equality,
$$
 B_e(J)=-\sigma_e\int_l^u\sum_v
                 \langle\mathcal A_{e,v}R_0,\mathcal A_{e,v}f\rangle_H\,dt .
 \tag{28}
$$
For the accepted sources replace only the second input by $q_+-q_-$ and include $A_s/(2s)$ inside. There is no squaring of the likelihood and no fresh initial field in the product.

Another form of the last row is useful physically. Let $a=B^{t_v}C^{s_v}PR_0$, $b=B^{t_v}C^{s_v}S_c$. For even $v$ the last pairing divided by the count weight is $\mathbb E_H[Q a\,Q b]$. For odd $v$ it is $\mathbb E_H[Q(ab)-(Qa)(Qb)]$. In the latter expression the contact $Q(ab)$ is required. In particular an independent redraw on both sides at that last row, omitting the common original product, would give a different sign and value.

### 6.2 A recurrence consisting entirely of conditional projections and complements

The binomial coefficients in (26) can be avoided even during assembly. Use $P_+=P,P_-=I-P$ and $Q_+=Q,Q_-=I-Q$. Start in $P_+$, and at each step split by the next pair of projections, first $Q_\pm$, then $P_\pm$, alternating for $n$ steps. A change is a change of the sign label between two consecutive projections. It is a label of a term in an orthogonal decomposition. It is not an event of negative probability in the Wilson measure.

For a sequence $\omega$ let $J_\omega$ be the ordered product including the initial $P$, with the latest projection on the left. Let $v(\omega)$ count changes. For the two inputs apply **the same sequence**, pairing their conditional outputs. Then
$$
 \sum_{\omega:v(\omega)=v}J_\omega^*J_\omega=
 \binom n v\,P B^v C^{n-v} P.
 \tag{29}
$$
To prove this set $D_c=(U_c+U_c^{-1})/2$. This operator commutes with both reflections, since conjugating $U_c$ by either inverts it. For labels $a,b\in\{+1,-1\}$,
$$
 P_a Q_b P_a=P_a(I+abD_c)/2,\qquad Q_a P_b Q_a=Q_a(I+abD_c)/2 .
$$
This is the anticommutator of the reflections compressed to the indicated eigenspace. Fold the word from the last projection back to the first, moving the commuting factors through. On $P_+$ the factors are $C$ for a stay, $B$ for a change. The locations of the changes uniquely specify the labels, proving (29). At **every** split the sum of squared output norms equals the squared input norm. This provides a finite norm-preserving alternative to interpreting (7) as ordinary weighted path samples. It does not assert computational feasibility at $n_*$.

There is a concrete stopping version. Let $\mathcal U_k$ be the first time the count reaches $k$, set to infinity if it does not do so by $n$. At a first passage use just the prefix through that change. Sum the pairings for all such prefixes. Folding the remainder by the projection identity preserves the pairing. For a threshold $2j+1$ the resulting multiplier is
$$
 \sum_{m=2j+1}^n\binom{m-1}{2j}x^{2j+1}c^{m-2j-1}
 =1-F_j(x).
 \tag{30}
$$
The initial endpoint has total pairing $\langle PR_0,S_c\rangle$, the surviving endpoint has multiplier $F_j$, and the paths with no passage are counted at that endpoint. The signed difference of passages for $j$ and $e$, averaged with $a_{ej}$, gives $H_e$. The sign reversal for an upper taper follows from interchanging which passage is earlier. Thus there is no contact term left over at the last time.

### 6.3 One scalar involving only the part seen by the two cut laws

Here is a physical lemma with **no expenditure from the remaining coefficient**. It is equivalent at the fixed test order. It requires only a single integrated, signed covariance on the forgotten part of the actual cut record. It does not request any bounds for individual counts, times, wires or choices of sign of a spectral mode.

Compute, from the cell side alone under the normalized short kernel,
$$
 b_{e,t}=\sum_\omega |w_{e,v(\omega)}|\,J_\omega^*J_\omega f,\quad
 b_{e,t}^{\partial}(x)=\mathbb E_H[b_{e,t}\mid (X,X')=x],\quad
 \widetilde b_{e,t}=b_{e,t}^{\partial}-\mathbb E_H[b_{e,t}^{\partial}\mid Z].
 \tag{31}
$$
The adjoint is the reverse word with the original normalized conditional probabilities. This definition can use (26) instead. The bridge in the first conditional is the actual short conditional over both complementary slabs. Let $K_{t,z}$ denote the conditional **cut** law of $H$ given $Z=z$ and $L_{t,z}$ that of $F^*$, so $dL_{t,z}/dK_{t,z}=D/\ell(z)$. For a pair of independent cuts $x,x'$ given the **same wire value** $z$ under $K_{t,z}$ define
$$
 \mathcal C_e(J)=\frac12\int_l^u\int dF_t^Z(z)
 \iint\left(\frac{D_t(x)-D_t(x')}{\ell_t(z)}\right)
       \left(\widetilde b_{e,t}(x)-\widetilde b_{e,t}(x')\right)
                 dK_{t,z}(x)\,dK_{t,z}(x')\,dt .
 \tag{32}
$$
These two conditional cut replicas occur **after** folding the two branches on the common field. They do not replace the common starting field in (28). Expanding the four products yields the conditional covariance, since $K_{t,z}(D_t/\ell_t)=1$. It is exactly the long-minus-short conditional expectation of $b_{e,t}^{\partial}$ over the long wire marginal. By (1) and (28),
$$
 B_e(Y,J)=-\sigma_e\mathcal C_e(J).
$$
For $Y_V$ the corresponding scalar before $-\sigma_e$ is $\int_J\int \mathbb E_H[b_{e,t}^\partial\mid Z]\,d(F_t^Z-H_t^Z)\,dt$. Adding that scalar gives the joined calculation. No fine-field discrepancy outside these conditional projections enters (32).

**Missing edge lemma.** For each prescribed step, each $e>j_*$ of $\mathcal I$ and each admissible $J$, prove
$$
 \boxed{\displaystyle
 -\epsilon\sigma_e\mathcal C_e(J)
 \le \kappa D_e+.013p_e-
 \epsilon
 \begin{cases}
 G_{j_*}(Y,J),&\mu_e<4096/N^2,\\
 (A(u)-A(l))/(192N^4)+\int_l^u V\,dt+E_e(Y,J),&\mu_e\ge4096/N^2 .
 \end{cases}}
 \tag{33}
$$
Only $\epsilon=+1$ is required in the proposed upper bound. This is the weakest test here in the sense of exact equivalence to the specified finite test, with every endpoint retained. Formula (16) supplies a different sufficient condition with an explicit truncation, and (14) removes that truncation loss if desired. The finite test itself has the $10^{-15}$ safety allowance relative to the sharp spectral target.

For an endpoint-free numerical allowance on the **left side only**, still testing the full $J$, one can use the following sufficient coefficients multiplying $D_e$. In the low case the point reference costs less than $10^{-30}D_e$. In the upper-taper case $3.8289\cdot10^{-12}$ suffices. In the lower-taper case $7.398999\cdot10^{-12}$ suffices. Indeed the maximum charge from the high center is
$$
 \frac{23/384000+4wN^{4-990}+10^{-6}/N}{N^4D_e}.
$$
At the two starting means use $N^4D_e\ge4096^2$ and $N^4D_e\ge(256\log N)^4$ respectively. No penalty credit is needed in these conservative coefficients.

The norm identities give $|\mathcal C_e(J)|\le.08w$, including all cancellations on the two conditioned branches. They also give $\|\widetilde b_{e,t}\|_2\le\|S_c\|_2$ by orthogonal projection. These alone are far too weak. At the minimum size and $w$ approaching $.153$, the ratio of $.08w$ to $3.8289\cdot10^{-12}(4096/N^2)^2$ can reach about $5.90\cdot10^{28}$. This comparison quantifies the shortfall of the norm estimate. No such lower bound on the signed observable has been shown.

## 7. Audit and limits

At the minimum size $d=262143$, $\beta=0.0001247437792198\ldots$. The compression and integer polynomial tests used these checks.

| Algebraic check | Range | Passing cases |
|---|---|---:|
| Signed ordinary coefficient sum, first moment and leading coefficient | Odd $7\le n\le27$, $1\le j\le(n-1)/2$ | 88 |
| Ordinary expansion, two terminal sums, parity split and first passage | Same orders, all ordered distinct positive $e,j$, $x=k/10,\ 0\le k\le10$ | 7986 |
| Dyadic sign in (12) | $\cos\phi=k/10,\ -10\le k\le10$, six doublings | 126 |
| Individual projection word squared norm (29) | Six integer direction pairs, all words of lengths 1 through 9 | 6132 |
| Total split norm | Same directions and lengths | 54 |

For the polynomial tests clear $10^n$ and use $x=k/10,\ c=(10-k)/10$. Generate $b_r$ by subtracting the two rows of (7), twice prefix-sum the signed coefficients and test both final zeros and the second-difference identity. In (30) multiply a term at $m$ by $10^{n-m}$ after clearing its own denominator. For (12) start at $b/a=\cos\phi$ and check $4a(b-a)=-2(a-b)^2+(2b^2-2a^2)$ before replacing $(b,a)$ by $(2b^2-a^2,a^2)$. For the projection identity take the first coordinate axis and the directions $(3,4),(5,12),(8,15),(7,24),(0,1),(1,0)$. Starting on the first axis, clear $h'=a^2+b^2$ at every projection for direction $(a,b)$. The resulting integer squared norm for a length $k$ word with $v$ label changes must equal $(h')^k(a^2)^{k-v}(b^2)^v$. These are exact checks of algebra, including degenerate angles. They supply no data about the physical spectral measure.

For the cost in (18), the bound using $m\ge.97l_0$ and the rounded exponents $5.78,5.53$ is below $3.2\cdot10^{-11}$ after multiplying by $N^4$. For (21), $C_*/Z_*=.4438757896\ldots$, $J_0/C_*=8.04294794\ldots\cdot10^{-12}$ and $J_0/Z_*=3.57006986\ldots\cdot10^{-12}$ with $J_0=23/384000$. These margins are arithmetic evaluations of the proved inequalities. The large order $n$ has not been sampled or evaluated by quadrature.

**What is still needed.** The common conditional projections in (26)–(29) remove the cost of an ordinary alternating expansion at the operator level. The sign and size of the covariance of their output with the two cut likelihoods in (32) are still unknown. Equation (33) is the remaining physical estimate. Equation (16) with (14) is an alternative admitting cancellation across all frequencies. At higher means (22a) removes the taper from the observable at a quantified cost. In all formulations the issue is a signed Wilson response after integration over the actual interval. A short two-increment estimate whose complementary term was lost would miss the contribution quantified in (21).

No existence of a first crossing or even a nondegenerate admissible component has been assumed in the unconditional statements. Neither the conditional obstruction nor the sampling cost gives a Wilson rate, a refutation of the endpoint condition or a mass gap. This continuation is a paper proof with arithmetic checks only. It introduces no new Lean declaration, kernel verdict, build or queue entry. The [all-rungs input](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125), [charge and expansion hypotheses of 2908](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1389), continuum passage and physical mass gap are independent obligations.
