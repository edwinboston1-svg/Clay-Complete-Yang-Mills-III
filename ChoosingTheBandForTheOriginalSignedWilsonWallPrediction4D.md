# Choosing the spectral band for the original signed Wilson wall prediction

27 December 2026. Source cut 245635ceb4. Paper supplement to [the two exact tests](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md) and [the continuous cutoff comparison](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L1164). I give the minimax polynomial for one threshold, a bound using the entire band profile without a logarithmic enlargement, and the specific costs in the two common-event tests. The physical low-frequency price remains unproved.

## 1. Which operator, which pairing

Use the normalized $P_u$ and full strip of [§2](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L19) for every fixed $u\in[0,1]$, at the cutoff and separation there. The full torus tilt contains every signed F112/F123 core force. The held mixed tilt also contains the negative boundary difference when run in increasing core orientation. Use one joint strip marginal $\mu_u$ with both end densities and their partition divisor. Let
$$
  J=(R_0+R_1)/2,\qquad R_i=b(b+K_i)^{-1},\quad
  K_i=d_i^*d_i,\qquad b=8\beta>0.
$$
Indices $i$ are depth parities. This is the positive contraction, **not** the unbounded strip Laplacian $K$, a time transfer matrix, or a signed move between two prefixes. The calculation works at any $b>0$, including $36\beta$ for comparison to the older convention. The spectral window $[1-\delta,1]$ below is for $J$ and corresponds to $[0,2b\delta]$ for $2b(I-J)$ only.

Take the complete near-wall conditional expectation $P$, centered far input $h_1=E_u[X\mid Y_w]$, $X=T-P_uT$ for the entire signed tilt statistic, no separate orthogonalizations of the supports. Also use $h_2=E_u[X^2-P_u X^2\mid Y_w]$, and under the ordinary law only $h_O=E_{\mathsf W}[O_\epsilon\mid Y_w]$ with the site-minus-sum observable of [equation (21)](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L332). For each such input $h$,
$$
 P f(J)h=P h\quad(\deg f\le w,\ f(1)=1),\qquad
 w=\lfloor R/12\rfloor-\lceil R/14\rceil\ge R/100
$$
eventually. Expand each power into words, reverse the words in the pairing with a near test by self-adjointness, and apply [the fixed-time invariance argument (1)](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L40). All steps before the final one omit the last depth. One step reads at most one more depth. The polynomial does not act on a pre-cut input. The proof does not require the polynomial coefficients to have one sign.

The spectral mass at one is retained unless proved absent. Here the two nonnegative forms $I-R_i$ both vanish on a fixed vector of $J$. The spectral theorem then puts it in the kernel of both partial gradients. A positive smooth density on the compact connected sphere product makes their common null space exactly the constants. All three inputs have zero mean under their respective laws by the tower property and, for $O_\epsilon$, periodic translation. This argument precedes the visit flags. Multiplying the input by a selected flag or conditioning the strip on a realized stopped history can change both statements.

Specifically the visit increment uses $E_-[X1_G k(q)]/E_-k(q)-E_-[X1_G]$ with the detour sum flag and six-staple kernel of [§6](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L144). Its score is screened by $P h_1$ in the two linear numerators. The central visits are predictable without replacement, and the two tilted normalizers and the common density denominator are unaltered. For each list the energy is at most $(1+\sqrt{\eta_j})^2\|P h_1\|^2$ with $\eta_j$ the stated sum of conditional bad-star suprema given the near wall. No pointwise assertion on a given prefix is needed. Use the separate buffered bound for $\eta_j\le1$ at fixed tuple onset. The six stopped lists then cost at most $24$ times the wall price after integration, with no extra radius factor.

The [alternative pinned-trial calculation](DiffusiveDeficitsOfTheSignedWilsonOverlaps4D.md#L62) at a7ce3f2dfe uses a different marginal, the average of parity conditional projections with internal masks. Its equation (4) suffices for the scalar polynomial inequality in its own pairing, and [its §4](DiffusiveDeficitsOfTheSignedWilsonOverlaps4D.md#L146) already uses an unsquared Chebyshev polynomial at one threshold. The force, incoming weights and operator are not identified with those above. In particular centeredness under an unmasked law would not remove a constant after masking.

## 2. Sharp leakage for a prescribed threshold

Let $1\le m\le w$, $0<\delta<1$, $z(x)=2x/(1-\delta)-1$, $A=z(1)$ and $s=\operatorname{artanh}\sqrt\delta$. Then $A=\cosh(2s)$. With $T_m(\cos\theta)=\cos(m\theta)$ and $T_m(\cosh t)=\cosh(mt)$,
$$
 f_{\pm}(x)=T_m(z(x))/T_m(A),\quad
 f_+(x)=(1+T_m(z(x)))/(1+T_m(A)).
$$
Both have value one at one and modulus at most one on the spectrum. The second is nonnegative there. On $[0,1-\delta]$ their sharp suprema in modulus are
$$
  l_\pm=\operatorname{sech}(2ms),\qquad
  l_+=\operatorname{sech}^2(ms).
$$
For even $m=2n$ the second polynomial is exactly $[T_n(z)/T_n(A)]^2$. For odd $m$ it uses one more degree than the square with $n=\lfloor m/2\rfloor$. At $m=1$ the square alone would be constant. Spectral nonnegativity does not make $f_+(J)$ positivity preserving as a kernel on functions.

To verify minimax optimality, a real polynomial $g$ of degree at most $m$ bounded in modulus by one on $[-1,1]$ has $g(A)\le T_m(A)$. Otherwise scale $g$ down to equal $T_m$ at $A$, then the difference has alternating nonzero signs at the $m+1$ extrema and another zero at $A$. Apply this to $f/l$ after the affine change for signed leakage $l$, and to $2f/l-1$ for $0\le f\le l$ on the discarded band. Zero leakage is impossible for a polynomial taking value one at one. This proves both assertions and also shows how much is paid for the nonnegative constraint.

## 3. Physical band and optimization

Use $m=w$ and form the positive finite measure $\nu$ on **gaps** $y=1-x$ by integrating the scalar spectral measures of $h_1$ over $0\le u\le1$ with each operator and input at the same $u$. Equivalently integrate continuous functional calculus first, then take monotone limits for interval indicators. At fixed volume the varying densities are smooth and positive. Identifying the varying $L^2$ spaces by multiplication by $\sqrt p$, the conjugated partial weighted Laplacians are the same partial round Laplacian plus the smooth bounded potential $\tfrac12\Delta_i\log p+\tfrac14|d_i\log p|^2$. They have norm-continuous resolvents in $u$ by the resolvent identity. Polynomial approximation then supplies the stated measurability. No uniform bound on that potential is used. Write $V=\nu([0,1])$, $F(\delta)=\nu([0,\delta])$. At fixed $u$ the assertion below also holds without integration. Orthogonality of spectral bands **before** testing gives
$$
 \mathcal I=\int_0^1\|P h_1\|^2 du
 \ \le\ \inf_{0<\delta<1}\{F(\delta)+
       \operatorname{sech}^2(2w\,\operatorname{artanh}\sqrt\delta)\,(V-F(\delta))\}.
                                                                         \tag{1}
$$
This keeps the input mass above the threshold separate, using contraction of the whole tested sum. Projected bands need not be orthogonal. Using the square instead changes the coefficient to $\operatorname{sech}^4(2\lfloor w/2\rfloor s)$. The any-degree nonnegative choice gives $\operatorname{sech}^4(ws)$.

On the actual schedule $V\le\int P_u X^2 du=P_1 T-P_0 T\le H=C_H nR^5$, $C_H=1024/\min c_h+10^6$. This uses the derivative of the full normalized tilt and its oscillation. For a discarded squared price at most $\varepsilon n$, $0<\varepsilon<C_H R^5$, the smallest width guaranteed by the total-mass majorant and a single signed polynomial is
$$
 \delta_*=\tanh^2\!\left(\frac{\operatorname{arcosh}\sqrt{C_H R^5/\varepsilon}}{2w}\right).
$$
For $f_+$ change the numerator to $\operatorname{arcosh}((C_H R^5/\varepsilon)^{1/4})$ and the denominator to $w$. Both widths are asymptotic to $(5\log R/(4w))^2$ for fixed positive $\varepsilon,C_H$. This optimizes the uniform leakage, not the unknown distribution $F$. Using the actual measure, (1) is a better optimization. A bound $F(\delta_*)\le C n$ would yield $24(C+\varepsilon)n$ on the six clean lists. No such bound follows from the placement or from global centering. A contact comparison needing length less than $\pi$ must still check the actual numerical margin.

## 4. Avoiding the logarithm under a profile estimate

An alternative using [the polynomial of the smooth tests](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L70) is
$$
 k=\lfloor w/3\rfloor,\quad L=2k+1,\quad
 f(x)=[U_{2k}(\sqrt x)/L]^3 .
$$
Here $U_j(\cos t)=\sin((j+1)t)/\sin t$. This polynomial in $x$ has degree $3k$ and $f(1)=1$. The squared envelope is $\min(1,(L^2y)^{-3})$. Thus with $F$ continued constantly above one,
$$
 \mathcal I \le \int_1^\infty 3 z^{-4}F(z/L^2)\,dz .                    \tag{2}
$$
This is just integration of the indicator $z\ge\max(1,L^2 y)$, also valid at zero. In particular the sufficient profile
$$
                 F(d)\le n(C_0+C_1 R^5 d^{5/2}),\qquad L^{-2}\le d\le1
$$
would give $\mathcal I\le n(C_0+6 C_1 (R/L)^5)$, with $L\ge R/150-1$. No information below the left endpoint is demanded beyond the mass there. This profile is sufficient, not necessary. It can be tested by positive integrated return moments at finite times: for $0<d\le1/2$ and $a=\lfloor1/d\rfloor$,
$$
 F(d)\le4\int_0^1\langle h_1,J^a h_1\rangle du
$$
since $(1-d)^{1/d}\ge1/4$ there by concavity of $\log(1-d)$ above its chord. For $d>1/2$ use $V$. The moment calculation would concern the full signed joint score up to times of order $w^2$. The finite propagation identity itself does not extend to those times.

## 5. Exponential precision

For the common ordinary event use $f_\pm$ of degree $w$ with $\delta=\tanh^2(\gamma R/(2w))$ for a fixed $\gamma>0$. At each of the actual laws put $a_i=1_{[1-\delta,1]}(J) f_\pm(J)h_i$, including index $O$ at ordinary coupling. The error $\|P h_i-P a_i\|_2$ is at most $2e^{-\gamma R}\|h_i\|_2$. Since $|X|\le H$, $\|h_1\|\le H$, $\|h_2\|\le H^2$ and $\|h_O\|\le H$, it follows by factoring the square and then Cauchy that
$$
 \|(P h_1)^2-P h_2-[(P a_1)^2-P a_2]\|_1\le 6H^2e^{-\gamma R},\qquad
 \|P h_O-P a_O\|_1\le2He^{-\gamma R}.
$$
The two positive-part inputs [to the first-loss transfer](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L309) can therefore use the displayed truncated predictions with these additive errors. This controls errors at a fixed nonshrinking band. It does not turn a first-score second moment into a positive-part bound. Uniform exponential prices there, with an exponent before the tuple and onset allowed to depend on it, would pass to every smaller rate than half the minimum of that exponent and $\gamma$ under the ordinary law. The quantitative projection and both truncated positive parts are open.
