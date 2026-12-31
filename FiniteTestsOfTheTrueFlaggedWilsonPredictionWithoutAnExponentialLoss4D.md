# Finite tests of the true flagged Wilson prediction without an exponential loss

27 December 2026. Integrated Ring, paper proof. Source cut 9f75215c81. This continues [the shared observation](TheSharedWilsonRecordAndFiniteSignedAngularTestsWithTheFullDenominator4D.md#L15) at 816adcb651. The finite tests below approximate the **whole quotient** in its own predictive law. A projection by itself gives the lower inequality only. Here an explicit approximation gives the upper inequality too, including on a stopped list. The size of the retained signed term remains open.

## 1. Probability, pins and scores

Use [the two laws](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L19) and [the original rows](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md#L66). On the periodic $N^4$ torus the ordinary measure $\mathsf W$ uses independent probability Haar tilted by $2\beta\sum_p\operatorname{Re}U_p$ and divided by that partition. Keep $c_h>0$ fixed, then fix any nonempty finite labelled tuple of length $n$, and $0<\delta\le r_{\rm UV}$. At sufficiently late common cutoff take
$$
 4\mid N,\quad N>8R+8,\quad R=\lfloor\delta/(16a_m)\rfloor,\quad
 a_m d_\infty(z_i,z_j)\ge\delta/3\ (i\ne j),\quad
 \beta=\frac{11}{6\pi^2}\big(\log R+\tfrac{51}{121}\log\log R\big)+O_\delta(1).
$$
Labels may repeat. Every choice of signs $\epsilon_i=\pm1$ uses its own probability. With $(k,l)=(1,2),(2,3)$ for F112,F123, respectively, set
$$
 E_h(x)=8\,\Im U_{01}(x)\cdot\Im[
 U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)],\qquad
 S_i=\epsilon_i\frac{32R}{c_{h_i}}\sum_{x\in z_i+[0,\lfloor R/2\rfloor]^4}
 (E_{h_i}(x)-\mathsf W E_{h_i}(x)).
$$
See [raw_eq](Aperanton/ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D.lean#L59), [boxTilt at power five](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L704), [basepoint pins](Aperanton/UVCompositeOperatorLocalization4D.lean#L371). For $u\in[0,1]$ use $P_u=e^{uT}P_0/P_0(e^{uT})$, $X=T-P_uT$.

* On the torus $P_0=\mathsf W$, $T=\sum_i S_i$.
* For the crossing experiment $P_0$ is the product of the normalized ordinary fillings at $y_i$ through base radius $b=\lfloor4R/5\rfloor$. Set $\Delta_i=B_{y_i}-B_{y_{*i}}$ for the crossing exponents at the comparison and sign-specific maximizing exteriors of the same filling. Then $T=\sum_i(S_i-\Delta_i)$. Equivalently, tilt the product at $y_{*i}$ by $\sum_i(uS_i+(1-u)\Delta_i)$ and divide by its own integral. Both exterior assignments are fixed throughout. This reverses the parameter of (1) of the rows paper, hence also changes the derivative sign.

For $R\ge2$, $|E_h|\le16$, the box has at most $R^4$ sites, and the oscillation of each crossing difference is at most $8\beta$ per face. The base of a crossing face need not be in the ball. For a count valid also for negative steps use **$H=n(1024R^5/c_{\min}+192\beta(2b+1)^4)$** by charging each of the $4(2b+1)^4$ free links six incidences. Thus $|X|\le H$ and $H=O(nR^5)$ at the stated onset.

Hold the original prefix $C$ at one active visit, including independent randomization, choice of a fresh link $e$ and all previously disclosed values. The next choice or stop uses only these data, separately at each $u$. The original lists use the central annuli at fixed offsets from $\lfloor3R/5\rfloor$, with the six detours of each link staying inside the free region. At late cutoff the free star meets neither core nor changed crossing. A unit face has cyclic sup diameter at most one. The original reveal contributes no likelihood involving this still unseen link at fixed $C$. Additional conditioning which reads a hidden link has to be checked afresh.

Let $q=U_e$, $z$ the remaining latent variables and $dq$ probability Haar on $S^3$. Write $v_z$ for the six oriented detours in one common frame, $b_z=2\beta v_z$, $A=12\beta$. The capital $A$ here bounds the row exponent. It is distinct from the signed source $T$. At fixed $C$ the joint law is
$$
 dJ=\xi(dz)k_z(q)dq,\quad k_z(q)=e^{b_z\cdot q}/Z_z,\quad
 Z_z=\int e^{b_z\cdot q}dq,\quad p(q)=\xi k_z(q).
$$
If the remaining unnormalized weight is $w_C(z)$, $\xi$ has density $w_C Z_z/\int w_C Z_z$ against remaining Haar. This follows by integrating the free link first. In a two-copy square draw $q$ once from $p\,dq$ and each copy separately from $k_z(q)\xi(dz)/p(q)$. This leaves one $p$ below the product. All calculations below use this same denominator.

## 2. The two centerings

Use one flag $F=1_{\{|v_z|>s_0\}}$ or its complement, $s_0=1/10$ or $1/4$. In (5) the full statistic $U=XF$ omits $q$. Put
$$
 m=\xi U,\quad a=U-m,\quad N=\xi(U k_z),\quad D=N-mp=\xi(a k_z),\quad f=D/p,\quad
 \mathcal E=\int p f^2\,dq .
$$
This is the clean price or the complementary price as appropriate. Even $\xi X$ can be nonzero. Each row integrates to one, hence $\int D=0$ and
$$
 \int N^2/p=m^2+\mathcal E.
$$
The scalar is present in the raw square. It is subtracted in (5). Replacing $X$ by $X-\xi X$ before flagging changes $f$ by $-(\xi X)(E[F\mid q,C]-\xi F)$. For a $q$-dependent flag the raw identity still holds with $m=J U$, but the polynomial and analyticity arguments below need the actual $q$-independence.

Let $k'_z$ be any relative approximation with $|k'_z-k_z|\le\varepsilon k_z$. Set $p'=\xi k'_z$, $D'=\xi(a k'_z)$, keeping the entire posterior unchanged. Conditional Cauchy under $k_z(q)\xi(dz)/p(q)$ and integration give
$$
 \int (D-D')^2/p\le\varepsilon^2 J(a^2)=\varepsilon^2\operatorname{Var}_J U. \tag{1}
$$
This also holds for $a(z,q)=U(z,q)-JU$ with the same flag in the two integrals. It does not imply $\int D'=0$ in that generality. In the actual experiment $a=a(z)$, so the identity follows if each $k'_z$ integrates to one.

Use the [normalized Taylor row](TheSharedWilsonRecordAndFiniteSignedAngularTestsWithTheFullDenominator4D.md#L40) of degree $M-1$ for $M\ge\max(3,10A)$. Indeed the relative exponential remainder is at most $e^{2A}(eA/M)^M\le e^{-M}$, including zero field directly. The polynomial is positive and division by its own Haar integral gives $\varepsilon=3e^{-M}<1/4$. For nonconstant real Haar-orthonormal modes $Y_j$ through degree $M-1$ write $k'_z=1+\sum c_j(z)Y_j$. Then $N'=\xi(Uk'_z)$ has constant $m$ and $p'$ has constant one. The coefficients of $D'$ are exactly
$$
 d_j=\xi(U c_j)-m\,\xi c_j,\qquad
 \int (D')^2/p=d^\top W d,\qquad W_{ij}=\int Y_i Y_j/p.
$$
This last matrix uses reciprocal density. It is not generally the inverse of the finite compression of multiplication by $p$. The proposed orthogonal projection $Q N=N-p\int N$ in $L^2(1/p)$ also works since $p$ is a unit vector there. The triangle estimate for a general finite $N'$ with mean $m'$ gives the stated extra $|m'|\varepsilon$ from $m'(p'-p)$. In (1) centering **before** approximation avoids that triangle loss. The Haar comparison by $e^{\pm2A}$ on squared prices is correct but unnecessary.

## 3. True-law tests with a proved upper remainder

For a finite test span $V\subset L^2(p\,dq)$ put
$$
 \mathcal C(V)=\sup_{v\in V}\{2\int Dv-\int pv^2\}.
$$
It equals $\|\Pi_V f\|_p^2$ by completing the square. It equals $c^\top G^+c$ with $G_{ij}=\int p Y_iY_j$ and $c_i=\int D Y_i$ for **true** test moments on any generating list of $V$. A null combination has zero moment, so this follows by diagonalizing $G$ on its range. Include the constant test or center the entire list under $p$. Dropping just the Haar constant can cost a nonzero cross term because $p$ is nonconstant. The supremum over rational coefficients is sufficient, so the conditional value is measurable. Precisely,
$$
 0\le\mathcal E-\mathcal C(V)=\inf_{v\in V}\int p(f-v)^2. \tag{2}
$$

### 3a. Cell tests and an explicit polynomial witness

Take a deterministic Borel partition of $S^3$ of chord diameter at most $\rho=\log(6/5)/\max(1,A)$. A maximal $\rho/2$-separated set gives a cover by closed balls of radius $\rho/2$. Disjoint ambient four-balls of radius $\rho/4$ give at most $(1+4/\rho)^4$ centers. Assign overlaps including ties to the first center. Take its center as $q_0$ for each cell. Positivity gives $|\log p(q)-\log p(q_0)|\le A|q-q_0|$ by the bound on every exponent and the same mixing law. Thus $t=1/p(q_0)$ satisfies
$$
 5/8\le t p'(q)\le3/2,\qquad |1-tp'(q)|\le 1/2
$$
on this cell. For $l\ge1$ take $b=t\sum_{i<l}(1-tp')^i$. Then $|1-bp'|\le2^{-l}$, $b\ge0$, $bp\le2$. The following estimate avoids replacing $p$ even inside a signed error.
$$
 |k_z-p b k'_z|
 \le |1-bp'|k_z+b|p'-p|k_z+pb|k_z-k'_z|
 \le (2^{-l}+4\varepsilon)k_z .
$$
Apply (1) with the approximating kernel $p b k'_z$ (mass one is unnecessary for (1)). We get
$$
 0\le\mathcal E-\mathcal C(V)\le\int p(f-bD')^2
 \le (2^{-l}+12 e^{-M})^2\operatorname{Var}_J U. \tag{3}
$$
Here $V$ contains the separate cell polynomials of degree $l(M-1)$ with the cell indicators. For cell constants the global combination is redundant when centering. Each cell test is evaluated with the original $p$. The user’s reciprocal estimate also follows immediately from $1-bp=(p'-p+p(1-bp'))/p'$. No density ratio of different prefixes has been inserted. The partition does not by itself give global polynomial tests.

### 3b. A global harmonic test

Here is a second construction with no cell indicators. Set $B=\max(1,A)$, $\tau=\operatorname{arsinh}(1/(4B))$, $r=e^{-\tau}$. For four complex angles let $w=(\cos\theta_j)_{j=1}^4$ and form
$$
 F(\theta)=\frac{\xi[a\exp(b_z\cdot w)/Z_z]}{\xi[\exp(b_z\cdot w)/Z_z]}.
$$
This extends the real quotient, using the *same* $Z_z$ and posterior, even at real $w$ off the unit sphere. For $|\operatorname{Im}\theta_j|\le\tau$ one has $|\operatorname{Im}w|\le 2\sinh\tau$, so $|b_z\cdot\operatorname{Im}w|\le1/2$. Hence the denominator has real part at least $7/8$ times the positive integral at $\operatorname{Re}w$, by $\cos s\ge1-s^2/2$. The integrals are holomorphic by uniformly convergent exponential series on compact sets, using $Z_z\ge e^{-A}$. There is a neighborhood of the closed strip with no denominator zero. Uniformly $|F|\le16H/7$, with no ratio of two Wilson partition functions at different exteriors.

Shift each Fourier coefficient integral for $j\in\mathbb Z^4$ by $-i\tau\operatorname{sgn} j_\ell$ in coordinate $\ell$. The vertical sides cancel by periodicity. This gives $|\widehat F_j|\le(16H/7)r^{|j|_1}$. The series is absolutely convergent and equals the continuous function by Fourier uniqueness. Equivalently, rectangular Fejér means converge uniformly by continuity and concentration of each positive Fejér kernel, and converge to the same series by summability. Each angle enters evenly, so the cube $|j|_\infty\le d$ gives a real polynomial in the four coordinates of separate degrees $\le d$, via $\cos(j\theta)=T_j(\cos\theta)$. Restriction to $S^3$ has total degree at most $4d$. For $V_d$ all restrictions through that total degree, (2) and a union bound over the four coordinate tails give
$$
 0\le\mathcal E-\mathcal C(V_d)\le
 H^2 K_\tau^2 r^{2(d+1)},\qquad
 K_\tau=\frac{128}{7(1-r)}\left(\frac{1+r}{1-r}\right)^3. \tag{4}
$$
This estimate is additive on **squared** energy. It approximates the true function directly and needs no Taylor row. It works for the original $q$-independent flags, with arbitrary dependence on unrevealed coordinates. It would be unjustified for a discontinuous fresh-value selection. The exponential-in-$\beta$ norm equivalence of unweighted and weighted tests never enters. Since $K_\tau=O(B^4)$, the global degree needed below is only quadratic in $\log R$ for fixed data and a fixed tolerance.

## 4. Which correlations remain

At each actual prefix take a basis $Y$ of the restrictions modulo constants and put $G=\operatorname{Cov}_{p\,dq}(Y)$ and $\bar Y(z)=\int Y(q)k_z(q)dq$. If $X=\sum_x s_x X_x$ write $X_x$ with its **own global $P_u$-center**. For the two heads the coefficients are $\epsilon_i32R/c_{h_i}$ on the translated individual $E_{h_i}$, and $-1$ on the crossing differences when present. Put
$$
 C_{jx}=\operatorname{Cov}_{\xi}(F X_x,\bar Y_j),\qquad
 \mathcal C(V_d)=s^\top C^\top G^{-1} C s.                    \tag{5}
$$
Indeed summing the columns with $s$ gives $J[(U-JU)Y_j]$ in entry $j$. Full support implies positive definiteness for the basis modulo constants. With redundancies use the range formula in (2). One may orthonormalize under the predictive law at that prefix. No claim of a uniform lower bound on the eigenvalues in a fixed Haar basis is made. The ordinary and mixed experiments, signs, prefixes and $u$ generally have different $G$ and $C$.

For the special tree, closure and merger cases the [stabilizer calculation](TheExactWilsonPinStabilizerAndZeroSignedVisitsAtTreeEnds4D.md#L24) applies to the numerator and density separately. The invariant average preserves degree and the test norm cannot increase. Thus a free tree end costs zero. At first closure keep just polynomials in $\operatorname{Re}(qW^{-1})$ with Haar weight $2\sqrt{1-r_0^2}/\pi$ in that real coordinate $r_0$. At a merger of unanchored cyclic components odd degrees vanish. With one noncentral loop on each side the scalar coordinate is $a_0\cdot(q b_0 q^{-1})$ for the transported axes and its Haar law is uniform on $[-1,1]$. This scalar reduction follows also by averaging a polynomial in the entries over the two circle stabilizers. In frames taking both axes to the first imaginary unit, the circles independently rotate two complex coordinates. Invariant monomials are products of their squared moduli, whose sum is one and difference is the scalar coordinate. Keep the full span for smaller stabilizers. The basis in (5) always uses the corresponding **predictive** weight.

Sum (4) along the six predictable lists, in the correct $P_u$ prefix distributions, then integrate $du$ on $[0,1]$. If $B_0=3840 n R^3$ bounds the visits, choose $d\ge0$ with
$$
 (d+1)\tau\ge\log(K_\tau H\sqrt{B_0/n}/\varepsilon_0).
$$
The difference between the true summed price and the sum of (5) is in $[0,\varepsilon_0^2 n]$ for that flag. Alternatively (3) needs $(2^{-l}+12e^{-M})H\sqrt{B_0/n}\le\varepsilon_0$. These are uniform estimates even pathwise for sums of the conditional errors. The count uses the positive-base shell size $4[(2r_0+1)^4-(2r_0-1)^4]=256r_0^3+64r_0$, at most two such layers per origin per list and $r_0\le R$. A different program must use its own count. For integrated estimates one can use the expected number of eligible closures and mergers instead. The bound is unchanged under predictable early stopping. For exponentially accurate approximation at rate $\gamma$ increase $(d+1)\tau$ by $\gamma R$. This reduces the deterministic error, not the probability of any set. For a pathwise supremum or a radius sum, take a common degree for the largest bound or assign squared tolerances with the required sum. For clean plus complementary, add the two signed moments before squaring when requesting the unflagged price. For the unflagged martingale the initial projection is zero for fixed data and independent coins in the already normalized law. Otherwise subtract its square at the actual initial sigma field.

Thus the remaining problem can be tested with finitely many **true** moments and a quantified residual at every cutoff. A cutoff-independent bound by a constant times $n$ on the integrated (5) is still required. Nothing here prices the signed covariance in that matrix, proves the exponentially rare common ordinary exceptional event over all required radii and signs, or yields the contact partition fraction, the site estimate or the continuum gap.
