# Two actual conditional projections and a delayed Wilson current

27 December 2026. Paper follow-up to [the band calculation](ChoosingTheBandForTheOriginalSignedWilsonWallPrediction4D.md) at b3489a6203. The two observation fields below realize the resolvent average exactly. The finite current has no inverse-gap hypothesis. Its estimate on a shrinking part of the spectrum remains open.

## 1. The two observations

At each fixed $u$ take the [complete normalized joint strip](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L19). Use $h=E_u[T-P_uT\mid Y_w]$, the full signed torus score or the two-ended mixed score, $P=E_{\mu_u}[\cdot\mid Y_0]$. All signs of the two labels, all origins, the boundary differences and both partition divisors enter **before** conditioning. On the product of unit three-spheres with this smooth positive marginal $\mu_u$ let $K_i$ be its two depth-parity weighted gradient Laplacians. Put $b=8\beta>0$ and $J=\tfrac12\sum_i b(b+K_i)^{-1}$.

Draw $z\sim\mu_u$ and independently $i$ fair on $\{0,1\}$ and $t$ exponential of rate $b$. Given these draw $z'$ by $S_{i,t}=e^{-tK_i/2}$ from $z$. This is a Markov kernel on full configurations leaving the opposite parity unchanged. At fixed $i,t$ reversibility gives the reverse conditional by exactly the same kernel, with the conditional density on active links including both integrated ends and the actual divisor. This joint probability can have pins and is not replaced by a density against two independent strip marginals.

On its real $L^2$ let $\mathcal P$ condition on $z$ only, $\mathcal Q$ on $(i,t,z')$. For a function $v(z)$,
$$
  \mathcal Q v=S_{i,t}v(z'),\qquad
  \mathcal P\mathcal Q\mathcal P v
        =\tfrac12\sum_i\int_0^\infty b e^{-bt}S_{i,t}^2 v\,dt=Jv .
$$
The shared time and parity in the two half-steps are essential. The two projections here are auxiliary true-law predictions. They are neither the initial and terminal stopped record projections nor the flags. In particular nested raw-record projections would commute and their compression would retain a whole sigma field.

Identify $\operatorname{ran}\mathcal P$ isometrically with the strip space. On it set $D=(I-\mathcal Q)\mathcal P$ into the full joint space. Then $D^*=\mathcal P(I-\mathcal Q)$ with restricted target and $L=D^*D=I-J$. Everything here is bounded. For $0\le x\le1$,
$$
 \|1_{[0,x]}(L)D^*F\|\le\sqrt x\|F\|,\qquad
 \|1_{[0,x]}(L)LW\|\le x\|W\|.
$$
For the first assertion pair against unit tests in the indicated range and use $\|Dv\|^2=\langle v,Lv\rangle$. The second follows by spectral calculus. Actual membership in either range kills the kernel. Independently, in the present uncut law $\ker L$ consists of constants by the two partial gradient equations, and $h$ is centered under this precise law. No statement is inferred about another record-dependent operator.

## 2. A finite construction and the high-frequency cost

Let $\ell,k$ be nonnegative integers with $\ell+2k\le w$ and $N=(2k+1)^2$ (a time count here, not the box side). Put
$$
 Z=J^\ell h,\qquad W=\sum_{j=0}^{N-1}J^j Z,\qquad
 Z=LW+J^N Z,\qquad F=DW .
$$
Then $D^*F=LW$ exactly. This does **not** erase the terminal vector. All these powers exist even for singular $L$. The original unsmoothed prediction is reproduced by
$$
 P h=P f(J)Z,\qquad f(s)=[U_{2k}(\sqrt s)/(2k+1)]^2 .
$$
Indeed $s^\ell f(s)$ is of degree at most $w$ and has value one at one. The exact finite propagation in [§3](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L40) is used only at this degree. No power of size $N$ is asserted to have that locality.

At $y=1-s\in[0,1]$, $0\le f(s)\le\min(1,1/(Ny))$ with value one at zero gap. For $q_N(s)=\sum_{j<N}s^j$,
$$
            f(s)\le\frac{q_N(s)}{N(1-e^{-1})}.
$$
Use $1-s^N\ge1-e^{-Ny}\ge(1-e^{-1})\min(1,Ny)$ and take the limit at $y=0$. Hence
$$
 \|Ph\|^2\le\frac{\|W\|^2}{N^2(1-e^{-1})^2},\qquad
 \|W\|^2=\sum_{a,d=0}^{N-1}\langle h,J^{2\ell+a+d}h\rangle .             \tag{1}
$$
This estimates the terminal share together with the current, since $q_N$ multiplies the **whole** starting vector. For instance $\|J^N Z\|\le\|W\|/N$ by scalar monotonicity. The cross terms in (1) are for the sum of the two end scores with their original signs. There is no orthogonality across the time shifts. The norm is at this $u$, then integrated over $u$ without combining different Hilbert spaces.

For a direct, unconditional bound on part of (1), set $\ell=k=\lfloor w/3\rfloor$, $d=3\log R/(2\ell)$ for large $R$. Then $0<d<1$ and
$$
 \int_0^1\|1_{[d,1]}(L)W\|^2\,du
 \le d^{-2} e^{-2\ell d} C_H nR^5
 =\frac{4\ell^2 C_H n R^2}{9\log^2 R} .
$$
Here $\int\|h\|^2du\le P_1 T-P_0 T\le C_H nR^5$ by the derivative under the actual tilted law. The high part is therefore $O(n/\log^2 R)$ **after** division in (1). The other part must cost $O(nR^4)$ before division. This is a sufficient test using finite powers of $J$ and the full signed input. It has no predetermined small price. A bound on $\int\|F\|^2$ alone could miss all the terminal share when the spectrum concentrates at $y\ll1/N$.

## 3. Why retaining the full force and the flags matters

A stronger demand on the unreduced score fails on these same Wilson experiments. The [endpoint comparison for each cube](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L24) gives $E_0Y_i\le 32768 |V|/\beta$ and $E_1Y_i\ge(16-3/8)|V|$ eventually, at either sign and either label. The first bound uses $|Y_i|\le8Q$, the second the saturation assignment at $u\lambda_i\ge1024\beta$. They are uniform at every fixed complement of the internal links, hence valid in both actual mixtures. The additional crossing difference has oscillation $O(n\beta R^3)$. Consequently
$$
 \int_0^1 P_u X^2du=P_1T-P_0T\ \ge c nR^5
$$
eventually with $c>0$ depending on the fixed head constants. This uses $\lambda_i=32R/c_{h_i}$ and $|V|\ge R^4/16$. For *any* compression of two orthogonal projections on the whole space for which $X=LW_{\rm full}$, one has $\|W_{\rm full}\|\ge\|X\|$, since $0\le L\le I$. Thus the integrated squared budget $O(nR^4)$ fails on the full field. This does not decide it on $h$ or $Z$. At the complete wall one has already subtracted the hidden variance of $X$ at the actual tilted marginal.

Finally the original flags multiply the latent signed input in a central predictive row, not the output of the heat kernel. Condition on $Y_0$ first. At every predictable fresh visit the two linear terms still use $E_-[X1_G k(q)]/E_- k(q)-E_-[X1_G]$. Replace $X$ there by $Ph$. The full martingale difference uses $G$ plus its complement. Bound its total energy by the terminal projected square minus the initial projected square, using the common prefix law including coins. The complementary flag costs at most $\eta_j\|Ph\|^2$ as in [the original stopped calculation](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L144). Conditional expectations are orthogonal projections, but $v\mapsto E[v1_G\mid\text{prefix}]$ need not be idempotent. For example its action twice on one yields the squared conditional probability. This precludes identifying either flagged numerator directly with $\mathcal P$ or $\mathcal Q$. With the separate $\eta_j\le1$ bound use a factor 24 in squared price for all six lists. Neither (1) nor the small high-frequency price supplies the remaining part of the current, the angle margin or the exponential common-event estimates.
