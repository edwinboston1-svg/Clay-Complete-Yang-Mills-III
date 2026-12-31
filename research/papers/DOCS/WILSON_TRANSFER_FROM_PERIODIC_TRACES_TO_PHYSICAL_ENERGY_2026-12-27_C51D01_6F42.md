# Wilson transfer from periodic traces to physical energy

**An independent proof and source ledger · III · 27 December 2026 · C51D01–6F42**

**Finding.** The SU(2) source gives a cold box for every coupling through $0.32957$. A separate paper reports a box in the second-rung window $[.48890,.48892]$. The end theorem still asks for infinitely many prescribed boxes at couplings going to infinity, with field and symmetry estimates on the same sequence. I found no unconditional continuum mass gap on this path.

**Paper result.** If a Wilson box of side $N>0$ has defect at most $1/80$, then on **every spatial cube of side $2H$ with $H\ge N$** the exact one-step transfer divided by its largest eigenvalue has

$$
  \|T^j Q\|\le (2/25)^{j/N}\quad(j=0,1,\ldots),\qquad
  \operatorname{Tr}(T^H Q)\le (2/25)^{H/N}.                         \tag{1}
$$

Here $Q$ projects off the unique normalized vacuum line. This includes all gauge-invariant slice states. The proof keeps the time length fixed while enlarging the three spatial sides, then converts the resulting trace defect to an excited trace. It needs neither a dyadic final volume nor a conjecture about confinement. Sections 4–6 prove (1), a comparison for whole time slabs, and subsequential thermodynamic limits at fixed cutoff. Sections 7–9 prove the conditional physical bound **$\log(25/2)/\ell$** when $aN\le\ell$, including precise ways to identify the sector. None of these paper deductions has been compiled.

**Reading key.** S means Lean statement and relevant proof steps read. R means a stored record inspected. D means a derivation here. P labels a report in another paper. O marks an input for which I have no discharge on the specified Wilson path. A proved implication can have open inputs. The source pin is `c51d0165f83ad6570919cfe384a5a9f4270cdc13`, master, with 2908 imports. Root numbers are line numbers of `LEAN/aperanton/Aperanton.lean`, not theorem numbers. In citations such as **#667:381–411** the second range is in the module, with its exact path in Appendix B. Source files without a directory are in `LEAN/aperanton/Aperanton/`. Later handoffs are dated separately. Only this note is being added.

**Guide to the proof.** The three diagnostics are in §§2, 3 and 8. The independent transfer proof is in §§4–5, the limits and reconstruction in §§6–10, and the obstruction tests and exact open premises in §§11–12. Appendices A and B give build evidence and a linked module index.

## 1. Finite facts first

### 1.1 The law and the four quantifiers

**S.** Fix a compact Hausdorff second-countable topological group $G$ with Borel structure and a continuous unitary representation $R$ of dimension $d$. Unless stated otherwise $\beta\ge0$. Use product Haar **probability**, periodic sites, one oriented representative of each elementary square, and

$$
 s(g)=\mathrm{Re}\operatorname{tr} R(g),\qquad
 Z=\int\exp\{\beta\sum_p s(U_p)\}\,dU,\qquad
 \mathbb E F=Z^{-1}\int F\exp\{\beta\sum_p s(U_p)\}\,dU .
$$

The trace is unnormalized. For fundamental SU(2) the convention $\exp[(\beta_{\rm std}/2)\mathrm{Re\,tr}U]$ would mean $\beta_{\rm std}=2\beta$. No identification with another action convention is implicit. See #89:457–471,486–509,566–573,604–611,750–751,818–823,1412–1418. The stronger carrier type there adds $d\ge2$ and irreducibility. Neither is required for the transfer argument.

Write $Z(t;S)$ for temporal period $t$ on the **same** spatial torus $S$, and put

$$
 D_S(t)=2\log Z(t;S)-\log Z(2t;S),\qquad
 A(\beta,N)=D_{(2N)^3}(N).
$$

Here $(2N)^3$ denotes three sides. #89:1126–1131,2543–2552 and #347:128–136 identify `swapDefect4D` and `exactAxis0Defect`. The former clamps $\beta$ at zero and returns zero at side zero. Always require $N>0$. #800:52 defines `ColdCoupling A β` as $\exists N>0,\ A(\beta,N)\le1/80$.

| S | Statement actually obtained | Scope |
|---|---|---|
| #474:835–852 `charPlaq_dobrushin_cold_window` | For every $d\ge1,R,\ 0\le\beta\le1/(24d)$, $A(\beta,429)\le1/80$ and this holds for every $N\ge13728$. | Explicit common sides, general representation. |
| #2882:1514–1553 `su2_coldCoupling_upto_first_rung`, `su2_coldCoupling_upto_step` | For the defining SU(2) carrier, **for every** $0\le\beta\le32957/100000$ **there exists** a positive cold side. | Strongest unconditional interval I located for this law. No bound on $\beta$ is removed. |
| #2404:1116–1135 `su2_first_rung_from_tenth` | Cold at $T_2(1/10)$, and $\exists M_1>0\ \forall M\ge M_1$, $A(.1,M)\le1/700$ and $A(T_2(.1),2M)\le A(.1,M)+1/700$. | One coupling step. $T_2(y)=y+c\log2+(51/121)c^2\log(2)/y$ for $y>0$, #1235:162–165. #1973:62–68 and #2242:106–108 bracket the first two images at $[.32956,.32957]$ and $[.48890,.48892]$. |
| #2850:872–884,922–934 `wilson_box_under_the_mirrors` | For every such $G,R$, $\beta\ge0$ and $N>0$, **if** $A(\beta,N)<31/200$, then $A(\beta,2N)\le(32/5)A(\beta,N)^2$ and there exists a cold side at this $\beta$. | Strict bar, fixed coupling. The doubling conclusion is the useful one for a prescribed size. |

**D, more than the existential output.** The proof of #2882:1539–1546 supplies the centered-layer inequality at $\epsilon=.0804$ used by #2851:153–173. Stop inside the latter proof at its eventual normalized trace bound and use #2851:130–145, especially 135–143. This gives $A(\beta,2)\le .1549$ **uniformly over that whole interval**. It does not give $A(\beta,2)\le1/80$. With $d_*=32/5$, $d_* A(\beta,2)\le .99136<124/125$. Under each doubling this quantity at most squares. Six doublings give $d_* A(\beta,128)<(124/125)^{64}\le .64$, hence $A(\beta,128)<1/10$. Use **the other conclusion** of #2850:872–875 with the same Wilson setting as 926–929, now at side 128. It gives $A(\beta,256)\le .035$. One more squaring gives $A(\beta,512)\le .00784<1/80$. Thus the entire interval has **one common cold witness $N=512$**. This is an extraction from proofs. I have no separate Lean declaration for that common witness.

### 1.2 Second rung and moving couplings

**S, conditional.** #2877:366–382 `su2_second_rung_with_the_lengths_six_and_eight_paid` requires a single pair $m,s$ with

$$
 0\le s\le .1046,\qquad m+.205(s+.1004)\le .205^2 .
$$

For **all** $\beta\in[.48890,.48892]$ and **all** truncation indices $K\in\mathbb N$ on $4^3$, with $z=\int\mathrm{spatW}\,d\mathrm{sliceHaar}$, the following two bounds must hold. Use the exact indices, `restCoef`, `wcov`, `farIdx` and complement in those lines.

$$
 \sum_{\neg\mathrm{farIdx}(i,j)} c_i c_j\,
   \mathrm{wcov}(f_i,f_j)^2 \le m z^4,\qquad
 \sum_{J\notin\mathrm{sixFam}(K)\cup\mathrm{octFam}(K)}
   \mathrm{choicePart}(\beta,K,J)\le s z^2.
$$

The conclusion is coldness at $T_2^2(.1)$. In particular the near budget is $.205(.1046-s)$. No instance of both premises follows from the name of the theorem.

**P.** `DOCS/MILESTONE_FROM_THE_MIRRORS_TO_THE_COLD_INTERVAL_OF_SU2_2026-12-26.md` §0 grades the partial cycle sums. `LEAN/aperanton/HandoffK1WilsonDegreeTwelveAndGrowingTransfers4347C43039.md` §§1–2 distinguishes the first blocked layer from level zero. A later paper, `LEAN/aperanton/RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md` (`8e1c814bd0`), lines 3–15,35–41,185–218,240–252, reports **Theorems 1–2** with high-degree norm $.06874$, total centered norm $.28228$ and $A(\beta,2)\le.12108$ across the second window. This is a *different sufficient calculation*, including double-precision sums. I have not certified its enumeration or rounding. Even accepting it in full supplies another finite window. It neither instantiates the two sums above automatically nor supplies a UV trajectory.

**Later P/S update at `7015b28d74`.** The revised raised-weight paper §8, lines 192–218 and 222–237, now singles out #2851:246–254 `su2_second_rung_of_other_choices_mirrors`. Its *one* premise `hoth` is the full weighted double sum above without the near restriction, at most $.042025 z^4$ for every coupling in the window and every cut. The normalization is checkable. `CentredFormOfAnExpansionFromItsNearPairsAndTheVariancesOfTheConditionalMeans4D.lean`:253–259 gives $\mathrm{wcov}=z^2\mathrm{Cov}_\pi$ and the rank-one sum identity. `CutLayerOfSU2LessTheTermsOfTheFourLinkWalksIsASumOverTheOtherChoicesOfSpins4D.lean`:445–459 removes the four-link indices and gives nonnegative coefficients. Conditional on the paper's identification of the remaining nonconstant assignments and its norm bounds, the triangle inequality and nonnegative sum give

$$
 z^4(.13534+.06874)^2=.0416486464\,z^4 < .042025\,z^4 .
$$

Thus the arithmetic would meet `hoth` with margin $.0003763536 z^4$. I read `proofplan_1219/sw/level0_1226/raise/premise_test.out` under the record directory in Appendix A. It tests the arithmetic, not the premises producing the two norms. This is fully compatible with `hnear` and `hrest` still needing separate proofs if that other route is used. The fixed-index transfer warning in the K1 handoff §§4–5 and `DOCS/CHECK_OF_THE_BINARY_SPIN_SUM_AND_OF_THE_GROWING_TRANSFERS_2026-12-27.md` §§3–4 is another reason to distinguish an approximation at a fixed spatial volume from a uniform spectral assertion. The transfer proof below uses no growing-volume spin truncation.

**Status cross-check.** [The interval handoff](../DOCS/HANDOFF_2026-12-27_COLD_INTERVAL_AND_SECOND_RUNG_OF_SU2.md#L120), lines 12–23,120–159, at `0d99349b3b`, distinguishes integer enumeration from the floating-point estimates. It also corrects the reading of the older dependency page, line 40. Both #2851:246–254 and #2877:366–382 conclude at **one** coupling. I have no proof for the intervening interval $.32957<\beta<.48890$.

**S.** #2878:490–498 `wilson_cold_of_returns` has order $\forall B\ge0\ \exists m\ \forall\beta\in[0,B]$. For each $k<m$ its antecedent asks for $\ell_k<31/200$, arbitrarily large positive $N$, then a continuous $w$ with integral at most $\ell_k$, then **every** interior seam pair $(\tau,u)$, then arbitrarily many rounds with the **sum** of the $k+1,N$ and $k,2N$ `pairBound` terms at most $w(\tau,u)$. This is no license to choose the side after the seam pair. See also `DOCS/WHAT_STAYS_CONDITIONAL_IN_THE_GROUPED_RETURNS_WELD_2026-12-26.txt` §§1–2. Unbounded cold couplings, even if proved, still need a size and trajectory argument.

### 1.3 What is spectral in the Lean source

**S.** #89:1469–1476,1527–1529,1860–1878,1930ff,2133–2137,2495–2499 and #138:362–383 give the following normalization. At degree $K$ the plaquette polynomial truncates $\exp(\beta(d+1+s))$. The matrix `gramSlice` is a Gram matrix of gauge-averaged features on the spatial slice. It is positive semidefinite. Its $t$-th power trace is the polynomial partition function for $t\ge1$. The extra constant in the limiting action contributes $\exp(\#p\,\beta(d+1))$, which cancels in $D$. Write $\lambda_0>0$ for a largest eigenvalue. `normTrace` is $\sum_j\lambda_j^t/\lambda_0^t$, **including** that eigenvalue, not an expectation normalized to trace one.

#524:211–226 `poly_excited_trace_window` gives, with one maximizing index removed,

$$
 e^{D_K(t)/2}-1\ \le\ \sum_{j\ne0}(\lambda_j/\lambda_0)^t
       \ \le\ e^{D_K(t)}-1.
$$

#524:277–293 `excited_trace_eventually_window` fixes $R,\beta\ge0,t>0,S,\epsilon>0$, then for every sufficiently large degree there exists a maximizing index with $D_S(t)-\epsilon$ on the left and $D_S(t)+\epsilon$ on the right. This is a family of finite matrices. A finite spatial lattice with continuous links still has an infinite-dimensional slice space in general. Section 4 constructs its transfer directly.

### 1.4 Which Euclidean observables are already covered?

**S.** #132:101–114 and #536:3297–3316,3342–3353,3423–3446 use arbitrary finite real sums $x$ of words of labeled test functions, including the empty word $u$. Each word has bounded-support, real-valued Schwartz factors in strictly ordered disjoint positive time slabs. The left word is reversed and reflected with the product of its signs. The real form is symmetrized. #391:694–711,759–767 and #666:214–239,372–425 use the piecewise constant lift, hence **integrated cell weights**, and identify the form with the expectation of the reflected polynomial times the translated polynomial. For $F=F_x$ write

$$
 W_x=\sum_P |x_P|\prod_i B_{\alpha_{P,i}}\|f_{P,i}\|_1,\quad
 C_x(aj)=\mathbb E[\overline{F(\mathcal R U)}F(\mathrm{shift}_j U)]
                       -|\mathbb E F|^2,\qquad V_x=C_x(0).
$$

The finite result in Lean uses real $F$. $V_x$ is a connected **reflected** form. Squaring a separate mean in each summand would lose cross terms.

**#667:276–279,381–411,435–462 `mc_rung`** takes $N>0,\ A(\beta,N)\le1/80,\ k\in\mathbb N,\ H=2^kN$, a periodic cube of side $2H$, $a>0$, continuous real site fields $\phi_\alpha$ invariant under every local gauge transformation, bounded by $B_\alpha\ge0$, covariant under every integer time shift. It requires $\theta_\alpha^2=1$ and
$\phi_\alpha(\rho\sigma,U)=\theta_\alpha\phi_\alpha(\sigma,\mathcal R U)$, where $\rho\sigma_0=-\sigma_0-1$ (`ClaySpecCellReflection4D.lean`:81–86). Locality at radius $r$ in `SiteNear4D` is required for every occurrence in the support of $x$. On nonzero tests $|v|^2\le R_1^2,\ v_0\ge t_1$, with $R_1>0$. For $j\in\mathbb N$, $(r+1)a\le t_1,\ 2R_1+(4r+4)a+ja\le Ha$, it proves

$$
 |C_x(aj)|\le (17/20)^{j/N}\max(V_x,0)+12W_x^2(17/20)^{2^k}.          \tag{2}
$$

#665:506–527 is the underlying continuous gauge-invariant window estimate. #1265:195–198,299–313 gives a different extension for a compact nonabelian carrier to **any** $H\ge32N$, with `IsWinPoly` at slice $k_0+1$, width $w$, bound $K$, $2(w+1)+2k_0+1+j+g'=2H,\ g'+1\ge H$. Its factors are $2^{-j/(64N)}$ and $(3/5)K^2 2^{-H/(64N)}$. Neither asserts an all-time periodic exponential at fixed period.

**Important finer source statement.** #664:292–313 `wilson_twoSliceFn_variance_cluster` allows **any** fixed spatial sides $S$, reference $b>0$ with $D_S(b)<\log 2$, and variable period $P>0$. With $\eta=e^{D_S(b)}-1$, continuous real two-slice $\Phi$, separately gauge invariant on the two boundaries, $|\Phi|\le W$, natural $n,g,h,g'$ and
$2(n+2)+g+h+g'=P,\ g'+1\ge b$, it bounds the absolute centered `pairFn` at $g+h$ by

$$
 \eta^{h/b}\big(\mathbb E\,\mathrm{pairFn}(g)-(\mathbb E\,\mathrm{meanFn})^2\big)
         +12 W^2\eta^{\lfloor(g'+1)/b\rfloor}.
$$

#665:276–284,304–330,528–561 reduce a window beginning at $k_0+1$, width $n+1$, to its two boundaries with $g=2k_0+1$. Thus at fixed space and fixed test one can take $g'\to\infty$ **first** for each $h$, with the same bound $W$. This supplies a vanishing remainder for that class. It does not quantify over arbitrary bounded Hilbert operators. Sections 3–5 address the actual trace and vacuum maps without treating a fitted finite-time slope as spectral support.

## 2. Audit of the all-time proposal

**D · Theorem 1.** At cutoff $i$ take a Hilbert space, a unit vector $\Omega_i$, a positive self-adjoint contraction $T_i$ satisfying $T_i\Omega_i=\Omega_i$, and $Q_i=I-|\Omega_i\rangle\langle\Omega_i|$. Positivity here means spectrum in $[0,1]$, not just a positivity-preserving kernel. Let $a_i>0$ tend to zero. For each label $f$ choose a vector $f_i$. Suppose, for a common real $m_i$ with $\liminf_i m_i\ge m>0$,

$$
 \forall i,f,\ \forall n\ge0,\quad
 0\le\langle Q_i f_i,T_i^nQ_i f_i\rangle
       \le C_{i,f}(n)e^{-a_i m_i n},\qquad
 \limsup_{n\to\infty}n^{-1}\log C_{i,f}(n)\le0 .
$$

Use finite nonnegative $C$ and $\log0=-\infty$. Eventual bounds or an unbounded subsequence of powers per $i,f$ suffice with the same subexponential condition there.

*Proof.* For the spectral measure of $v=Q_i f_i$, mass $b>0$ on $[s,1]$ with $s>r_i=e^{-a_i m_i}$ would give $b s^n\le C_{i,f}(n)r_i^n$, impossible after taking roots. A countable union over rational $s$ proves the support assertion, also trivial when $r_i\ge1$. The spectral projection above $r_i$ is bounded and annihilates the entire closed span of these centered vectors. Thus on this span

$$
 \|T_i^n v\|\le r_i^n\|v\|,\qquad
 |\langle w,T_i^n v\rangle|\le r_i^n\|w\|\|v\|.
$$

The containing spectral subspace reduces $T_i$. The generating span need not itself be invariant. Constants may diverge with $i$. They have already disappeared **before** any cutoff limit.

Take a common limit Hilbert space with unit $\Omega$, $Q=I-|\Omega\rangle\langle\Omega|$, and a strongly continuous self-adjoint contraction semigroup $S(t)=e^{-tH_{\rm phys}}$, $S(0)=I,\ S(t)\Omega=\Omega$. Assume convergence of all finite Gram entries, vacuum overlaps and all generator matrix elements of $T_i^{n_i(t)}$ to those of $S(t)$ at even **one common** $t>0$, with $a_i n_i(t)\to t$. Floors work. Center by subtracting $\langle f_i,\Omega_i\rangle\langle\Omega_i,g_i\rangle$, using inner products linear in the second slot. All finite sums now pass to the limit by finite expansion. Since $\limsup r_i^{n_i(t)}\le e^{-mt}$, one gets

$$
 0\le\langle v,S(t)v\rangle\le e^{-mt}\|v\|^2
$$

on the span of the limiting centered generators. If its closure is $\Omega^\perp$, continuity and the spectral theorem exclude $[0,m)$ there. In particular $\ker H_{\rm phys}=\mathbb C\Omega$ and $\|S(s)Q\|\le e^{-ms}$ for **every** $s\ge0$. This gives uniqueness in this representation, with no assertion of uniqueness among all continuum limits. If the span is smaller, a one-time inequality controls its compression. For a sector conclusion require reduction or use the next argument. ∎

**Alternative.** Only diagonal limits for individual generators suffice at an unbounded sequence of physical times if each limiting diagonal is bounded by $B_f e^{-mt}$ there, with $B_f<\infty$ independent of time. Spectral mass on $[0,m-\epsilon]$ contradicts this as time grows. The projection kills each generator, hence its closed linear span. Even a subexponential $B_f(t)$ works. This explains exactly why a one-time test on a bare list of generators is weaker. See also `DOCS/CONTINUUM_SCALING_BRIDGE_2026-12-27_SKYDIVE.txt` lines 21–47.

**Useful finite-horizon variant.** A long but finite observation can control *leakage*, without proving a cutoff gap. If $a_i n_i=s_i\to\infty$ and a true vacuum diagonal at $n_i$ is at most $\exp[-m s_i+o(s_i)]$, its spectral mass on $[e^{-a_i(m-\epsilon)},1]$ is at most $e^{-\epsilon s_i+o(s_i)}$. Project each of finitely many bounded-norm generators onto this part. The triangle inequality kills the sum there. The complementary part has rate at least $m-\epsilon$. With the preceding one-time convergence and density let $\epsilon\downarrow0$. The small error is measured per **physical** time. A bound subexponential per lattice step need not be subexponential per physical time along a diagonal.

## 3. Audit of the periodic diagnostic

**D · Proposition 2.** At fixed spatial cutoff suppose $T\ge0$ is compact, $\|T\|=1$ with simple unit top eigenvector $\Omega$, and $Z_P=\operatorname{Tr}T^P<\infty$ for all sufficiently large periods. Here $Z_P$ denotes the **top-normalized trace**. For $B=A-\langle\Omega,A\Omega\rangle I$ with $A=A^*$ bounded and $0\le n\le P$,

$$
 V(n)=\langle B\Omega,T^n B\Omega\rangle
  \ \le\ Z_P C_P(n),\quad
 C_P(n)=\frac{\operatorname{Tr}(T^{P-n}BT^nB)}{Z_P}
                -\left(\frac{\operatorname{Tr}(T^P B)}{Z_P}\right)^2.       \tag{3}
$$

Use periods with finite trace. The proposed extra nonnegative error is valid and unnecessary.

*Proof.* In an eigenbasis let $r_0=1,\ r_k\in[0,1]$, $B_{jk}=\langle e_j,B e_k\rangle$. The uncentered numerator is $\sum_{j,k}r_j^{P-n}r_k^n |B_{jk}|^2$, with $T^0=I$. The sum is finite by weighted AM–GM against $r_j^P,r_k^P$ and bounded row and column square sums (or trace Hölder). The diagonal part after subtracting $Z_P^{-1}|\sum_jr_j^P B_{jj}|^2$ is a nonnegative weighted variance. Among the off-diagonal entries alone the row $j=0$ gives $V(n)$, since $B_{00}=0$. In fact the column $k=0$ contributes $V(P-n)$ too. This proves (3). Scalar shifts of the insertion cancel in the connected expression. Cyclicity gives invariance under moving the time origin. $C_P(n)$ depends on the separation and is symmetric under $n\leftrightarrow P-n$. ∎

For $P\ge P_0$ dominate the excited powers by the summable $r_j^{P_0}$. Simplicity gives $Z_P\downarrow1$. For each $n$, the proposed choice $P\ge2n$ with $Z_P-1\le e^{-gn/2}$ is possible. It must also belong to the good periods. With the proposed weaker inequality this gives exactly $[2C(n)+\|B\|^2]e^{-gn}$ for $g>0$. With (3), if for each $n$ there are arbitrarily large good periods with upper bound $C(n)e^{-gn}+o_{P\to\infty}(1)$, simply take that limit first to obtain $V(n)\le C(n)e^{-gn}$. No uniform trace-tail rate across cutoffs is needed. A bound verified only at a fixed aspect ratio is a different statement. For slabs the insertion need not be self-adjoint. The adjoint on the reflected slab and the lengths removed by both slabs matter.

## 4. The exact Wilson transfer and a bound at every spatial size

### 4.1 Construction on the physical slice (D)

On a finite spatial torus $S$ let $X=G^{E(S)}$ with product Haar $\mu$, $M(X_0)=\exp(\beta\sum_{p\ {\rm spatial}}s((X_0)_p))$, and $v(g)=e^{\beta s(g)}$. Define on $L^2(X,\mu)$

$$
 \mathcal K(X_0,X_1)=\sqrt{M(X_0)M(X_1)}
 \int_{G^{V(S)}}\prod_{e=(x,y)}
 v\!\left((X_0)_e h_y (X_1)_e^{-1} h_x^{-1}\right)dh .
$$

By #89:566–571 the temporal plaquette with time listed first has the inverse holonomy up to base point. Inversion and conjugation preserve $s$. The $h$'s are exactly the time links. This fixes the half spatial weights, the time unit and the gauge projection.

Here are details that allow the use of spectral traces. The unaveraged link kernel $s(uv^{-1})$ is the real Euclidean inner product of the real and imaginary matrix entries of $R(u)$ and $R(v)$. Its diagonal is $d$. The exponential is the Gram kernel of the direct sum of tensor powers of this feature, degree $k$ weighted by $\sqrt{\beta^k/k!}$, including the constant. Tensor the links and multiply by $\sqrt M$. The squared norm of the resulting feature is bounded by $\max M\,\exp(\#E\,\beta d)$. Simultaneous gauge transformations preserve the unaveraged kernel. Averaging the feature independently over the two local gauge groups therefore reduces by Haar invariance to the single relative gauge integral displayed above. In particular $\mathcal K$ is the Gram operator $L^*L$, where $Lf$ integrates $f$ against the averaged feature, after complexification. $L$ is Hilbert–Schmidt by integration of the squared feature norm. Thus $\mathcal K$ is positive trace class. The trace at one step is the integral of the diagonal by the same argument. For $P\ge2$ the kernel product trace follows by splitting into two Hilbert–Schmidt factors and using Fubini. Multiplying the kernels around the circle restores each spatial weight exactly once and proves

$$
 Z(P;S)=\operatorname{Tr}(\mathcal K^P).
$$

This construction takes the exact exponential at the outset. It requires no interchange of degree and volume limits.

The kernel is continuous and strictly positive on a compact product. Its largest eigenvalue $\lambda_0>0$ exists by compactness. Taking the absolute value of a real maximizer cannot decrease the Rayleigh quotient, and increases it strictly for a sign-changing maximizer by strict kernel positivity. The eigenfunction equation makes the nonnegative maximizer continuous and everywhere positive. A second real orthogonal maximizer would change sign. Reality of the kernel then gives simplicity over $\mathbb C$. Separately averaging the endpoints shows that the range lies in the gauge-invariant subspace $\mathcal H_S$ and $\mathcal H_S^\perp$ is killed. In particular the unit positive eigenfunction $\Omega$ is gauge invariant. Set

$$
 T=\mathcal K/\lambda_0,\quad Q=I-|\Omega\rangle\langle\Omega|,\quad
 Z_P=Z(P;S)/\lambda_0^P=1+R_P,\qquad R_p=\operatorname{Tr}(T^p Q)\ (p\ge1).
$$

A change to the probability $M\,d\mu/\int M$ conjugates by multiplication by $\sqrt{M/\int M}$, with a scalar factor on the transfer. Dividing each plaquette weight by its one-plaquette integral also contributes just a scalar per step. Neither changes $T$ up to unitary equivalence or changes $D_S$. Subtracting a spatial mean does **not** identify $\Omega$ with the constant function. Where the logarithm is defined, the physical energy is $-a^{-1}\log(\lambda/\lambda_0)$. Zero eigenvalues are killed after one step and need not have a finite logarithm. One can restrict a cutoff Hamiltonian to $(\ker T)^\perp$.

**Direct application of the user's diagnostic.** In #663:81–89 take $\Phi(V,W)=f(V)$, real continuous gauge invariant, $n=g=0,\ h=j-1,\ j\ge1$. The two factors read slices $1$ and $2+h$, hence separation **$j$**. #664:298–313 gives $P=4+h+g'$ and the unshifted term is at separation one. With $A$ multiplication by $f$, the cyclic integral above is precisely (3), also after subtracting a scalar. Its reference covariance is at most $\|f\|_\infty^2$ by Cauchy–Schwarz. Fix $S,b$ with $D_S(b)<\log2$. Let $g'\to\infty$ at each fixed $j$. Equation (3) gives

$$
 V_f(j)\le\|f\|_\infty^2\eta^{(j-1)/b}.
$$

For $0<\eta<1$ this has a fixed prefactor, and for $\eta=0$ the powers from $j=2$ vanish. Continuous gauge-invariant functions are dense in $\mathcal H_S$ by continuity density for finite regular measures followed by Haar projection, which preserves continuity. Multiplication by $\Omega$ is invertible there because its continuous positive representative has a positive minimum. Therefore $Q f\Omega$ have dense complex span in $Q\mathcal H_S$. Theorem 1 yields $\|TQ\|\le\eta^{1/b}$. This is a fixed-space, variable-time-period route actually supported by the underlying source formulas. The following argument improves the trace constant and needs no long-period observable estimate.

**D · Which Wilson loops actually generate?** For fundamental SU(2), the algebra of products of traces of **all** closed walks on a finite connected graph, including winding walks on a torus, is uniformly dense in continuous gauge-invariant functions. Fix a spanning tree. Gauge along it recursively to make every tree link the identity. The remaining holonomies are arbitrary SU(2) matrices at the root, up to simultaneous conjugation. Write them as unit quaternions $(s_j,v_j)$ with real part half the trace. Traces of single walks and concatenations of two give $s_j$ and all $v_j\cdot v_k$, since the real part of a product is $s_js_k-v_j\cdot v_k$. Concatenations of three also determine $(v_j\times v_k)\cdot v_l$ by quaternion multiplication. The Gram data determine a common orthogonal transformation on their spans. For rank three the triple products force determinant one. In lower rank choose the extension on the orthogonal complement to have determinant one. Such a rotation is conjugation by a unit quaternion, using the half-angle about its axis. Thus traces separate gauge orbits. The orbit space is compact Hausdorff by compactness of the gauge group. The real Stone–Weierstrass theorem and complexification give the assertion.

There is a **specific finite-volume obstruction** to using the source loop labels for that entire algebra. #391:402–404,467–476,497–508 requires *zero integer displacement* on the universal cover. On a periodic slice multiply every link in one direction crossing a fixed seam by $-I$. This preserves Haar and all spatial plaquettes. Acting simultaneously on both endpoints it preserves $\mathcal K$, since the two temporal plaquette signs cancel. The normalized positive $\Omega$ is fixed by simplicity. Every allowed zero-displacement walk crosses the seam an even number of times, so its trace is fixed. The trace of a once-winding spatial walk changes sign. It is nonzero near the identity configuration and hence in $L^2$. Multiplying it by $\Omega$ gives a nonzero centered gauge-invariant vector orthogonal to all the allowed trace polynomials times $\Omega$. Thus even **all** these bare labels miss a winding sector on a torus. The operator proof below covers that sector too.

On the infinite lattice the situation for **local** cylinders is different. Any finite supporting graph in the half-space of §6 can be enlarged to a connected finite graph in that half-space. All closed walks in it have zero integer displacement. Apply the tree proof there, with the full gauge group at the vertices, extending each gauge choice arbitrarily elsewhere. Uniform approximation implies approximation in the reflected seminorm because $\lvert\omega((\Theta F)F)\rvert\le\|F\|_\infty^2$. This proves density of bare trace polynomials in that fixed-spacing **local cylinder** reconstruction for SU(2). The graph and coefficients can depend on the cylinder and on the cutoff. It gives no convergence or density theorem for prescribed renormalized continuum rows.

### 4.2 Inverting the trace defect (D)

Let $r_j=\lambda_j/\lambda_0$ on the excited space, with multiplicities. For every $b\ge1$,

$$
 e^{D_S(b)}=\frac{(1+R_b)^2}{1+R_{2b}},\qquad
 0\le R_{2b}\le\min(R_b,R_b^2).
$$

The first inequality $R_{2b}\le R_b$ gives $R_b\le\eta=e^{D_S(b)}-1$. The second gives $2R_b\le\eta(1+R_b^2)$. Consequently for $\eta<1$

$$
 R_b\le \frac{\eta}{1+\sqrt{1-\eta^2}},\qquad
 R_b\le \frac{\eta(1+\eta^2)}{2}.                                    \tag{4}
$$

The smaller root is selected because $R_b<1$, and zero is immediate. The first bound is attained by a single excited eigenvalue. The second is simpler to propagate. One also has $\|TQ\|^b\le R_b$ and $R_p\le R_b^{p/b}$ for $p\ge b$, since each $r_j^b\le R_b$. The latter comparison is not used for $p<b$.

### 4.3 No rate loss between dyadic boxes (D · Theorem 3)

Fix $A(\beta,N)\le1/80$. For $H\ge N$ choose $L=2^kN\le H<2L$. The first conclusion of #2850 gives by induction

$$
 A_L:=A(\beta,L)\le d_*^{-1}q^{L/N},\qquad d_*=32/5,\quad q=2/25.
$$

Indeed each input remains at most $1/80<31/200$. We need control at time **$L$** on the new spatial slice.

**S → D.** `SwapDefectEnlargement.lean`:610–619,711–716 `et_transverse`,754–761 `enl_two_step`, imported by #1265:8, gives the following. Start at $(2L,2L,2L)$, change one still unchanged side from $2L$ to $2H$, and keep the reference time $L$. If $x$ is the old defect, the new one satisfies

$$
 0\le x'\le(H/L)\big[x+(e^x-1)^2\big]\le2\big[x+(e^x-1)^2\big].
$$

Indeed in `et_transverse` take $t=b=L$. The updated side in the error term is $2t=2L$, exactly the old side. This remains true after other sides have changed. Alternatively, to see the inequality directly, write $f_t(u)=\log Z(t;\ldots,u,\ldots)$ with the varying spatial direction treated as time. By the same positive transfer, $f_L(2H)\le(H/L)f_L(2L)$. Also $f_{2L}(2H)\ge(H/L)[f_{2L}(2L)-(e^x-1)^2]$, because the transverse excited trace at length $L$ in that geometry is at most $e^x-1$ by axis exchange, hence at length $2L$ at most its square. Subtract the second bound from twice the first.

For $0\le x\le3/50$, $e^x-1\le x/(1-x)$, so $x'\le(43/20)x$ since $2(1+(3/50)/(47/50)^2)<43/20$. The first three inputs are at most $(43/20)^j/80$ for $j=0,1,2$, each below $3/50$. After the three changes,

$$
 D_{(2H)^3}(L)\le (43/20)^3 A_L\le10 A_L\le1/8.
$$

Thus $\eta\le(8/7)10 A_L\le1/7$, and (4) yields

$$
 R_L\le (80/7)(25/49) A_L=(2000/343)A_L< 6 A_L
 \quad\text{if } A_L>0.
$$

In all cases $R_L\le(15/16)q^{L/N}$. Taking the $L$-th root for the operator, and powers $p/L$ for the trace, proves (1) and more precisely

$$
 \boxed{\ \|T^j Q\|\le (15/16)^{j/L}q^{j/N}\ (j\ge0),\qquad
         R_p\le (15/16)^{p/L} q^{p/N}\ (p\ge L).\ }                    \tag{5}
$$

The proof also works for a rectangular slice with all three sides in $[2L,4L]$, using `et_transverse` directly. We claimed (1) only on cubes. This sharpening would be lost if one first bounded the final defect by $17A_L$ and then took an $H$-th root.

**Two refinements.** With $0<A(\beta,N)\le1/80$ the same proof takes $q=d_* A(\beta,N)$. With just $A(\beta,N)<31/200$, after six doublings $d_* A(\beta,64N)<.64$, and the second law gives $d_* A(\beta,128N)\le (32/5)(.035)=28/125$. At $256N$ the side is cold. Thus for $H\ge256N$ the same argument works with $q=(28/125)^{1/128}$, since $d_*A_L\le(28/125)^{L/(128N)}$ and $A_L\le 1/80$. In particular the unconditional SU(2) interval gives rate at least $\log(125/28)/256$ per step on every $2H$ slice with $H\ge512$ by starting at $N=2$. This statement concerns finite couplings and lattice units. It supplies no sequence with $\beta\to\infty$.

## 5. From periodic slabs to the same vacuum vectors (D · Proposition 4)

Let a bounded gauge-invariant observable $F$ read the slab from slice $0$ through $w$, including spatial links at both ends and time links of the $w$ steps, as in #662:94–103. Pad by empty steps to use a common width for finitely many observables. Let $A_F(x,y)$ be the integral of the open path from $x$ to $y$ with $F$ inserted, the same half spatial factors at the ends as in §4, and a factor $\lambda_0^{-w}$. Integrate over intermediate slices and all temporal links, **keeping $F$ inside the integral**. For $w=0$ use multiplication. Endpoint gauge invariance follows by changing the integrated variables, so the operators act on the physical slice. With $W_F\ge\|F\|_\infty$,

$$
 |A_F u|\le W_F T^w|u|,\qquad \|A_F\|\le W_F,\qquad A_1=T^w .
$$

Reversing a path interchanges the endpoints and inverts the temporal links. The Haar changes of variables and inversion invariance of $s$ give $A_{\Theta F}=A_F^*$ on the reversed interval, where $\Theta F(U)=\overline{F(\mathcal R U)}$. This is reflection of the actual links. It does not impose a tensor sign convention on an arbitrary lattice field.

For $p=P-2w-j\ge1$ let $b_P(F)=\mathbb E_P F,\ b(F)=\langle\Omega,A_F\Omega\rangle,\ v_F=Q A_F\Omega$. The arcs around the circle are the reflected slab, $j$ free steps, the direct slab and $p$ free steps. Multiplication of the kernels gives

$$
 b_P(F)=Z_P^{-1}\operatorname{Tr}(A_F T^{P-w}),\qquad
 B_P(F,G;j)=Z_P^{-1}\operatorname{Tr}(A_F^*T^j A_G T^p).
$$

Here $B_P=\mathbb E_P[(\Theta F)\,\mathrm{shift}_jG]$. Adding empty steps at the far end leaves $A_F\Omega$ unchanged. Define $C_P=B_P-\overline{b_P(F)}b_P(G)$. Then

$$
 \boxed{\big|C_P(F,G;j)-\langle v_F,T^jv_G\rangle\big|
                 \le 6 W_F W_G R_p.}                                \tag{6}
$$

Indeed $T^p=|\Omega\rangle\langle\Omega|+T^pQ$, with trace norm $R_p$ for the second term. The numerator error and normalization error for the pair total at most $W_FW_G(R_p+R_P)\le2W_FW_GR_p$. Each mean error is at most $2W_F R_{P-w}$ or $2W_G R_{P-w}$, and all corresponding means are bounded by $W_F,W_G$. The product error is at most $4W_FW_GR_p$. This proves (6), including $j=0$ and the cross terms.

There is also a one-sided version $Z_P C_P(F,F;j)\ge\langle v_F,T^jv_F\rangle$. In the trace sum the weights are $r_k^p r_l^j |(A_F)_{lk}|^2$. The $k=0,l\ne0$ terms give the vacuum diagonal. The diagonal terms dominate the mean subtraction because

$$
 \left|\sum_k r_k^{P-w}(A_F)_{kk}\right|^2
 \le \left(\sum_k r_k^P\right)\sum_k r_k^{P-2w}|(A_F)_{kk}|^2
$$

by Cauchy–Schwarz, with $r_0=1$. Thus, for instance, a growing-separation test as in §2 can be applied to an upper bound on these periodic diagonals if $Z_P$ is controlled. This lower comparison alone cannot exclude a contribution to the limiting norm entirely from the rest of the trace. Equation (6) is two-sided.

**Application to (2).** The coverage in #667:416–459 gives the slab starting at 1 of width $\lfloor R_1/a\rfloor+2r+1$. Pad on the near side to use the reflection plane 0 and $w=\lfloor R_1/a\rfloor+2r+2$. The room inequality is exactly sufficient for $2w+j\le H$. Hence $P=2H$ gives $p\ge H\ge L$. From (5)–(6), first at $j$ and then at zero,

$$
 |C_P(F,F;j)|\le q^{j/N}\max(C_P(F,F;0),0)+12 W_F^2 q^{H/N}.           \tag{7}
$$

The stronger comparison with actual unwrapped vectors in (6) is often preferable. It proves a uniform rate for arbitrary bounded gauge-invariant slab insertions on the stated geometry. For the target pairing one still has to justify the reflection rule. The earlier papers `SKYDIVE_PROOF_BRIDGE_AUDIT_20261227.md` §3 and `SKYDIVE_MIXED_MIRROR_BRIDGE_20261227_49E24F.md` §§1–3 already derive the sharper dyadic factor on paper. The transverse argument in §4.3 and the explicit vacuum comparison here are separate from that derivation.

## 6. Removing the infrared cutoff

### 6.1 A constructive thermodynamic result at fixed spacing (D)

Fix $(a,\beta,N)$ with $A(\beta,N)\le1/80$. Take the cubic Wilson measures of period and spatial side $2H$, $H\to\infty$ over integers. Lift configurations periodically to the countable positive links of $\mathbb Z^4$. Their product space is compact metrizable by the assumptions on $G$, so a subsequence of probabilities converges weakly. Call any such limit $\omega$. It is translation invariant, reflection invariant and gauge invariant on cylinders, by transferring the finitely many links and the gauge transformations at their endpoints to large tori. It also satisfies the local Wilson Gibbs equations. For a finite link set the conditional integral uses only the plaquettes meeting it. The denominator is continuous and strictly positive on a compact set of boundary data. The resulting map of continuous cylinders to continuous cylinders is the same on all sufficiently large tori. Pass the integrated equation against every exterior continuous cylinder to the limit, then extend by the monotone class theorem.

For any continuous gauge-invariant cylinder in the nonnegative half, center by $\omega(F)$. For each fixed integer $j$ its reflected form converges because only finitely many links enter. Equation (6) and $q^{(2H-2w-j)/N}\to0$ show positivity, and (7) gives $0\le C_\omega(F,F;j)\le q^{j/N}C_\omega(F,F;0)$. This holds for every finite complex sum. In the OS quotient by the reflected null space, translation by one step sends $[F]$ to $[\mathrm{shift}_1 F]$. Its centered norm squared is $C_\omega(F,F;2)$ by stationarity and reflection, so nulls are preserved and the norm is at most $q^{1/N}$ on the centered space. Reflection makes the step symmetric and the $j=1$ diagonal makes it positive. The constant is fixed and has norm one. Completion gives the all-$j$ estimate for the infinite-volume gauge-invariant cylinder sector of **each such periodic limit**.

This proves existence of subsequential Gibbs states and an infrared spectral estimate at fixed cutoff. It does not prove uniqueness among Gibbs states, equality of boundary conditions, survival of a centered vector as $a\to0$, or relativistic invariance.

### 6.2 Two legitimate orders

1. **Iterated.** For each cutoff take $H\to\infty$ as above, or first take $P\to\infty$ at fixed space by (6), then take space to infinity. In the latter case the bounded local expectations agree in the large-space limit with the periodic ones along the same spatial sequence, by cutting a fixed slab and the mean estimate. After choosing the states, send $a\downarrow0$ on a common subsequence. Local normalizations that depend on volume must converge or be fixed by a consistent prescription. No uniform-in-cutoff trace rate is needed for these iterated limits.
2. **Simultaneous.** Choose the actual periods $P_i=2H_i$, $H_i a_i\to\infty$, $a_i\downarrow0$. For each fixed finite family and physical time, require room and $W_{F,i}W_{G,i} R_{P_i-2w_i-j_i}\to0$, or an equivalent error estimate. Then (6) identifies the limits on that sequence. No prior thermodynamic uniqueness or interchange of limits is used. If the weights are fixed cutoff by cutoff, finite families of local tests can be matched to an iterated limit by choosing sufficiently large volumes along the defining subsequences and diagonalizing over a countable core. This does not force a preassigned sequence to match.

## 7. The physical trajectory and what must converge

**S.** #492:604–620, #471:144–156,439–451, #1501:125–128 and #2433:101–118 specify on the faithful carrier $F$

$$
 c=\frac{11c_R}{24\pi^2},\quad p=\frac{51}{121},\quad
 N_i=2^iM,\quad a_i=\frac{\ell}{N_i},\quad
 \beta_i=b+ic\log2+pc\log(b/c+i\log2)+e_i,
$$

$$
 M\in\mathbb N_{>0},\quad \ell>0,\quad b\ge2c,\quad
 (\forall i,\ e_i\ge-c),\quad e_i\to0,\qquad
 \boxed{\forall i,\ A(\beta_i,N_i)\le1/80.}                            \tag{8}
$$

For fundamental SU(2), $c_R=4$. `ColdSchedule` packages the constraints on $b,e,A$, and positivity of $M$ is separately required. $H_i=2^{K(i)}N_i,\ P_i=2H_i,\ K(i)\ge i$ in #2908. In particular the physical side is $2^{1+K(i)}\ell$. The ultraviolet index changes coupling. Each infrared doubling at that index keeps it fixed.

**D.** This is a sampled $a(\beta)$, with $y_i=b/c+i\log2$, $\Lambda=(M/\ell)e^{-b/c}$ and

$$
 a_i=\Lambda^{-1}e^{-\beta_i/c}y_i^p e^{e_i/c}
       \sim \Lambda^{-1}e^{-\beta_i/c}(\beta_i/c)^p.
$$

The spacing and $\ell$ must be calibrated independently of the desired mass. This formula is a choice of trajectory, not a derivation of the beta function for a constructed theory. The spectral argument needs only $a_iN_i\le\ell$ eventually and a common limit. It works along an infinite good subsequence if that subsequence has the required limit. More generally use any lower limit of $-\log q_i/(a_iN_i)$ in (5) with its own vanishing remainder. A positive lattice gap at each $i$ says nothing about that lower limit.

On (8), for $j_i=\lfloor t/a_i\rfloor$, $a_i j_i\to t$ and $q^{j_i/N_i}\to e^{-m_*t}$, $m_*=\log(25/2)/\ell$. For the source mesh $t=n\ell/M$ one has exactly $j_i=n2^i$. The factor at one mesh step is $q^{1/M}$, and at $t=\ell$ it is $q$. For fixed positive-time words the supports eventually fit if $a_i r_i\to0$. In #781:122–156 the bound per label satisfies $\forall\alpha,\forall s>0,\ \text{eventually }B_{\alpha,i}\le e^{s/a_i}$. Thus $\log^+ W_{F,i}=o(1/a_i)$ for each fixed finite sum. Since $2^{K(i)}\ge2^i=\ell/(M a_i)$, the error in (7) vanishes. Merely requiring $H_i a_i\to\infty$ without a growth check on observables is inadequate for that error.

**Normalization.** Use the same local, gauge-invariant, translated fields, mixing matrices and counterterms in the Gram entries, the shifted entries and the continuum observables. For #461:84–95,112–140,543–546 the scalar field is the centered `plaqCubeCellField` times $a_i^{-4}/c_R$, with no extra $\beta_i$. For #659:157–182,248–275 a raw channel above its switch contains $a_i^{p_\alpha}$ times its operator. #669:270–290 centers and rescales by $a_i^{-p_\alpha}$ before taking a partner. Cancellation requires the matching mean, action and tower. Subtract the vacuum overlap **of the entire word** even when every individual field is centered. A time-dependent rescaling of the states would change the exponent.

## 8. Finite-horizon leakage in the actual periodic geometry

### 8.1 The user's cutoff test (D)

Let $T_i$ be positive self-adjoint contractions, $a_i>0$, $u_i$ centered, and let $\mu_i$ be the spectral measure of energy $E=-a_i^{-1}\log\lambda$ for $u_i$, putting any zero-transfer weight at $+\infty$. Its total mass is $\|u_i\|^2$, and for $s=a_i n>0$, $C_i(n)=\int e^{-sE}d\mu_i$. Suppose on $0\le n\le J_i$ the upper bound is $A_i(n)e^{-ms}+\epsilon_i(n)$ with nonnegative right-hand terms. For $0<\delta<m$, positivity gives exactly

$$
 \mu_i([0,m-\delta])\le A_i(n)e^{-\delta s}
                       +\epsilon_i(n)e^{(m-\delta)s}.                 \tag{9}
$$

This is a bound on **weight**, not a proof of empty support at each cutoff. It suffices for each fixed generator and each $\delta$ that some admissible choices make both terms tend to zero. If $A_i(n)$ is bounded for that generator, $\sup_{n\le J_i}\epsilon_i(n)\le\epsilon_i\to0$ and $a_iJ_i\to\infty,\ a_i\to0$, take

$$
 n_i=\left\lfloor a_i^{-1}\min\left\{a_iJ_i,\frac{\log(1/\epsilon_i)}{2m}\right\}\right\rfloor
$$

eventually, with $+\infty$ for the second term at zero error. The rounding loss in time is at most $a_i$. The error contribution is at most $\sqrt{\epsilon_i}$ once $\epsilon_i<1$. The same choice works for every fixed $\delta>0$.

If a weak limit of finite measures exists, use relatively **open** sets $[0,m-\delta)$ in $[0,\infty)$, controlled by (9), and the open-set inequality to get zero limiting mass below $m$. The closed-set inequality runs the wrong way. A vague limit can likewise be tested by compactly supported continuous functions strictly below $m$, without guaranteeing preservation of total mass. Alternatively project finite linear combinations as in §2 and pass their matrix elements. No convergence of eigenvectors is involved.

### 8.2 What measure does a periodic experiment see? (D)

In (6) set $G=F$ and $J=P-2w$. Use $0\le j<J$ so the unused arc always has at least one step. Define a finite positive measure $\nu$ on $\mathbb R\cup\{+\infty\}$ as follows.

* For $k\ne l$, $r_k>0$, put weight $Z_P^{-1} r_k^J |(A_F)_{lk}|^2$ at $E_{kl}=-a^{-1}\log(r_l/r_k)$. Use $+\infty$ for $r_l=0$.
* Put at zero the remaining diagonal variance $Z_P^{-1}\sum_k r_k^J |(A_F)_{kk}|^2-|b_P(F)|^2$, nonnegative by the Cauchy–Schwarz calculation in §5.

Then $C_P(F,F;j)=\int e^{-ajE}d\nu$, including $j=0$ with the integrand one. This follows by factoring $r_k^{J-j}r_l^j$. Terms with $r_k=0$ vanish on this whole interval. The weights are summable since $J\ge1$ and $A_F$ is bounded. The $k=0,l\ne0$ row is precisely the true centered vacuum measure divided by $Z_P$. The rest can contain **negative** differences and a zero-energy thermal variance. A naive interpretation as the spectral measure of the physical Hamiltonian is false.

Inequality (9) now holds on **$(-\infty,m-\delta]$** for $\nu_i$, using the whole periodic diagonal. Moreover if its right side at $s_i=a_i n_i\to\infty$ is $b_i(\delta)\to0$, for every $t_i=a_i j\in[0,s_i]$

$$
 \int_{E\le m-\delta}e^{-t_i E}\,d\nu_i
 \ \le\ e^{(s_i-t_i)(m-\delta)} C_{P_i}(F_i,F_i;n_i)
 \ \le\ e^{-(m-\delta)t_i} b_i(\delta).
$$

The high part is bounded by $e^{-(m-\delta)t_i}\nu_i(\mathbb R\cup\{+\infty\})$. This controls even very negative energies at fixed positive times. A weak convergence assertion alone would not control the unbounded integrand there. With convergence of the zero and fixed-time entries one may let $i\to\infty$, then $\delta\downarrow0$. No uniform tightness assumption is needed for this **inequality**. If the desired object is the actual vacuum measure, (3) or §5 bounds its leaking mass by $Z_{P_i}b_i(\delta)$, and (6) separately identifies the moments. In (5) $Z_{P_i}\to1$. For that cold-box case the vacuum already has the stronger hard support bound.

### 8.3 Two applications, with different quantifiers

**#664.** Use the general parameters of §1.4. By #663:81–89 a two-boundary insertion has width $w=n+1$ and $j_0=g+1$. Its reflected partner is the reversed pair. Its direct matrix is $A_\Phi(x,y)=\Phi(x,y)T^w(x,y)$ in kernel notation. At increment $h$ the actual free lengths are $j_0+h$ and $g'+1$. The spectral measure for the increment is the preceding $\nu$ multiplied by $e^{-a j_0 E}$. Its total mass is the centered reference value, finite and nonnegative. With period fixed define $D_0=P-2w-j_0$. For every $0\le h\le J\le D_0-b$ root 664 gives

$$
 A_i(h)=C_P(\Phi,\Phi;j_0),\quad
 m_i=-\log(\eta)/(ab),\quad
 \epsilon_i(h)\le12W^2\eta^{\lfloor(D_0-J)/b\rfloor}.
$$

Here $0<\eta<1$. At zero defect the positive-lag terms vanish under the stated room condition. This test allows (9) if the reference values are bounded, a common lower rate is available, $aJ\to\infty$ and the displayed error vanishes. For example take $J=\lfloor D_0/2\rfloor$ when $D_0\ge2b$ and check the resulting exponent. At fixed cutoff one may instead send $P\to\infty$ first as in §4.1. The condition $g'+1\ge b$ alone need only give **one** power of $\eta$. No arbitrary observable or UV uniformity is implicit.

**#667.** On the cube of §1.4 take the exact available horizon

$$
 J_i=\left\lfloor H_i-2R_1/a_i-4r_i-4\right\rfloor ,
\quad
 m_0=\log(20/17)/\ell,\quad
 \epsilon_i=12 W_{x,i}^2(17/20)^{2^{K(i)}}.
$$

Eventually $J_i\ge0$ and $a_iJ_i\to\infty$ on §7's schedule. The other support condition $(r_i+1)a_i\le t_1$ also holds eventually. For each $0\le j\le J_i$, $p\ge H_i$, (2) applies to the **same** word polynomial, and $A_i(j)=\max(V_{x,i},0)$ is bounded if its zero-time Gram entry converges. The §7 weight check makes $\epsilon_i\to0$ independently of $j$. This verifies the stated leakage test for the reflected **periodic** measure, including negative differences, conditional on the cold geometry and field bounds. By #665:304–330 the same slab can be handled by #664 with $n=\lfloor R_1/a_i\rfloor+2r_i,\ g=1,\ b=H_i$. In this case it is the *smallness of $\eta$* that pays for the unused arc. Using (7) instead gives $m_*$ even between dyadic boxes with its corresponding error. A lag chosen by (9) need not be a continuum mesh time since it is only a finite diagnostic. The later fixed-time convergence still has to be justified.

**Source boundary.** #668:357–409 and #540:4683–4716 give errors for every **fixed** $x,n$, eventually in the cutoff, with the latter allowing $\kappa_i\to K(x)$ and $e_i\to0$. They do not explicitly authorize substituting a prescribed diverging $n_i$. A slow diagonal is possible for a fixed word by choosing successive cutoffs large enough for the first $k$ mesh estimates with errors below $e^{-2m k\delta_{\rm mesh}}$ and bounded $\kappa$. For (9) one must still realize those estimates as diagonals of the same positive measure with room at those times. Going back to (2) supplies a quantitative horizon. The source mesh proof itself takes limits at fixed $n$ first.

## 9. A non-circular continuum theorem

**D · Theorem 5.** Take one of the two volume procedures in §6, with $a_i N_i\le\ell$, cold $N_i>0$, $a_i\downarrow0$. In the simultaneous case use (7) with $H_i\ge N_i$, room at every fixed time and vanishing error for each fixed word sum. Assume the labels, observables and signs in §1.4 with shrinking physical localization, and also full lattice translation covariance. Use real fields and complexify. There are two levels of conclusion.

* For the **time reconstruction**, assume joint convergence of the off-diagonal mixed correlators on one sequence, including the rounded translations of fixed tests, with continuity of the limit under small shifts. A concrete sufficient compactness condition, which gives a subsequence and the requisite continuity, is proved below. Assume a fixed nonzero centered norm survives on the chosen sequence.
* For the **physical conclusion**, supply a nontrivial local relativistic reconstruction of those same observables as specified in §9.2, with vacuum and time identified. No positive-energy gap, unique vacuum or large-distance exponential bound is included in those inputs.

Then the time reconstruction has spectral gap at least $m_*$. In the second case the full vacuum representation has a unique time-invariant line, a finite positive mass threshold at least $m_*$, and joint nonvacuum spectrum in $p^0>0,\ (p^0)^2-|\mathbf p|^2\ge m_*^2$. The group in this assertion is the one for which the inputs are supplied.

### 9.1 Derivation of the OS space, convergence and positivity

Here is a sufficient, entirely finite-correlator version of the first assumption.

**O · Local bounds for compactness.** Use countably many labels, or a countable determining family with a proved continuous extension. For each order, fixed label tuple and compact set in the complement of the coincidence diagonals, bound the absolute piecewise constant mixed site-correlation function by a finite constant there, eventually uniformly in the cutoffs. This is a bound on a signed *expectation*, not an absolute moment of the raw product. Alternatively ask for uniform bounds as distributions of fixed finite order on each relatively compact off-diagonal open set, with the bound on a fixed larger compact set for moving tests. This alternative suffices for what follows. It is weaker in regularity than the first version. Neither bound is claimed for the Wilson UV sequence.

**D · Extraction.** Exhaust the off-diagonal domain by compacts with rational radii and rational positive separations, each contained in the interior of a larger one. In the first version integrate against tests using the uniform $L^1$ functional bound. In the second use the relevant finite $C^k$ norm on each test space. There is a countable dense subset in each such norm by separability on compact subsets of Euclidean space (embed using the finitely many derivatives). Extract successively on the countable union of these tests, orders and label tuples, using boundedness of their values. The diagonal subsequence converges on every test by approximation and the same bound. Restrictions agree on overlaps. For tests tending to a fixed test in $C_c^\infty$ on a common compact, subtract the fixed test before passing to the limit. This also proves convergence for translations by $a_i\lfloor t/a_i\rfloor\to t$, for every fixed $t$, including zero. Rounding each coordinate and using exact discrete translation covariance gives full translation invariance of the limit. Permutation symmetry and reality pass directly. The constant word has expectation one. No interchange with a supremum over tests or times has occurred. Here each compact family of translated tests used at a fixed time has common support in a larger separated region. The proof gives local distributional limits. Global growth estimates for the project or the relativistic reconstruction are additional.

Use the same limiting tests for the actual reflected factors, including conjugation. For positive-time words define $B(F,G)$ by the limiting reflected pairing, extending conjugate-linearly in $F$. The supports in such a pair stay a positive distance apart and away from all diagonals, including at zero shift. Exact signed reflection of the fields identifies the continuum test pairing with the limit of $B_P$. Complex sums follow by expansion. By §5, for any finite sum the diagonal converges to the limit of $\|A_F\Omega_i\|^2$ in the simultaneous case. In the iterated case use §6. Thus $B\ge0$, without assuming a gap in the target. Take the null quotient and completion $\mathcal H_{\rm OS}$. The class of $1$ is the unit vector $\Omega$, and $Q[F]=[F]-\Omega B(1,F)$. This identifies the vacuum by **all** the vacuum overlaps.

Write $\tau_t$ for translation of the positive-time word deeper into the positive half. One may assume directly the convergence of the reflected entries at the rounded times, instead of the compactness condition. With just fixed-test convergence on the dyadic geometry, apply the limit at exact mesh lags and use the source OS contraction construction, or approximate arbitrary lags by exact finer dyadic lags and use continuity. For the rounded version (6)–(7) give, for every fixed $F,t\ge0$,

$$
 0\le B(F,\tau_t F)-|B(1,F)|^2
           \le e^{-m_*t}\|Q[F]\|^2 .                                  \tag{10}
$$

The lower inequality follows from the vacuum representation in §5 or reflection about the midpoint. Translation invariance and reflection imply $B(\tau_sF,\tau_tG)=B(F,\tau_{s+t}G)$. In particular $\|Q[\tau_t F]\|^2$ is the left side of (10) at $2t$. Since the mean is invariant, translations preserve nulls and extend to self-adjoint contractions $S(t)$, fixing $\Omega$. The semigroup law holds on words, hence everywhere. Positivity follows from $S(t)=S(t/2)^2$. Strong continuity at zero follows by expanding $\|[\tau_t F]-[F]\|^2$, then by contraction and density. It follows at every time. The centered span is dense in $\Omega^\perp$ since the bounded projection $Q$ maps a dense set onto a dense subset of its range.

For clarity one can construct the Hamiltonian from $S(1)$. Its kernel is zero since the positive roots $S(2^{-k})$ have the same kernel and converge strongly to the identity. The spectral calculus defines $H_{\rm OS}=-\log S(1)$, possibly unbounded, with $S(t)=e^{-tH_{\rm OS}}$ first at dyadic times by uniqueness of positive roots and then everywhere by strong continuity. The norm bound following (10) excludes spectrum in $[0,m_*)$ on $\Omega^\perp$. If the continuum test pairing is independently known to be OS with the time translations already constructed, (10) at **one common time** on all finite sums suffices by Theorem 1. This handles an exact mesh without any hypothesis on moving tests.

**S, correspondence.** #536:3357–3370 `MCOffDiagOSHyp` asks for sign squares one, zeroth order, translations, an $L^1$ bound on each separated shell for each order and label tuple, and positivity for every finite list and complex coefficients. Compact-by-compact bounds above need not supply its global shell constant. #536:3479ff,3661–3666 construct `mcOSData` and continuity. #72:41–52,373–434,454ff constructs the real semigroup. #114:505–513 `OSHasMassGap` includes the norm, diagonal and fixed-vector assertions. #144:437–440 rules out transfer mass at zero from continuity, and #151:260–279 uses $E=-\log x$ and the characteristic function at $-t$.

#781:122–170 `mcOffDiag_hasMassGap_of_cold_dyadic_rungFamily` takes **arbitrary** nonnegative $\beta_i$ cold at each dyadic base, $\ell>0,\ M>0,\ K\to\infty,\ K(i)\ge i$, signs squared one, one strict subsequence $\nu$, a specified $S_{\rm mix}$ with `MCOffDiagOSHyp`, and existence of one family $\phi,r,B$ obeying the stated laws and converging along $\nu$ for **every** order, label tuple and off-diagonal test. Its conclusion is **$\log(20/17)/\ell$** for that OS space. It uses #668:357–409, #625:2260–2313, #540:4683–4716 and #293:93–152. No running-coupling law is forced by the mesh theorem's name.

### 9.2 From this space to the physical theory

**O · Reconstruction and identification.** Require a common family of gauge-invariant local observables with the specified field renormalizations, all mixed products and adjoints. Require compatible Euclidean tensor covariance under rotations and reflections with the correct Wick phases, distributional regularity and growth sufficient for analytic continuation, permutation symmetry/locality, positive Hilbert reconstruction and tempered boundary values. A precise alternative to invoking a reconstruction theorem informally is to supply the following data, independently of any gap.

1. Mixed local Wightman distributions with positivity, locality and the spectral condition in the **closed forward cone** (the cone can also be deduced below), compatible with those Schwinger functions as tube boundary values and Wick restrictions. Require a cyclic, positive-metric vacuum representation $\mathcal K$, unit vacuum $\Omega_{\rm ph}$ and a unitary proper orthochronous Poincaré action with strongly continuous translations, covariant fields, and invariant vacuum. No uniqueness or clustering is required here. Check the products generate the claimed space.
2. A complex linear isometry $J:\mathcal K\to\mathcal H_{\rm OS}$ with $J\Omega_{\rm ph}=\Omega$ and

$$
 J U(t,\mathbf0)=e^{itH_{\rm OS}}J.
$$

Equivalently match all finite Gram and time entries on a dense physical family, with vacuum included and the corresponding OS vectors, then extend. For this last construction require intertwining on the dense vectors, or equality of real-time matrix elements for all times. In the latter case the orthogonal projection of $e^{itH_{\rm OS}}Jv$ onto the range is $JU(t)v$ and already has the full norm, proving intertwining. The direction **physical into OS** matters. A scalar subspace embedded into a larger physical theory would not suffice.
3. Require a nonzero centered physical vector. A surviving OS vector must be identified with one in $J\mathcal K$, or separately establish this witness. Also require the Yang–Mills field identification and physical normalizations. The Hamiltonian result does not specify the dynamics by itself.

**D · Proof of the physical conclusion.** By intertwining and uniqueness of the spectral resolution of a strongly continuous unitary group, the time spectral measures on $\mathcal K$ are those on its isometric image. Orthogonality to the vacuum is preserved. Thus $\ker H_{\rm phys}=\mathbb C\Omega_{\rm ph}$ and the orthogonal complement has only energies $\ge m_*$. Its joint translation spectrum is Lorentz invariant because the complement is invariant. A spacelike point can be boosted to negative energy, and a future null point to arbitrarily small positive energy. A future timelike point can be boosted to energy $\sqrt{p^2}$. The energy bound therefore forces precisely the stated positive mass-shell inclusion. The vacuum contributes only $p=0$. For a nonzero centered vector the finite positive spectral measure has positive mass in some bounded energy interval by countable exhaustion. Hence the infimum of positive spectral support is finite and at least $m_*$. No isolated eigenvalue, one-particle pole or sharp value is inferred. ∎

**S.** #575:3861–3865,4625–4630,4690–4694 gives phased Wick vectors, density in the complexified OS space and the shift. #536:612–617 `mcGNSState_dense` requires mixed Borchers positivity. #575:10501–10531 `exists_mcSystemGNS_isometry_to_OSHilbertC` takes the tensor system, time reflection, a Lorentz algebra action with identity and form law. It gives exactly the above isometry with `osRealTime D (-t)`. #536:1297–1325 `bochnerMomMeasure_cone_and_shell_of_osIsometry` takes continuity, the OS gap, Poincaré laws and that isometry. #693:4746–4761,4813–4820,4856–4857,4953 uses them, also checking density after rescaling. These are substantive conditional handoffs. Neither the field system nor the isometry follows from the word “density.”

## 10. Reflection at curvature rows and a smaller spectral test

**S.** The field actually contracted on one complete path is

$$
 \phi^+_\alpha(x,U)=\tfrac12\big(\phi_\alpha(x,U)+
                 \theta_\alpha\phi_\alpha(\rho x,\mathcal R U)\big).
$$

See #569:164–168, #669:282–338. Its laws include radius $i+1$ and bound $2a_i^{-p_\alpha}B_{\rm raw}(\alpha,i)$. #693:5452,5481–5537 invokes #668 on the **partners**, and 5607–5616 uses `hrefl_sc_asymp` when passing to a common extraction. #625:2762–2824 separately compares the sequences, restricts the gap estimate and transfers the OS facts. #2908:555ff,771–786,794ff proves reflection asymptotics off the curvature channels under its hypotheses. For every tuple with at least one such channel it asks for the mixed Schwinger difference of partner products and original products to tend to zero on each off-diagonal test. This is a product of slotwise projections. It cannot be replaced by the even part of a product. If a raw field has the wrong parity, its partner may vanish identically. See the earlier paper `SKYDIVE_REFLECTION_PARTNER_20261227_8289AA.md` §§1–5.

**D · Lemma 6, a spectral alternative if positivity is independently available.** Suppose the raw mixed limits have an independently justified positive time reconstruction with correct signs, translations, vacuum and a generating family of positive-time words. The following weaker *type of information* suffices to transfer the gap, without identifying all partner moments. For each generating word take its positive-time polynomial $F_i$. Let $L_i$ be the **desired** negative-time insertion with the signs, reversal and conjugation of the target. Put $G_i=\Theta L_i$, a positive-time insertion, so $\Theta G_i=L_i$. Require all of the following.

* The desired connected diagonal at every fixed lag in an unbounded physical mesh is the limit of $C_{P_i}(G_i,F_i;j_i)$. Use the correct means for both entries, with the same centering in the limit.
* These slabs have room and the cross and both diagonal errors in (6) tend to zero. Gauge invariance and the bounds are needed for both families.
* For this word alone, $\limsup_i C_{P_i}(F_i,F_i;0)$ and $\limsup_i C_{P_i}(G_i,G_i;0)$ are finite, using **actual link reflection**, independently of the later time lag.

Indeed (6) at zero bounds both centered vacuum norms by constants depending on the word. Then (5) and (6) at $j_i$ bound the desired limiting diagonal by a finite constant times $e^{-m_*t}$. Use the unbounded-time argument in §2. These two bounds need no limit, relative precision, or common constant over all labels. This does not prove OS positivity of the raw target or satisfy the literal premise of #2908. It is a separate route to its spectral part.

**A finite test for those bounds.** If the desired centered cross entry at zero stays bounded, it suffices to bound the actual reflected norm of $(F_i+G_i)/2$. In the ground representation,

$$
 \|v_F\|^2+\|v_G\|^2
   =4\|v_{(F+G)/2}\|^2-2\operatorname{Re}\langle v_G,v_F\rangle.
$$

Equation (6) transfers this calculation to fixed-width periodic tests with vanishing errors, including cutoff-dependent widths satisfying the same room and error requirements. For a **single insertion** the average here is exactly the slotwise partner if the cell convention and sign match. For a longer word the even terms with multiple odd slots remain. Testing only all-positive partner slots misses those terms. This supplies a concrete first test on a repeated-index curvature component and then on words containing it.

## 11. Nontriviality, necessity and failure tests

**D · A usable lower-bound target.** For one fixed normalized positive-time word require $V_i\to V>0$ jointly with its translated entries and continuity at zero. A stronger diagnostic with no coincident norm calculation is a bounded Gram diagonal $V_i\le B$ and a connected entry bounded below by $b>0$ at a fixed separated positive physical time $t$. On a converging subsequence (6) makes the same inequalities hold in the limit. For $v=Q[F]$ its spectral measure obeys

$$
 \mu_v([m_*,E])\ge b-B e^{-Et}
$$

for $E\ge m_*$, by splitting the Laplace integral. Taking $E$ large proves finite-energy survival with a quantitative weight, and $m_{\rm phys}\le t^{-1}\log(B/b)$ if this vector is physical. A one-word test can prove existence of *an* excitation, although it cannot exclude other lighter ones. Alternatively a uniform finite witness for the cutoff measures at bounded energy survives by a continuous cutoff in $E$ equal to one on that interval, provided the measures converge there.

A further necessary quantitative check follows from the proof. If $q_i=d_* A(\beta_i,N_i)>0$ is used and a common nonzero positive-time matrix element survives with $V_i\le B$, then

$$
 \limsup_i\frac{\log(1/q_i)}{a_iN_i}\le t^{-1}\log(B/b)
$$

on that sequence under the same vanishing-error assumptions. Otherwise take a subsequence beating this bound in (7), with $a_i j_i\to t$. Zero defects on infinitely many of those cutoffs would also contradict survival. In particular one cannot gain a physical mass by shrinking all cold witnesses to zero physical size. #2715:383–433 `massGap_of_frequent_small_defect` and `physical_size_floor` give a related conditional result for **outside-limit** data with a different bare coupling, $N\le\ell L^{K_j}$ frequently, bar $21/200$ and rate $\log 2/(64\cdot1024\ell)$. Its outside-limit premise is substantial.

**Physical spectral tightness.** For actual vacuum measures of finite mass converging in total norm squared, with converging rounded Laplace entries $C_i(t_i)$ and $C(t)\to C(0)$ as $t\downarrow0$,

$$
 (1-e^{-R t_i})\,\mu_i([R,\infty])\le C_i(0)-C_i(t_i),\qquad t_i=a_i\lfloor t/a_i\rfloor.
$$

Take $\limsup_i$ at fixed $t>0$, then $R\to\infty$, then $t\downarrow0$. This proves asymptotic tightness, including exclusion of weight escaping to infinite energy. Weak convergence to the reconstructed law now follows from subsequential compactness and uniqueness of Laplace transforms (push forward by $x=e^{-E}$ and use polynomial density). On bounded energy intervals moving $t_i$ causes no problem, and tails have just been controlled. Do not apply this estimate to signed energy differences without first treating the negative tail.

### A fourth cumulant can supply a surviving scalar packet (D · Lemma 7)

There is another way to get the witness in Theorem 5. Consider the **scalar** tests of #2718:504–526,531–537. Assume the eventual separated four-point lower bound $\delta_4>0$ there, the local uniform **function** bounds in §9.1 for that field through order six, and joint convergence on the required separated tests. Use the real scalar with the correct reflection and the positive time construction of §9.1, dropping its survival hypothesis. Then some single scalar packet has a strictly positive connected diagonal at a fixed strictly positive time. This lemma requires neither an axis asymptotic nor rotation covariance.

*Proof.* The original quadruple consists of compactly supported complex one-point tests with pairwise spacetime separation. Their time intervals may overlap. See `ClayMillenniumSpec4D.lean`:1105–1127,1129–1147,1172–1191. The order-four cumulant is multilinear and unchanged by constant shifts. Taking the common limit in its fifteen entries gives a number of modulus at least $\delta_4$. On the product of the four supports it is the integral of a bounded kernel against the product tests. Indeed each block of every partition has a bounded moment kernel there, and products over disjoint blocks use distinct variables. One may obtain the limit kernels by the local $L^1$ functional bounds of §9.1. No coincident products of distributions are used.

Take a finite nonnegative smooth partition of unity over the support times by intervals of length at most $h$. Expand each test by this partition. Discard quadruples in which two closed supporting intervals meet. Every discarded product is supported where some pair of times differs by at most $2h$. The sum of absolute integrals discarded is bounded by the kernel bound times the integral of the absolute product of the original tests on these strips, by nonnegativity and the partition identity. The latter tends to zero by dominated convergence. Choose $h$ making the loss less than $\delta_4/2$. If $D$ pieces remain, some piece has cumulant of modulus at least $d=\delta_4/(2D)$. The bounded-kernel condition matters here. A distribution supported at equal times could defeat this deletion.

Order this piece in time. Translate a plane in the first gap to zero. Center the four insertions by their limiting means and call them $X_1,\ldots,X_4$. Put $c_{jk}=\langle X_j X_k\rangle$ in the Euclidean moments, with no conjugation, and form the positive-time polynomial
$$
 G=X_2 X_3 X_4-c_{23}X_4-c_{24}X_3-c_{34}X_2 .
$$
For the positive-time $F=\Theta X_1$, the centered OS pairing of $F,G$ equals the fourth cumulant, by expansion. Complex single tests lie in the complex span by splitting into real and imaginary parts. The reflected norm $B_G=\|Q[G]\|^2$ is finite by the separated bounds through order six, and positivity forces $B_G>0$. Choose $s>0$ smaller than the distance from the first reflected support to the plane. Moving it toward the plane by $s$ defines a strictly positive-time packet $F_0$ with $\tau_s F_0=F$. Cauchy–Schwarz gives
$$
 \langle Q[F_0],S(2s)Q[F_0]\rangle
       =\|Q[F]\|^2\ge d^2/B_G>0 .
$$
The bound at the start of this section now applies with $t=2s$. The constant in the centered one-field packet is removed by $Q$. Membership of this vector in the physical image is still required. ∎

A product bound as in #2718:218–225 supplies the local separated bounds for orders two through six on growing tori. The canonical field is centered. The four-point lower bound itself remains an independent input. This argument relates it to a positive-energy witness and gives no proof of its value for Wilson fields.

### Explicit counterexamples

Each example can be given a distinguished unit vacuum by direct sum with the zero Hamiltonian unless stated otherwise.

1. **One observable, any finite sector.** On $\mathbb C^d\oplus L^2(0,1)$ use $H=2I\oplus M_E$, multiplication by $E$ on the last summand. All tests in the first sector have exact rate 2 for all times. The complement has spectrum down to zero with no invariant vector. Even strict decay at time one for every nonzero centered vector holds, with no uniform factor below one. For a single normalized vector mix weight $\varepsilon$ uniformly on $(0,1)$ with $1-\varepsilon$ at a sufficiently large energy. Its one-time diagonal can be arbitrarily small while its support touches zero.
2. **Every basis diagonal can mislead at a single time.** On a sum over $n\ge3$ of two-dimensional spaces let $S(1)$ have diagonal $1/2$ and both off-diagonals $1/2-1/n$. It is a positive injective contraction with eigenvalues $1/n,1-1/n$. With $H=-\log S(1)$ there is no gap. Each coordinate test passed the same diagonal bound. Their sums expose the slow modes.
3. **Vanishing physical rate and nonuniform prefactors.** Put $a_i=1/i,\ H_i=M_{E+1/i}$ on $L^2(0,1)$, $T_i=e^{-a_iH_i}$. Each excited norm is $e^{-1/i^2}<1$. Physical rates tend to zero and the limiting semigroup is multiplication by $e^{-tE}$. On $0\le n\le i^2$ any proposed $m>0$ can be fitted on unit vectors by a constant $e^{mi}$, subexponential in $n$ for each fixed $i$. This witnesses the difference between a finite fit and Theorem 1 or (9).
4. **A periodic trace cannot decay through its return.** Take $T=\operatorname{diag}(1,r)$, $0<r<1$, and let $A$ exchange the two basis vectors. Then $V(n)=r^n$ but $C_P(n)=(r^n+r^{P-n})/(1+r^P)$ and $C_P(P)=1$. A diagonal excited-state projector instead gives $r^P/(1+r^P)^2$ independent of lag, with zero centered vacuum diagonal.
5. **Noncommuting limits even at growing physical size.** On $L^2(0,1)$ take $H_{a,L}=M_{E+x/(1+x)}$ with $x=a^2 L$ and $T_{a,L}=e^{-aH_{a,L}}$. Space first at fixed $a$ gives gap 1, retained in the continuum. Along $L=\lceil a^{-3/2}\rceil$, $aL\to\infty$ but $x\to0$, giving gapless $M_E$. Taking $a\to0$ first at fixed $L$ also gives $M_E$. The example has no uniform estimate on the diagonal in question.
6. **Collapsing states, runaway energies and missing states.** For one level $H_i=1$, $f_i=i^{-1}e$ loses its entire centered norm. For $H_i=i,\ f_i=e$ the diagonal is 1 at zero and tends to zero at each $t>0$. Strong continuity fails if the vector is retained. Conversely adjoining an undetected zero mode to a perfectly convergent tested theory preserves its tested Gram matrices and destroys uniqueness. Appending the $M_E$ sector of example 1 destroys the gap. These are three different defects.
7. **A gap need not be a mass shell without covariance.** Take a translation character of energy 1 and spatial momentum $(2,0,0)$ on a line orthogonal to the vacuum. Time decay is $e^{-t}$ and $p^2=-3$. The missing hypothesis is Lorentz covariance of the joint spectral support.
8. **Wrong notion of positivity or of connectedness.** The exchange matrix is order preserving but has eigenvalue $-1$. Its antisymmetric vector does not have positive moments at all powers. Also an insertion equal to the identity has zero connected diagonal and unit uncentered diagonal. Neither gives an excitation.

**Scope checks.** The transfer implication is representation-general. For 4D U(1), $\mathbb Z_2$, $Q_8$, SO(3) or SU(5) it still requires the actual group-specific cold-size and field inputs. The finite groups also fail the connected simple Lie datum. There is no inheritance of the fundamental SU(2) schedule by quotient or change of group. In 5D SU(2) there are four transverse enlargements, so the three-step constant and the four-dimensional trajectory cannot simply be reused. For a free massless scalar a one-particle wave packet nonzero arbitrarily near zero momentum has positive spectral weight below every $m>0$, contradicting (9) with vanishing right side. No purely group-blind positivity argument here proves the cold trajectory.

## 12. Exact obligations at the end of the source path

**S.** The current SU(2) implication I traced is #2908:1326–1395 `su2_complete_of_cold_schedule_with_furtherMixing`, proof 1396–1479, tensor variant starting at 1486. The handoff `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/handoff_1227/6d48.md` lines 1–8,24–30,52–78,173ff updates `DOCS/STATUS_OF_THE_DEPENDENCY_CHAIN_2026-12-26.md` lines 15–27,46–51,64–69. The latter's discussion of the extra wired tower in #2769 does not by itself refute #2908.

**Binder order matters.** Choose $\ell>0,\ z_{\rm tr,0}\ne0,\ M>0,\ b,e$ with (8), $K(i)\ge i$, and the second premise below. Supply positive polynomially bounded $z_{\rm diag},z_{\rm off}$ with $z_{\rm off}\ge z_{\rm lo}>0$, $z_{\rm tr}\to z_{\rm tr,0}$, polynomially bounded row data and polynomial upper bounds on inverse loop factors. Give the rank decomposition of the nontag labels, sign $+1$ for words and loop monomials, auxiliary reflection law, four factors of polynomial `fourKindGrowth` with $\zeta_W>0$, and polynomially bounded absolute row sums of $X$ vanishing at four distinct indices. Choose natural $p_{\rm uv}$ equal to 4 for the pseudoscalar and stress $01$, with the specified common linear bound by loop dimension plus one. Give the three pair hypotheses. **Then** the theorem produces two families of 0/1 coefficients $c_w,c_l$. For every tower equal to the specified further mixing of the four-kind scalar tower using those coefficients, and admissible constants, **if** its remaining tests hold it returns the three `Nonempty` conclusions (grounded, complete and faithful SU(2)). The coefficient choice is not itself a witness for those tests. #2908:1409–1429,1468–1479 passes through #2631:527–558 with the reduced tower and annulus premises.

| Obligation | Exact location and content | Status here |
|---|---|---|
| Prescribed cold sizes | #1501:125–128, #2908:1327–1329. One $M,b,e$, all indices at the right couplings. | O. A single step or chosen finite horizon falls short. |
| Scalar continuum estimates | #2565:483–491 instantiates #2489:228–272 with `TwoPointStepsBeyondReach` and `StressExcessSmearedAxisSteps`. The latter package also needs the annulus conditional moment bound, every order $k\ge2$, eventual in the cutoff at each order, uniform for $1\le R,\ Ra\le\delta_{\rm uv}/16$, and the isotropic midpoint comparison. | O. The common subsequence, normalization and non-Gaussian excitation must be obtained from actual estimates. |
| Three pair comparisons | #2574:126–135 and #2908:1364–1374. For each of pseudo, stress and difference fields choose $t_j\to\infty,\ \sigma_j\to0$, errors $e_{jm}$. Eventually $16t_j^{36}\le{\rm side}_j,\ t_j^{300}\le\beta_j$. For infinitely many starts $j$, all later errors are nonnegative, every partial sum from $j$ is at most $\sigma_j$, and for every $m\ge j$ the increment is at most $e_{jm}\lvert S_m\rvert$ on the indicated annulus of cell gaps at $a_j$. Last two pairs restrict to $15\lVert n\rVert^2\le16 n_0^2$. | O. Separate frequent-start assertions, not a presumption of a common good start. The proof derives the relevant floors from these. |
| Tower estimates | #2314:766–794, #2908:1380–1385,1476–1477. Positive $c_{\rm weib}(\alpha),r_{\rm UV},\gamma_{\rm lf}$, nonnegative $C_v,D$. Every positive order, tuple and $0<\delta\le r_{\rm UV}$ has an exceptional-set constant. Eventually for all separated sites there is a good set with joint excess variance $\ge-n C_v$ at every stated radius, signed tilt and interpolation, joint exponential moment $\le D^n$ there, and exponentially small complement. | O on the selected single tower. Fixed-order single-site estimates do not imply it. |
| Reflections and rotations | #2908:771–786,1386–1388 and #2769:160ff `RotationConjunctAtRanksHyp`. Slotwise comparisons for curvature tuples and the mixed tensor transformation for every proper Euclidean rotation. | O. Lattice permutations do not generate continuous rotations by themselves. §10 gives only a conditional alternative for the spectral part. |
| Ward, charge, expansion | #2571:403ff,658ff, #2769:200ff and #2908:1389–1392. Use the actual scheduled fields and the indicated limiting comparisons. | O. Charge and expansion quantify over limits satisfying additional antecedents, including the **scalar** OS gap at #2769:226–227 and #2571:684–685. They do not prove that antecedent. |
| Physical space and spectral identification | #536:1297–1325, #575:10501–10531, #693:4746–4761,4813–4820. | S, conditional. Prove the limit and system hypotheses first. The same gap cannot be borrowed from the completed object as an input to prove itself. |

**Two different forms of the scalar premise.** #2460:610–623 requires a monotone $t_j\to\infty$, eventually $(8t_j)^{300}\le\beta_j$, $\sigma_j\to0$ and, for **every sufficiently large** start $j$, nonnegative errors for $m\ge j$ with all partial sums at most $\sigma_j$. The relative increment bound is for every $m\ge j$ and every pair with $t_j\le\|\mathrm{cellGap}_{a_j}\|_\infty<8t_j$ outside `PairInReach` at $m+1$. #2565:322–343 requires its own $t_j\to\infty$, eventually $t_j^{1500}\le\beta_j$, and **infinitely many** starts with the error budget, positive factors and all six carry tests at every later step. Four compare pairs at the axis symbols $t_j-1,2t_j-1$, two compare the stress pair and third cumulant up to the common factor. This is what #2908:1329–1330 requests through #2565:483–491 and #2489:228–272. The alternative #2718:531–537,559–574 takes a product bound, axis law and separated cumulant floor to a limit-estimate package. A four-point floor by itself does not supply the steps of #2908.

**P, last four-point handoff.** `H/handoff_1227/c917.md` at `8b1b1aa248` (H as in Appendix A), lines 5–20,22–38,110–135, distinguishes the entered #2909 linear form from the scratch repair argument. It reports open estimates on rough-field probabilities above a level, influence through clean collars, energy comparison and stability of the recursion. It identifies the four-point floor in #2718 as a target. Lemma 7 explains what that floor could give if obtained.

**Scalar order of proof.** #461:237–252 `rescaled_cube_meshContraction_of_cold` uses positive spacings tending to zero, physical side tending to infinity, positive $\beta_i$, positive cold $N_i$, side $2\cdot2^{K_i}N_i$, $a_iN_i\le\ell$, exact mesh divisibility and $(17/20)^{2^{K_i}}|Z_i|^p\to0$ for every natural $p$ for its field multiplier $Z_i$. Use #293:191ff with convergence and OS data and positive mesh. The scalar gap can thus precede the charge and expansion applications. For the **full** sector use the mixed estimates of §§1.4,9. A nonzero scalar sector alone cannot yield the full claim.

**Actual target.** [Jaffe and Witten, *Quantum Yang–Mills Theory*, pp. 5–7](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) asks for a nontrivial four-dimensional quantum Yang–Mills theory for each compact simple gauge group, with an axiomatic construction and positive gap, and finite physical mass. The project's representation of the target requires its own adequacy check. #117:71–84 specifies the group datum. #391:1562–1588 asks, at the group level, for some admissible datum per qualifying group and separately defines a stronger all-data statement. SU(2) alone does not address this quantifier.

`ClayMillenniumSpec4D.lean`:1019–1024,1412–1464,1476–1577,1582–1600 includes lattice origin, spacetime growth, locality, analytic continuation and spectral conditions, positive connected reflected variance, a nonzero perpendicular state and a separated nonzero fourth Ursell cumulant. #391:927–964,1092–1108,1172–1176,1195–1249,1294–1327,1343–1525,1532–1548 adds the full covariant system with equivariant core inclusion, mixed density, a gap $0<\Delta_{\rm full}\le\Delta_{\rm core}$, excited channels, two-sided loop normalization and unbounded independent families, short-distance asymptotic freedom, stress tensor, charge, OPE and holomorphy. #391:1259–1268 derives vacuum uniqueness and mean clustering *from* that full system. #1503:215–216,256–259 `finite_positive_mass` starts with a complete theory and identifies the least positive energy in support. These are not independent existence proofs.

**A normalization check for density claims.** #391:353–358,511–516,1001–1010,1054–1065,2739–2744 warrants the concern in the interval handoff, lines 184–188, and `H/proofplan_1219/sw/sign_1226/ROWS_OF_WORDS_AND_LOOPS.md`, lines 6–12. The formula for the row of $w$ contains $M_w+\sum c_v M_v$. A list beginning with $(-1,w)$ cancels the designated term even with the word-length bound. The analogous loop list does so as well. Multiplying by a positive scalar does not restore that term. This is a statement about the pin in isolation. It gives no countermodel to all the other axioms. To infer generation from bare loops one must prove the required spans agree in the relevant topology, for example by recovering each required bare combination in reflected norm from the renormalized span. Density of the abstract OS word classes in their own completion does not establish this identification.

### Next mathematical tests

1. **O, upstream.** Prove the following signed interval estimate of #1501:44–51,131–155,199–208 `cold_iff_signed_intervals`. Find $M>0,\ b\ge2c,\ \rho_i\to0$ such that eventually for **each** $i$ there exist $0\le l_i<u_i$ within $\rho_i$ of the center in (8) with $e_i=0$, and $r_i\in\mathbb R$, satisfying

$$
 \int_{l_i}^{u_i} e^{-r_i t}
 \left[46Z(2N_i;(2N_i)^3)-45Z(N_i;(2N_i)^3)^2\right]\,dt\ge0,
$$

where the coupling inside both partitions is $t$. The same side and endpoints must work throughout each integral. By continuity some point has $A\le\log(46/45)\le1/45$. The source converts these near hits into an actual cold schedule, permitting a shifted start and enlarged base. Check the other hypotheses again on that sequence. Alternatively #2716:554–561 needs escape of the first crossings **and** an eventual common `stepBound`. Neither finite-window arithmetic nor the rate improvement proves these.
2. **O, field side.** For one fixed sign-correct two-point packet with separated supports, bound the centered diagonal at zero in a compact interval and prove a strictly positive lower bound at a fixed positive physical time in the same units. For a repeated-index curvature row also bound the one-insertion average of §10. An estimate for each fixed order and separated test region as in §9.1 would extend this to simultaneous time reconstruction. The packet floor would give §11's explicit finite energy band. Charge, rotation and local field identification remain distinct tasks.
3. **D, finite part available now.** The actual transfer, (4)–(7), and §6 settle the estimate needed for the all-time argument at fixed cutoff from a single cold box, even between powers of two. No need to extract a vacuum exponential by extrapolating a finite torus plot. A future formalization can start with `et_transverse` at $t=b=L$, the inequality $2R_L\le(e^{D_S(L)}-1)(1+R_L^2)$ and the three rational bounds in §4.3. These have no ultraviolet or continuum premises.

## Appendix A. Compile and evidence ledger

**R.** This was a paper-only audit. No Lean or Lake process, gate, numerical program, or build was run for this note. No new probe or axiom certificate is claimed. The package file `LEAN/aperanton/lean-toolchain` pins Lean 4.35.0. Let `H` denote `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/`. These are stored outcomes, not a fresh byte-for-byte replay.

| Root | Record under H | Module and import check | Stored probe answers |
|---|---|---|---|
| 2850 | `build_set1224sm.verdict.txt` | Module build success. Earlier 2847-line import sample in this record. | 76 standard-only |
| 2877 | `build_set1224sq.verdict.txt` | Module build success, 2877-line import check successful | 21 standard-only, 7 axiom-free |
| 2882 | `build_set1224ss.verdict.txt` | Module build success, 2882-line import check successful | 49 standard-only |
| 2908 | `build_set1224kb.verdict.txt` and `rootcheck.set1224kb.out` | Module build success at parent `a70d150717`. The verdict explicitly distinguishes **no aggregate rebuild** from successful separate elaboration of the 2908-line import file. | 24 standard-only, 9 axiom-free |
| 2909 | `build_set1224rp.verdict.txt` and `rootcheck.set1224rp.out` | Module build success at parent `23bedc242f`, separate elaboration of the 2909-line import file, no aggregate rebuild | 20 standard-only per verdict |

For #524,664,665,667,668,781,1265,2404,2715,2850,2851,2877,2882,2908 I also inspected stored output in `LEAN/aperanton/Probes/<module>/Axioms_<module>.out`. The files end in `LEAN_RC=0` and the listed axiom dependencies I checked stay within `propext`, `Classical.choice` and `Quot.sound`. A probe certifies neither the truth of a premise nor the currency of an artifact. For the older #89,474,536 I saw built `.olean` and Lake `.trace` files with info/trace entries, without the same per-module probe in that location. The transitive `SwapDefectEnlargement.lean` has a built object. Appendix B lists the direct source anchors. I did not certify all declarations in the import graph.

**R/P · Important limit on compile claims.** The [interval handoff, lines 163–166](../DOCS/HANDOFF_2026-12-27_COLD_INTERVAL_AND_SECOND_RUNG_OF_SU2.md#L163) reports kernel rereading of stored declarations after the stress-row change `f05d7b10ad`. I checked its [pending source list](../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/sign_1226/runs/text_check.open.txt) at `0d99349b3b`, dated 03:15 in the header. Among the sources cited here, lines 4–6,24,28,42,44 flag #693,659,669,781,2769,2571,2574 as naming the changed row and awaiting recompilation. Lines 53,92,111–112,121,137,147 also list #2718,2631,2489,1235,2314,2433,1503 without that flag. In particular #781 has historical probe success and a pending text check. A later successful import can reuse stored objects. I do not infer a fresh source rebuild for this chain.

**Freshness.** The original import pin had 2908 lines. At `c625169c71694d574ad71250706115c1aab57d17` the list had 2909. The only tracked Lean differences under the module directory and import file were the added #2909 (`56dccac311`) and the import file. #2909:24–30,630ff concerns a coarse linear form and a cluster Hessian under chart and field hypotheses. It does not change (8) or discharge #2908. The same import count and source differences held at `8b1b1aa24884227f7116f6ed02189c6e4dfcfe85` and `0d99349b3b358787088b90dd3f83a8395bf36faf`. The later papers are marked above. Unregistered drafts were not treated as roots. In `EXPORT/ym4d_mass_gap.iii.cert`:7–8 the stored status reads `CLAY_COMPLETE_4D_SLOT=STAND-IN-REFUSED` and `CLAY_STATEMENT_4D=OPEN`. I found no declaration under the unconditional names checked by `STDLIB/scripts/clay_complete_ym_gate.sh`:503–506. A gate's success string in its script is not an observed result. The substantive test is the hypotheses of the actual declarations.

## Appendix B. Source locator

The number links to the import line. The filename links to the source relative to this note. For the underlying trace comparison also see [SwapDefectEnlargement.lean, transverse step](../LEAN/aperanton/Aperanton/SwapDefectEnlargement.lean#L711) and for the core target see [ClayMillenniumSpec4D.lean, grounded theory](../LEAN/aperanton/Aperanton/ClayMillenniumSpec4D.lean#L1582).

| Root | File in `LEAN/aperanton/Aperanton/` |
|---:|---|
| [72](../LEAN/aperanton/Aperanton.lean#L72) | [OSWightmanHilbert.lean](../LEAN/aperanton/Aperanton/OSWightmanHilbert.lean) |
| [89](../LEAN/aperanton/Aperanton.lean#L89) | [LatticeGaugeModel4D.lean](../LEAN/aperanton/Aperanton/LatticeGaugeModel4D.lean) |
| [114](../LEAN/aperanton/Aperanton.lean#L114) | [W4RetypedWeld.lean](../LEAN/aperanton/Aperanton/W4RetypedWeld.lean) |
| [117](../LEAN/aperanton/Aperanton.lean#L117) | [ClayYangMillsDefs.lean](../LEAN/aperanton/Aperanton/ClayYangMillsDefs.lean) |
| [132](../LEAN/aperanton/Aperanton.lean#L132) | [OffDiagOSDatum4D.lean](../LEAN/aperanton/Aperanton/OffDiagOSDatum4D.lean) |
| [138](../LEAN/aperanton/Aperanton.lean#L138) | [SwapDefectTraceRung4D.lean](../LEAN/aperanton/Aperanton/SwapDefectTraceRung4D.lean) |
| [144](../LEAN/aperanton/Aperanton.lean#L144) | [OSEnergyMeasure4D.lean](../LEAN/aperanton/Aperanton/OSEnergyMeasure4D.lean) |
| [151](../LEAN/aperanton/Aperanton.lean#L151) | [OSEnergyRealTime4D.lean](../LEAN/aperanton/Aperanton/OSEnergyRealTime4D.lean) |
| [293](../LEAN/aperanton/Aperanton.lean#L293) | [OffDiagGapMeshLimit4D.lean](../LEAN/aperanton/Aperanton/OffDiagGapMeshLimit4D.lean) |
| [347](../LEAN/aperanton/Aperanton.lean#L347) | [ColdCubeVarianceRate4D.lean](../LEAN/aperanton/Aperanton/ColdCubeVarianceRate4D.lean) |
| [391](../LEAN/aperanton/Aperanton.lean#L391) | [ClayCompleteJaffeWittenTarget4D.lean](../LEAN/aperanton/Aperanton/ClayCompleteJaffeWittenTarget4D.lean) |
| [461](../LEAN/aperanton/Aperanton.lean#L461) | [RescaledScheduleGroundedBridge4D.lean](../LEAN/aperanton/Aperanton/RescaledScheduleGroundedBridge4D.lean) |
| [471](../LEAN/aperanton/Aperanton.lean#L471) | [TwoLoopRescaledSchedule4D.lean](../LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean) |
| [474](../LEAN/aperanton/Aperanton.lean#L474) | [SimplyConnectedHeatKernelBridge4D.lean](../LEAN/aperanton/Aperanton/SimplyConnectedHeatKernelBridge4D.lean) |
| [492](../LEAN/aperanton/Aperanton.lean#L492) | [GroundedYangMillsSimplyConnected4D.lean](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean) |
| [524](../LEAN/aperanton/Aperanton.lean#L524) | [WilsonExcitedTrace4D.lean](../LEAN/aperanton/Aperanton/WilsonExcitedTrace4D.lean) |
| [536](../LEAN/aperanton/Aperanton.lean#L536) | [MultiChannelOSReconstruction4D.lean](../LEAN/aperanton/Aperanton/MultiChannelOSReconstruction4D.lean) |
| [540](../LEAN/aperanton/Aperanton.lean#L540) | [MultiChannelContinuumDischarges4D.lean](../LEAN/aperanton/Aperanton/MultiChannelContinuumDischarges4D.lean) |
| [569](../LEAN/aperanton/Aperanton.lean#L569) | [MultiChannelLatticeUVAndCover4D.lean](../LEAN/aperanton/Aperanton/MultiChannelLatticeUVAndCover4D.lean) |
| [575](../LEAN/aperanton/Aperanton.lean#L575) | [MultiChannelGlaserBoostAndOPE4D.lean](../LEAN/aperanton/Aperanton/MultiChannelGlaserBoostAndOPE4D.lean) |
| [625](../LEAN/aperanton/Aperanton.lean#L625) | [SubExpMGFFourLayerMasterWeld4D.lean](../LEAN/aperanton/Aperanton/SubExpMGFFourLayerMasterWeld4D.lean) |
| [659](../LEAN/aperanton/Aperanton.lean#L659) | [IdentityCoverLayer3BBridgeDischarge4D.lean](../LEAN/aperanton/Aperanton/IdentityCoverLayer3BBridgeDischarge4D.lean) |
| [662](../LEAN/aperanton/Aperanton.lean#L662) | [SlabTwoSliceReduction4D.lean](../LEAN/aperanton/Aperanton/SlabTwoSliceReduction4D.lean) |
| [663](../LEAN/aperanton/Aperanton.lean#L663) | [TwoSliceVarianceCluster4D.lean](../LEAN/aperanton/Aperanton/TwoSliceVarianceCluster4D.lean) |
| [664](../LEAN/aperanton/Aperanton.lean#L664) | [TwoSliceUniformDensity4D.lean](../LEAN/aperanton/Aperanton/TwoSliceUniformDensity4D.lean) |
| [665](../LEAN/aperanton/Aperanton.lean#L665) | [ColdCubeWindowCluster4D.lean](../LEAN/aperanton/Aperanton/ColdCubeWindowCluster4D.lean) |
| [666](../LEAN/aperanton/Aperanton.lean#L666) | [MultiChannelLatticeChainForm4D.lean](../LEAN/aperanton/Aperanton/MultiChannelLatticeChainForm4D.lean) |
| [667](../LEAN/aperanton/Aperanton.lean#L667) | [MultiChannelChainWindow4D.lean](../LEAN/aperanton/Aperanton/MultiChannelChainWindow4D.lean) |
| [668](../LEAN/aperanton/Aperanton.lean#L668) | [MultiChannelMeshContraction4D.lean](../LEAN/aperanton/Aperanton/MultiChannelMeshContraction4D.lean) |
| [669](../LEAN/aperanton/Aperanton.lean#L669) | [IdentityCoverClusterDischarge4D.lean](../LEAN/aperanton/Aperanton/IdentityCoverClusterDischarge4D.lean) |
| [693](../LEAN/aperanton/Aperanton.lean#L693) | [IdentityCoverSpecSO4AndReflDischarge4D.lean](../LEAN/aperanton/Aperanton/IdentityCoverSpecSO4AndReflDischarge4D.lean) |
| [781](../LEAN/aperanton/Aperanton.lean#L781) | [MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean) |
| [800](../LEAN/aperanton/Aperanton.lean#L800) | [ColdGainOneTargetWeakCoupling4D.lean](../LEAN/aperanton/Aperanton/ColdGainOneTargetWeakCoupling4D.lean) |
| [1235](../LEAN/aperanton/Aperanton.lean#L1235) | [FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D.lean](../LEAN/aperanton/Aperanton/FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D.lean) |
| [1265](../LEAN/aperanton/Aperanton.lean#L1265) | [OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D.lean](../LEAN/aperanton/Aperanton/OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D.lean) |
| [1501](../LEAN/aperanton/Aperanton.lean#L1501) | [SignedWilsonIntervals4D.lean](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean) |
| [1503](../LEAN/aperanton/Aperanton.lean#L1503) | [FullEnergySpectrum4D.lean](../LEAN/aperanton/Aperanton/FullEnergySpectrum4D.lean) |
| [1973](../LEAN/aperanton/Aperanton.lean#L1973) | [FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D.lean](../LEAN/aperanton/Aperanton/FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D.lean) |
| [2242](../LEAN/aperanton/Aperanton.lean#L2242) | [SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D.lean](../LEAN/aperanton/Aperanton/SecondRungOfSU2FromTheDoublyCentredLayerOnAnIntervalOfCouplings4D.lean) |
| [2314](../LEAN/aperanton/Aperanton.lean#L2314) | [SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean](../LEAN/aperanton/Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean) |
| [2404](../LEAN/aperanton/Aperanton.lean#L2404) | [FirstRungOfSU2FromOneTenthByTheDensitiesOfTheSpinsAtALinkOfTheTwoSeas4D.lean](../LEAN/aperanton/Aperanton/FirstRungOfSU2FromOneTenthByTheDensitiesOfTheSpinsAtALinkOfTheTwoSeas4D.lean) |
| [2433](../LEAN/aperanton/Aperanton.lean#L2433) | [EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D.lean](../LEAN/aperanton/Aperanton/EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D.lean) |
| [2460](../LEAN/aperanton/Aperanton.lean#L2460) | [CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D.lean](../LEAN/aperanton/Aperanton/CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D.lean) |
| [2489](../LEAN/aperanton/Aperanton.lean#L2489) | [EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D.lean](../LEAN/aperanton/Aperanton/EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D.lean) |
| [2565](../LEAN/aperanton/Aperanton.lean#L2565) | [CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D.lean](../LEAN/aperanton/Aperanton/CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D.lean) |
| [2571](../LEAN/aperanton/Aperanton.lean#L2571) | [FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean](../LEAN/aperanton/Aperanton/FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean) |
| [2574](../LEAN/aperanton/Aperanton.lean#L2574) | [CarriesOfTheThreeTowerPairsOfSU2FromStepsAtInfinitelyManyLevels4D.lean](../LEAN/aperanton/Aperanton/CarriesOfTheThreeTowerPairsOfSU2FromStepsAtInfinitelyManyLevels4D.lean) |
| [2631](../LEAN/aperanton/Aperanton.lean#L2631) | [EndTheoremWithTheTowerHypothesisAtTheReducedSurfaceOfTheSpectralLine4D.lean](../LEAN/aperanton/Aperanton/EndTheoremWithTheTowerHypothesisAtTheReducedSurfaceOfTheSpectralLine4D.lean) |
| [2715](../LEAN/aperanton/Aperanton.lean#L2715) | [OneTimeWilsonContractionAndThePhysicalSizeOfColdBoxes4D.lean](../LEAN/aperanton/Aperanton/OneTimeWilsonContractionAndThePhysicalSizeOfColdBoxes4D.lean) |
| [2716](../LEAN/aperanton/Aperanton.lean#L2716) | [OrbitsOfTheTwoLoopStepStayColdAndTheFloorThatExcludesAStallOfTheFirstCrossings4D.lean](../LEAN/aperanton/Aperanton/OrbitsOfTheTwoLoopStepStayColdAndTheFloorThatExcludesAStallOfTheFirstCrossings4D.lean) |
| [2718](../LEAN/aperanton/Aperanton.lean#L2718) | [EndTheoremFromThreeStatementsOnTheCorrelatorsOfTheCubeField4D.lean](../LEAN/aperanton/Aperanton/EndTheoremFromThreeStatementsOnTheCorrelatorsOfTheCubeField4D.lean) |
| [2769](../LEAN/aperanton/Aperanton.lean#L2769) | [EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean](../LEAN/aperanton/Aperanton/EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean) |
| [2850](../LEAN/aperanton/Aperanton.lean#L2850) | [MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean) |
| [2851](../LEAN/aperanton/Aperanton.lean#L2851) | [SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean) |
| [2877](../LEAN/aperanton/Aperanton.lean#L2877) | [SecondRungOfSU2WithTheCyclesOfTheLengthsSixAndEightPaid4D.lean](../LEAN/aperanton/Aperanton/SecondRungOfSU2WithTheCyclesOfTheLengthsSixAndEightPaid4D.lean) |
| [2878](../LEAN/aperanton/Aperanton.lean#L2878) | [SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean](../LEAN/aperanton/Aperanton/SignedMoveOfALevelUnderTheMirrorsAndTheOneBoxCriterion4D.lean) |
| [2882](../LEAN/aperanton/Aperanton.lean#L2882) | [EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean) |
| [2908](../LEAN/aperanton/Aperanton.lean#L2908) | [EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean) |
| [2909](../LEAN/aperanton/Aperanton.lean#L2909) | [TheLinearFormOfACoarseFieldOnAClusterIsTheSecondDerivativeAtItsLift4D.lean](../LEAN/aperanton/Aperanton/TheLinearFormOfACoarseFieldOnAClusterIsTheSecondDerivativeAtItsLift4D.lean) |
