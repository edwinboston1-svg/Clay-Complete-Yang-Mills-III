# III · Two marginal estimates for the form recursion

**27 December 2026 · Paper proofs and a proposed Lean companion**

The unrestricted request fails on the actual tower. In the allowed interval $[1/2,2]$, at depth one and side two, the curl number at last coefficient $b$ is $2b/(8+b)$. In particular it is $2/17$ at $b=1/2$. There is also a separate constant-field issue in `LevelBounds.form`.

The positive results below are as follows.

* A uniform large-side floor and a bound on the second tower number, independent of depth.
* A two-number induction for the actual stapled linearization, including a summable finite-side leakage bound. The nonlinear Schur correction can be kept out of the accumulated noise budget.
* A physical SU(2) result at all levels of a finite Wilson ladder, with a priced range that permits growing boxes and depths. It pays for the anisotropy input at every level on sufficiently large base boxes without a flux estimate. Its volume dependence limits its application.
* A criterion for the exact form member of `LevelBounds` and a chart estimate that allows a small negative constant sector. The other local estimates and the large-volume comparison needed for an unrestricted induction are identified separately.

## 1. Sources, orientation and normalization

I compared [2883](https://github.com/edwinboston1-svg/III/commit/5f77377e3650a16a3e8191ac1665052fbb5ed5d5) and [2892](https://github.com/edwinboston1-svg/III/commit/b62fc93cd5af93379e63d6143e03692a8a65a197) to [main at 23bedc24](https://github.com/edwinboston1-svg/III/tree/23bedc242fa9d0d4daf08215fe3c60ed16716cd3/LEAN/aperanton). The two module bodies are identical at those revisions. Use the [numbered imports](https://github.com/edwinboston1-svg/III/blob/23bedc242fa9d0d4daf08215fe3c60ed16716cd3/LEAN/aperanton/Aperanton.lean) to locate the following results. Numbers in the first column are import lines. All uses of imported estimates below are as stated in source.

| Root | Source result used |
|---|---|
|2724, 2727, 2729|`second_difference_ge`, `step_modulus_arith`, `LevelBounds`, `exists_levelBounds_wilson`|
|2762, 2777, 2782|`level_eq_chain`, `rightDers_congr_group`, `abs_gaugeNullForm_sub_twoInvariants_le_of_sum_zero`, `irrKer_bounds`, `sum_weighted_row_le`|
|2786, 2793, 2799, 2805|`tower_ge_curl`, `abs_towerKernel_le_pairPow` (via 2835), `towerChainMat_ge`, `exists_kernelLog_bounds`, `su2_mixPath_joinedOnCube`, `exists_treeLift`|
|2833–2835, 2855|`TreeBounds`, `symNullKernel_towerKernel`, `boundTwo_of_form_and_three`, `rightDers_one_eq_matForm`|
|2871, 2873|`abs_margAniso_le_of_flip`, `sqrt_linkNormSq_kerCur_le`, `symNullKernel_unitKer`, `su2_marginals_of_joined`|
|2879, 2881, 2883, 2892|`RegionStep`, `secondRest`, `exists_form_step` (1015–1042), `abs_kerForm_gaugedTails_le` (236), `exists_form_recursion` (443–461), `exists_ladder_form_recursion` (581–605)|
|2906|`chainCost_ge`, `near_or_cost`, `chainCost_le_near`, `wilson_eq`, `regionFar_le_rough_add`, `wilson_regionFar_le`|

Let $k$ increase towards the fine lattice, $J=r-k$, $M=2^k M_c$, $L=2^m$, and $V=M^4$. Use unnormalized lattice sums, periodic links based at their initial sites, and
$$
 p_{ij}=(1+d_\infty(i.1,j.1))^{-20},\qquad
 \|D\|_*=\max |D_{ij}|/p_{ij}.
$$
Write $C,A$ for `margCurl` and `margAniso`. For $k_{\mu\nu}(z)=D_{(0,\mu),(z,\nu)}$ and the repository's centred representative $[z]$,
$$
 S_{\mu\nu}^{ab}=-\tfrac12\sum_z k_{\mu\nu}(z)[z_a][z_b],\qquad
 C=S_{00}^{11}+4S_{01}^{12},\qquad A=2S_{01}^{12}.
$$
The coefficient of `anisoPair` in the form is $-A$. For a symmetric null kernel the source gives $|C|\le320\|D\|_*$ and $|A|\le128\|D\|_*$ on cubes of side at least two. The power row and column sums are at most 128.

Fix **one** $\beta>0$ and a sequence $b_j\in[a_-,a_+]$, $a_->0$. The physical sharpness at block $j<r$ is $a_j=\beta b_{r-1-j}$. Thus the first block above the coarse level $k$ uses $b_{J-1}$. Put
$$
 Q_k=\mathrm{towerKernel}(b,J,M),\quad
 K_k(i,j)=\partial^R_{i,T}\partial^R_{j,T}F_k(1),\quad
 D_k=K_k/\beta-Q_k,\quad P=\mathrm{towerPow}(a_-,a_+).
$$
Here $F_k$ is minus the log of the physical level weight, with the smooth matrix extension at share one of `mixPath`. $T$ has Frobenius norm one. All scalar Hessians use this normalization. In SU(2) `su2Axis` is half the diagonal quaternion direction and its squared norm is $1/2$. Hence $K=2\,\mathrm{unitKer}(F,\mathrm{su2Axis})$. Indeed the bilinear form on each pair of Lie algebras is invariant under simultaneous conjugation, so it is a multiple of the Frobenius product by `rightDers_links_one`. Expanding over links gives `rightDers_one_eq_matForm`. In particular specializing 2883 to two copies of $T$ costs no additional factor. The order is $(\ell_2,\ell_1)$ and $(w_2,w_1)$.

**Physical symmetry.** The Wilson plaquette sum is gauge, translation and coordinate permutation invariant. Each of the 192 paths consists of a connector to a face offset, two straight links, and the reversed translated connector. Under a gauge transformation the intermediate matrices cancel. Translations lift by doubling and permutations biject the offsets and the connector orders. The Haar normalizer transforms by the same endpoint changes of variables. Integrating proves all three symmetries inductively. Equivalently use `su2_mixPath_joinedOnCube` and `su2_towerLevelWeight_onCube` with $n=J$. Constant conjugation kills the first derivative at 1 since the Lie algebra is perfect. The commutator of the right derivatives then contributes zero. Differentiating the gauge identity against a second direction kills gradients, since the derivative of the gauge vector is paired with that zero first derivative. Differentiating translations and permutations gives the kernel identities, hence both moment identities by reindexing. This is exactly `symNullKernel_unitKer`. The classical tower has the same symmetries by 2834. Thus $D$ is symmetric null. At depth zero $K=\beta Q$ by twice differentiating the plaquette deficit $\|1-U_p\|_F^2/2$.

The signed identity in `JoinedOnCube` is at share **zero**. Even there the reflection estimate is $131072\,\eta/M^{12}$ owing to antipodes. The joining theorem needs the uniform field derivative, level hypotheses and divisibility of the side. The argument below needs none of those extra joining assumptions.

## 2. A physical counterexample to the proposed floor

At $M=2$ Fourier frequencies are indexed by subsets $I$ of axes, with phases $-1$ on $I$. Write $H_I$ for the tower symbol. It is real, symmetric, and $0\le H_I\le bI_4$ by the Schur variational definition with the fine field set to zero. $H_\varnothing=0$ because a constant lifts to half the constant. The gradient at frequency $\{1\}$ kills column 1. Since the nonzero centred coordinate on a two-cycle is always the same sign, its square is its indicator, and the mixed product is the product of the indicators. Fourier inversion gives
$$
 d=(H_{\{1\}})_{00},\quad u=(H_{\{2\}})_{01},\quad v=(H_{\{1,2\}})_{01},
 \qquad C=d/4+(u-v)/2,\quad A=(u-v)/4 .
$$
The operator $H_I-bI_4/2$ has norm at most $b/2$. Thus $C\le3b/4$, already a strict counterexample at $b=1/2$.

Here is the exact one-step calculation. Let $g_\mu=-2\,1_{\mu\in I}$, $\Pi$ the orthogonal projection off $g$, and take the 16 aliases $z_\mu=\pm i$ on $I$, $\pm1$ elsewhere. For each $\mu$ average the following row over $\eta_\mu=0$ and all 24 orders $\sigma$:
$$
 B_\mu(z)=(1+z_\mu)z^\eta e_\mu^*
 +(1-z_\mu^2)\sum_{j:\eta_{\sigma_j}=1}
 \left(\prod_{l<j} z_{\sigma_l}^{\eta_{\sigma_l}}\right)e_{\sigma_j}^* .
$$
The displayed row is the contribution before averaging. It sends $z-1$ to $g_\mu$. Consequently longitudinal discrepancies cost zero after minimizing over fine gradients. The fine transverse curl symbol is $|z-1|^2 I$ on its range. In unitary Fourier coordinates the downsampling factor is $1/4$. Eliminating the aliases in the quadratic minimum gives
$$
 H_I=(b^{-1}I+G_I)^{-1}\Pi,\qquad
 G_I=\Pi\sum_z B(z)B(z)^*/(16|z-1|^2)\,\Pi .
$$
Indeed minimizing $\sum\lambda_z|x_z|^2+b|y-\sum B_z x_z/4|^2$ transversely gives $x_z=B_z^*h/(4\lambda_z)$ for $h$ equal to $b$ times the residual. The projected adjoint is already transverse. Substitution gives the formula.

For a single active axis the other rows are diagonal and give $G=\Pi/8$ (only aliases with every inactive phase $+1$ survive, with two active choices). For $I=\{1,2\}$ axis interchange decouples the antisymmetric line from 0 and 3, and the symmetric active line is projected away. Hence $u=v=0$ and $d=8b/(8+b)$. The accompanying `binary.py` sums all paths and aliases in exact arithmetic. The failure extends to the entire interval $[1/2,2]$ for one step. This does not contradict `tower_ge_curl`, whose `curlFloor` is a different quantity.

## 3. Transport of both moments on large boxes

Here is a way to avoid an independent anisotropy conjecture at each level. Denote by $\mathcal S_m(H)$ the real quadratic minimum at fixed $X_0$ of
$$
 \sum_{j=1}^m b_{J-j}\|X_{j-1}-B_jX_j\|_2^2+\langle X_m,H X_m\rangle ,
 \tag{1}
$$
where $B_j$ is the linear stapled average. Put $Q=Q_{k+m}$ and $Q'=Q_k=\mathcal S_m(Q)$. Write $W_H$ for the map to the minimizing bottom field. In the following, $D$ has the full kernel symmetries just proved, including actual axis permutations, and $\|D\|_*\le u$. Let $\lambda=\mathrm{chainFloor}(a_-,a_+,m)>0$ and take $128u\le\lambda/2$.

**Lemma.** For fixed $m$ there are constants $B_m',H_m<\infty$ independent of $J,M,b$ such that for $M$ sufficiently large,
$$
 \begin{split}
 D'&=\mathcal S_m(Q+D)-Q',\\
 \|D'-W_Q^*D W_Q\|_*&\le B_m' u^2,\\
 \max_{j=C,A}|j(D')-j(D)|&\le H_m u/M .
 \end{split}\tag{2}
$$
Take $u\le1$ and impose the further fixed upper limit used for the weighted bound below. For $m=1$ one also has $\max_{j=C,A}|j(Q')-j(Q)|\le H_* /M$ with $H_*$ independent of depth.

**Proof of the minimum and weighted bound.** Set each within-block tree to zero. A gradient on level $j$ averages to its corner gradient on $j-1$. Starting with gauge function zero at level zero, prescribe each finer corner value from the preceding level and solve along each tree. This changes no energy and works also for $Q+D$. On this slice the internal matrix $H_0$ for $Q$ is bounded below by $\lambda I$ by `towerChainMat_ge`. A perturbation $\Delta$ supported on the bottom block with entries $D$ has operator norm at most $128u$ by row and column sums. Strict convexity follows. This also proves that the minimized forms have the symmetries of (1), despite a possibly asymmetric gauge slice. A coarse gradient can be extended down the corners with no discrepancy. The bottom gradient is killed. This proves the null identity too.

Let $U$ be the entire minimizing internal map at $Q$. Its bottom is the lift in 2892. In fact `TreeLift.pull`, `rel` and `form` are precisely stationarity of (1), and `tree` gives the unique representative. Completing the square gives
$$
 D'=U^*\Delta U-U^*\Delta(H_0+\Delta)^{-1}\Delta U . \tag{3}
$$
For clarity about constants, use the finest-corner distance of the chain including the top. A ball of radius $s$ has at most $4(m+1)(2\lfloor s\rfloor+1)^4$ indices, since the corner embedding is injective within each layer, apart from orientation. Let $R_m$ bound all sums of $(1+d)^{-20}$ by this count, and put $J_m=2^{21}R_m$. With $|B|_{20}=\sup(1+d)^{20}|B_{ij}|$ one has $|BC|_{20}\le J_m |B|_{20}|C|_{20}$ by splitting at half the endpoint distance. Consequently $N(B)=J_m|B|_{20}$ is submultiplicative, including rectangular products.

The source exponential row bound `sum_abs_towerChainMat_exp_le` gives constants $R,\alpha>0$ for $H_0$, also on any principal restriction. For a fixed column $y$ conjugate by $\exp(t d(\cdot,y))$, $t\le\alpha/2$. The change in each row or column sum of absolute differences is at most $2tR/\alpha$ by $|e^v-1|\le |v|e^{|v|}$. Take $t$ small enough for this to be $\le\lambda/2$. Inverting gives entries bounded by $2e^{-td}/\lambda$. Thus $N(H_0^{-1})\le G$ uniformly. The cross block is bounded in $N$ by finite range at fixed $m$, so $N(U)\le U_*$ uniformly. Require $GJ_m u\le1/2$. The Neumann series gives $N((H_0+\Delta)^{-1})\le2G$. Hence $B_m'=2G U_*^2 J_m^2$ suffices, since coarse distance does not exceed corner distance. This proof applies equally to real and complexified fields.

**Proof of the moment bound.** Take $t=2\pi/M\le1/800$ and $v=e_1,e_1+e_2,e_1-e_2$. Test a real polarization $y$ with the complex wave $e^{itv\cdot x}y$, using Hermitian extension. Write $\widehat D(p)$ for the symbol acting on amplitudes. By `sqrt_linkNormSq_kerCur_le` applied to real and imaginary parts, on a side $N$ with $s=2\pi/N$,
$$
 \|\widehat D(sv)\|\le c_0 u(2s^2+N^{-5})\le 3c_0 u s^2,\qquad
 \|\widehat D(0)\|\le c_0uN^{-5},\quad c_0=\mathrm{curConst}.
$$
The Maxwell symbol is $|g|^2 I-gg^*$ with $g_\mu=e^{isv_\mu}-1$, so its norm is at most $2s^2$. No zero-mode cancellation is presumed. For $\mathcal T_D(v)=\sum_{a,b} v_av_b S^{ab}$, Taylor expansion of the cosine and `sum_weighted_row_le` give
$$
 \|\operatorname{Re}\widehat D(sv)-s^2\mathcal T_D(v)\|
 \le (c_0+400)u s^4 .\tag{4}
$$
Indeed $|v\cdot[z]|\le2d$, the fourth remainder is at most $16s^4d^4/24$, each weighted row sums to at most $128u$, and even the entrywise-to-matrix factor four is covered. The centred coordinate at a tie changes no phase at allowed frequencies.

On a pure fine mode of frequency $p_j v$, $p_j=t/2^j$, the block maps the amplitude by a four by four matrix $B_j(p_j)$ with $B_j(0)=2I$. Each path has length at most ten, with every link base within ten unit steps. Thus $\|B_j(p_j)-2I\|\le400p_j$. Set $a_0=y$, $a_j=B_j(p_j)^{-1}a_{j-1}$. For $|y|=1$ the product of inverse bounds is at most $\exp(400\sum_j p_j)\le2$ for $2^j a_j$. Telescoping $2^ja_j-2^{j-1}a_{j-1}$ gives $|La_m-y|\le400t$. This pure-mode trial cancels **all** the discrepancies. Its bottom $X$ has norm at most $2L\sqrt V$.

After putting the trial into tree gauge the only residual on free coordinates is the restriction of $(Q+D)X$ at the bottom. This follows because every discrepancy is still zero and bottom gradients are null. Its norm is at most $6c_0(P+u)t^2\sqrt V/L$. Therefore for either minimum the bottom differs from $X$ modulo a gradient by $Z$ of norm at most $Z_*t^2\sqrt V/L$, with $Z_*=12c_0(P+1)/\lambda$ for $u\le1$. Testing the two minima against each other bounds the difference of their values between $\langle W_{Q+D}y,DW_{Q+D}y\rangle$ and $\langle W_Qy,DW_Qy\rangle$, with the wave understood. Both differ from $\langle X,DX\rangle$ by at most
$$
 (12 c_0 Z_*+128 Z_*^2) u t^4 V ,
$$
by the current estimate for $DX$ and the operator bound on $D$. The bottom trial per coarse volume equals $L^2(La_m)^*\widehat D(tv/L)(La_m)$. Replacing $La_m$ by $y$ costs at most $3600c_0 u t^3$. Applying (4) costs at most $(c_0+400)ut^4$. The factor $L^2$ cancels exactly against the frequency square. This is where dimension four enters.

Use (4) on $D'$ as well. By (3), $\|D'\|_*\le F_m u$ with $F_m=U_*^2J_m+B_m'$ for $u\le1$. It follows that every real unit quadratic test of $\mathcal T_{D'}(v)-\mathcal T_D(v)$ is bounded by $h_m u t$, where
$$
 h_m=12c_0Z_*+128Z_*^2+3600c_0+(c_0+400)(1+F_m).
$$
The frequency symbols are Hermitian. The real moment matrices are symmetric except possibly for centred-coordinate ties. In using (4) and quadratic tests take their symmetric parts. For the individual $01$ entry the discrepancy from symmetrizing is supported at $d\ge N/2$. It is bounded by $128u(2/N)^4$ for $\mathcal T_D$ times a factor at most four, by the sixth weighted moment, and likewise for $D'$. Read $S_{00}^{11}$ at $e_1$ and $S_{01}^{12}$ by subtracting the two signed tests and dividing by four. Thus $H_m= 10\pi(h_m+8192(1+F_m))$ suffices. For the tower alone use the same trial with $m=1$, $D$ replaced in the trial evaluation by $Q$, and subtract at most $\|(QX)_{\rm free}\|^2/\lambda$ from the trial by completing the square. Both kernels have bound $P$. The same proof gives, for example, $H_*=10\pi(36c_0^2P^2/\lambda+3600c_0P+2(c_0+400)P+16384P)$ with $\lambda$ at $m=1$. This proves (2).

**Floor.** At depth zero the diagonal symbol is $\sum_{\nu\ne0}4\sin^2(p_\nu/2)$ and the $01$ entry only involves axes 0 and 1. The corresponding nearest-neighbour moments give $(C,A)=(1,0)$, also at side two where opposite neighbours coincide. Telescoping the one-block estimate over $M,2M,\ldots$ gives
$$
 |C(Q_k)-1|,\ |A(Q_k)|\le 2H_*/M .
$$
In particular $M\ge\max(1600\pi,4H_*)$ suffices for the half-floor at every depth. This is a sufficient threshold only.

## 4. Induction, error prices and the sharpness interval

Use the physical residual
$$
 R_k=K_k/\beta-\mathcal S_m(K_{k+m}/\beta),\quad f_k=\|R_k\|_* .
$$
These are *full* kernels on the same lattice. For $u_k=\|D_k\|_*$ and $v_k=\max(|C(D_k)|,|A(D_k)|)$, (2), (3) and 2892 give
$$
 u_k\le q u_{k+m}+Bv_{k+m}+B_m'u_{k+m}^2+f_k,\qquad
 v_k\le v_{k+m}+H_m u_{k+m}/M_k+320 f_k,                 \tag{5}
$$
where $q=\mathrm{irrFactor}\,\mathrm{irrConst}$, $B=|\mathrm{curlNum}|+|\mathrm{anisoNum}|$ at the source lift constants. The residual is symmetric null by the symmetries proved above. The two $W_Q$ columns in (3) are gauged tails, so the raw estimate is precisely `abs_kerForm_gaugedTails_le`. The second inequality uses the **whole nonlinear minimum** before estimating the residual. Charging $B_m'u^2$ every time to the marginal could waste an unbounded sum.

Choose $m$ large enough that $q\le1/4$ by `exists_irrFactor_le`, also exceeding the thresholds of the physical estimates to be used. Choose $\eta>0$ below the restrictions in (2), with $B_m'\eta\le1/4$. Put $\tau=\eta/[4(1+B)]$. On each chain of indices spaced by $m$ require at its fine starting level $s$ that $u_s\le\eta$, $v_s\le\tau/3$. Impose
$$
 \frac{H_m\eta}{M_c(1-2^{-m})}\le\tau/3,\quad
 \sum_{k\ \mathrm{in\ chain}}320 f_k\le\tau/3,\quad f_k\le\eta/4.       \tag{6}
$$
Then $u_k\le\eta,\ v_k\le\tau$ at every prefix. Indeed sum the second inequality through the current step using the earlier $u$ bounds. The sides in the inverse-side sum form a geometric progression. The first inequality is bounded by four terms of size at most $\eta/4$. This proves the induction simultaneously. For a full ladder use all residue classes, starting at $r,r-1,\ldots,r-m+1$ where present. Only $r$ has automatic zero data. Section 6 supplies all starts in a physical regime. If only the 2883 linearized estimate is available, replace $f_k$ in the sufficient conditions by the bound on its linear residual **plus** $B_m'u_{k+m}^2$ from (3). That version has a strictly more expensive sum.

**Readout.** Write $s_k=C(K_k)/C(Q_k)$ and $E_k=K_k/s_k-Q_k$. For $1280\eta\le1$,
$$
 \begin{split}
 |s_k/\beta-1|&\le640\eta,\qquad \beta/2\le s_k\le3\beta/2,\\
 C(E_k)&=0,\qquad \|E_k\|_*\le(2+1280P)\eta,\\
 |A(E_k)|&\le(256+163840P)\eta .                         \tag{7}
 \end{split}
$$
Indeed $s_k/\beta=1+C(D_k)/C(Q_k)$, and $(s_k/\beta)E_k=D_k+(1-s_k/\beta)Q_k$. Take the power norm and then apply $A$, using $|A(Q_k)|\le128P$. This is an invariant interval on **all prefixes** in the augmented state. The radius does not grow with the number of multiplications. The physical ratios $a_j/s_k$ are in $[2a_-/3,2a_+]$. All estimates that use these ratios must use that enlarged interval. For a deliberately narrower interval, choose $640\eta$ to fit both margins of the initial ratios.

After $m$ and the quadratic coefficient are fixed, take $\epsilon,\rho>0$ from the allowed range of 2892, and decrease $\eta$ until the last two bounds in (7) are at most $\epsilon/2$ and $\rho\epsilon/2$ respectively. The normalized output now reproduces the incoming anisotropy even with the halved ceiling. A fixed positive ceiling may be reused. Repeated geometric decay to zero would require decreasing noise budgets.

**Using a smaller certified floor.** If $C(Q_k)\ge d>0$ on the levels in question, the same division gives $|s_k/\beta-1|\le320\eta/d$. Under $640\eta\le d$, use $2+640P/d$ in the error bound and $128(2+640P/d)$ in the anisotropy bound. Indeed $\beta/s_k\le2$, and the two terms in the normalized error cost $2\eta$ and $2(320\eta/d)P$. This also covers the one-step side-two example with $d=2/17$ for $b\in[1/2,2]$. To use this variant one must replace the half-floor hypothesis and its dependent constants in 2892. The example alone does not give a positive lower bound over all the intermediate sides and depths.

**The change of reference matters.** Applying 2883 with $\kappa=s_{k+m}$ and the original $b$ changes the physical kernels. Using $\tilde b=\beta b/s_{k+m}$ changes the reference tower instead. Equation (5) uses fixed units throughout, so there is no such substitution. One can also verify the literal near premise of `exists_ladder_form_recursion` with the original tower and $\kappa=s_{k+m}$ whenever the stronger absolute tolerances
$$
 2(1+640P)\eta+
 [q(2+1280P)+|\mathrm{anisoNum}|(256+163840P)]\eta\le\rho\epsilon
 \tag{8}
$$
hold. Indeed the first term bounds $\|K_k/\kappa-Q_k\|_*$ directly by (7), already giving the first branch. For the lift branch add the 2892 bound for $E_{k+m}$ whose curl vanishes. This last check uses the independent induction (5) or Section 6. Using (8) as a premise to prove (5) would be circular.

**Why a single half-step alone is insufficient.** For a large cube take $E=0$ and $K=(1+h)\kappa Q$ with $0<h\le\rho\epsilon/(1+P)$. The direct alternative holds, the next normalized error is zero, yet the sharpness increases. Iteration escapes every fixed upper endpoint. Taking $-h$ gives the lower-end problem. For a separate anisotropy example take $Q=$ `curlKer` and $E=t\,$`anisoKer` on side at least five. Its symbol on a real polarization $y$ to second order is $\sum_c[p_c\sum_a y_a-(\sum_a p_a)y_c]^2$, by expanding the row curls. The $00$ coefficient of $p_1^2$ is 2 and the $01$ coefficient of $p_1p_2$ is $-1$, so $(C,A)=(0,-1)$ for the unscaled kernel. Its range is at most two, hence no wrapping in this moment calculation. It is symmetric, null on gradients and permutation invariant. Scaling to $\|E\|_*=\epsilon/2$ still leaves $|A(E)|=\epsilon/(2\|\mathrm{anisoKer}\|_*)$. An arbitrarily small prescribed $\rho$ need not work. Neither example claims to be a Wilson-law trajectory.

## 5. Local fluctuations and the missing global comparison

Here are two distinct ways of using the estimates at a step. The second preserves the better sum in (6).

**Literal 2883 interface.** Use a common interval, $\Lambda=1$ for cubes, $m$ beyond both thresholds, then $\theta,D_0,K$ from 2883. Use $K_0=4K$ in 2892 before choosing $\epsilon\le\min(\theta,\epsilon_0)$ and $\rho=\rho_0$. Fix the local constants and radius in the order of `exists_form_step`, then $p,A_{\rm vol}$, then $w=\rho\epsilon/2$, then $\kappa_0$. Require
$$
 D_{\rm cut}\ge\max(D_0,\log(1/\epsilon)/\mathrm{treeRate}),\qquad
 \|\text{physical minus regional Hessian}\|_{*,\mathrm{near}}/\kappa\le \rho\epsilon/2 .
$$
The regional norm here allows a different region for each tested pair. The input includes `RegionStep`, the exact fine Hessian formula, $n_{\rm free},1+R_0\le(1+\log\kappa)^{A_{\rm vol}}$, both depth conditions and
$\mathrm{regionFar}\le\kappa^{-3(p+4)}/2$ at radius $r_0/32$. Specializing to $T,T$ gives the lift alternative since $K(\epsilon+e^{-\mathrm{treeRate}D_{\rm cut}})^2\le4K\epsilon^2$. Beyond $R_0$ the direct branch needs the corresponding **weighted** estimate. A fixed small absolute error cannot supply it. A power-20 bound with a large constant also cannot supply it by moving $R_0$. With `treeSet` alone all depth conditions hold and `level_eq_chain` plus `rightDers_congr_group` give exact equality, but the free count may then be too large.

**Rate inside the estimate.** Put $g=1+\log\kappa$. In 2883 lines 887–935 choose $e=\kappa^{-(p+4)}$, $s=O(g^{(A_{\rm vol}+1)/2}/\sqrt\kappa)$. The logarithmic volume price $W$ is $O(g^{A_{\rm vol}+1})$ at fixed positive lower radius. With $T_3\le K_T\kappa$, $R\le K_R$, $M_0\le K_M\kappa^{p+3}$, the exact fluctuation expression is
$$
 2(2T_3 R s^2+2e M_0)^2+2T_3 R^2s+2eM_0.
$$
Divide by $\kappa$ and multiply by $(1+R_0)^{20}$. The result is at most $C g^{22A_{\rm vol}+2}/\sqrt\kappa$. The source slope radius is $x=2\,\mathrm{greenNum}\,15361 C(1+\log(\kappa a_+))/\kappa$. The normalized second rate is at most $C(1921a_+x+\sqrt{a_+/\kappa}(1+\log(\kappa a_+))^2)$, and the normalized fine third derivative charge is $2 C_3 x(2^{20}+1)256$. Their maximum is $O(g^2/\sqrt\kappa)$ and tends to zero under all fixed smallness tests. In `formErr_le_square` the coefficient on that maximum is $2^{20}\mathrm{freshNum}$, and the square coefficient is $2^{20}\mathrm{squareNum}$. These explicit estimates come from the intermediate inequalities, without exchanging the quantifiers in the fixed-$w$ conclusion.

**Keeping the exact Schur correction.** In fixed units $\kappa=\beta$ use a region containing the tested pair, with the hypotheses just given and small $u\le\eta$. For fixed $m$ the following estimate holds for $d(\ell_1,\ell_2)\le R_0$:
$$
 \frac{|K_k-\beta\,\mathcal S_m(Q+D)|_{\ell_2\ell_1}}{\beta p_{\ell_2\ell_1}}
 \le d_{\rm loc}
 +C_m\left[\frac{g^{22A_{\rm vol}+2}}{\sqrt\beta}
 +(1+R_0)^{20}(1+D_{\rm cut})^{-18}\right].       \tag{9}
$$
Here $d_{\rm loc}$ is the normalized weighted global-to-regional difference just specified. The absolute value on the left denotes one entry. We give details since retaining a square in the accumulated budget would materially change the conclusion.

At the unit field the joint action has zero gradient in each slot, by simultaneous constant conjugation. On free variables its Hessian divided by $\beta$ is the restriction of (1) with $Q+D$, plus a finite-range matrix of $N$-norm $O_m(g^2/\sqrt\beta)$ by `exists_kernelLog_bounds` at zero distance. This holds for the top blocks too. Bounded path multiplicity at fixed $m$ follows by counting directions and sites within the bounded path range. The restricted internal block is positive with lower bound $\lambda/4$ for large $\beta$ and has uniformly bounded inverse in $N$, by the same Neumann argument as (3). Its stationary lifts of top unit directions have bounded $\ell^1$ norm since the columns decay with power 20. The inverse difference identity $B^{-1}-A^{-1}=B^{-1}(A-B)A^{-1}$ gives the same $O_m(g^2/\sqrt\beta)$ error in the restricted Schur form.

On a sufficiently small fixed ball the third derivative row sums are bounded by $C_m\beta$ by `TreeBounds.three` and the local kernel estimate. Indeed the three tree products sum to at most $3\cdot128^2$ in the two open indices. Ordered derivatives with a specified first index give the same bound with any fixed index by the symmetric tree weight and expansion at links. Along simultaneous exponential coordinates of size $s$, the internal second variation thus changes by at most $C_m\beta s$ in operator norm by summing rows and columns. Choose $r_0$ small after $C_3,m$ so the positive bound persists to radius $r_0/32$ in group distance (logs have size at most twice that distance). Along the radial geodesic the action then rises by at least $c_m\beta\sum_i |x_i|^2$ in log coordinates. A product of balls of radius $1/\sqrt\beta$ gives a denominator at least $\exp[-F_{\rm joint}(1)-C_m n_{\rm free}g]$ by the upper second bound and Haar volume. Thus between $s$ and $r_0/32$ the probability is at most $\exp[C_m n_{\rm free}g-c_m\beta s^2]$. Choose the constant in $s$ large enough to make this $\le e^3/2$. Outside that ball the stated `regionFar` hypothesis supplies the other half.

Differentiate the integral while right-translating each free Haar variable along its stationary lift. Twice differentiating minus the log gives the expected lifted second derivative minus the covariance of the two lifted scores. This follows directly by the quotient rule, using the same right flows in the two derivatives. The first derivatives vanish at 1, and their differential on free variables vanishes there by the lift equations. Taylor along the radial geodesic bounds each score by $C_m\beta s^2$ on the good ball. The lifted second derivative differs from its value at 1 by at most $C_m\beta s$. On the complement the crude derivatives through order two are bounded by $C_m\beta^{p+3}$ using `TreeBounds.crude` and the bounded path derivatives of the exponent and its log integral (differentiation gives products of at most two scores). The $L^2$ score tail costs $\le C_m e\beta^{p+3}$ since the probability is $\le e^3$. The covariance has size at most the product of the two $L^2$ norms. This yields the preceding fluctuation estimate for the exact restricted minimum.

Finally, imposing extra zero coordinates in a quadratic minimum adds the energy of the correction to the free minimizer. Truncating its lift to the allowed coordinates is a competitor. At each tested link the discarded column has squared norm $\le C_m(1+D_{\rm cut})^{-36}$ by the fourth-dimensional ball count and squared power 20. The diagonal cost is bounded by that norm squared times a uniform internal operator bound. The difference of Schur forms is positive semidefinite, so its cross entry is bounded by the geometric mean of its diagonal costs. This even gives exponent 36, allowing the weaker 18 in (9). This proves (9).

For far pairs the exact Schur kernel itself need not be exponentially small because $D$ has only a power bound. A sufficient independent price is a tail bound on $K_k/\beta$ **and** the input $D$ with extra decay, or directly on their Schur difference. For example with power $20+\sigma$ on $D$ small enough for the corresponding Neumann argument, (3) gives that same weight on the difference of minima, and a power $20+\sigma$ bound on $K_k/\beta$ then costs $O((1+R_0)^{-\sigma})$. These extra hypotheses are not supplied by 2883. At a general volume the remaining requirements are summability in (6) of the near and far prices, the indicated region probabilities, and the local derivative bounds. Root 2906 reduces a probability to a rough-event estimate under clean bounds. It does not discharge all of them.

## 6. A regime in which the physical form prices can actually be paid

**Finite Wilson ladder theorem.** For SU(2) with the unmodified stapled steps of Section 1, let $N=2^r M_c$ be the finest side, $M_c\ge2$. Uniformly for $N\le\beta^{1/80}$, all sequences in the fixed compact positive interval and all $0\le k\le r$, for sufficiently large $\beta$,
$$
 \|K_k/\beta-Q_k\|_*\le
 d_\beta=C\left[\frac{g^4 N^{36}}{\sqrt\beta}+
                 \frac{g^8 N^{70}}{\beta}+N^{30}g^2\beta^{-10}\right],
 \quad g=1+\log\beta .                                      \tag{10}
$$
Constants here depend only on the interval and group. This bound tends to zero even after multiplication by $1+r$. It concerns the unit Hessian, independently of any uniform third-order induction. If $M_c$ meets the half-floor threshold in Section 3, (7) and (8) hold eventually for every fixed choice of positive tolerances. For any fixed admissible $m$, the induction also works once $M_c$ meets the inverse-side condition in (6). Small sides also satisfy (10), with the ratio readout restricted to levels having the required denominator. The exponent $1/80$ is a convenient choice, with no claim of optimality.

**Proof.** Work at any $k<r$. Use `level_eq_chain` over all $J=r-k$ steps down to Wilson with only the trees fixed, at top field 1. This is a product-Haar integral over the free coordinates and includes the log normalizer of every link kernel. All frozen variables are exactly 1. The Faddeev–Popov factor here is just the normalized tree change of variables in that identity. The reference chain lift is all 1 by `gd_chainLift_one_le` with $c=0$. Set $n=1+$ the sum of the link counts of all levels and the finest plaquette count. Then $n\le C N^4$ by the geometric series. Write $P_{\rm joint}$ for the joint action and $P_0$ for its value at this lift.

1. **Concentration at top field 1.** Let $s>0$, $b_*=\mathrm{liftDist}(J)s$. A field with some free link farther than $b_*$ either has a finest plaquette farther than $s$, or pays the mismatch in `near_or_cost`. In the first case use `wilson_eq` and `chainCost_ge`. In the second case Wilson is at least its minimum. Uniformly the action on this event is at least
$$
 P_0+c\beta s^2-(8+J)n\,\mathrm{peakLog}(a_+\beta),
 \qquad c=\min(1/2,192a_-)>0.
$$
On the product of free balls of radius $\beta^{-1/2}$, `chainCost_le_near` costs at most $(8+J)n(61a_++\mathrm{peakLog}(a_+\beta))$. Each finest plaquette is within $4/\sqrt\beta$ by telescoping its four factors, so Wilson costs at most $8n$. The Haar volume of this product is at least $\exp(-Cng)$, since a ball on the unit quaternion sphere has mass at least a constant times the cube of its Frobenius radius by a smooth local chart with positive density. Also $\mathrm{peakLog}(a_+\beta)=1+8\log(32(1+a_+\beta))$. Dividing the two estimates gives an upper probability
$$
 \exp\{C(8+J)n g-c\beta s^2\}.
$$
Choose $s^2=C_1(8+J)n g/\beta$ with $C_1$ sufficiently large for this to be $\le\beta^{-12}$. The same proof gives any fixed higher power by increasing $C_1$. In particular it pays the far condition of 2883 for any fixed $p$ when $b_*\le r_0/32$. Since $\mathrm{liftDist}(0)=0$ and $\mathrm{liftDist}(j+1)=132\,\mathrm{liftDist}(j)+41$, this number is at most $132^J\le N^8$. Thus
$$
 b_*\le Cg N^{10}/\sqrt\beta=o(1).
$$
For an $m$-step marginal over the first $m$ layers the event is contained in the all-layer event, by integrating the same finer Wilson chain. This statement is for full-tree freezing and unit top, without arbitrary fixed exterior links.

2. **Differentiate along classical lifts.** At each of the two tested links choose `exists_treeLift` for the entire chain. Multiply its real fields by $T$ of norm one. The `whole` estimate gives a common sup bound $h\le C(1+J)2^J\le CgN$ for all components including the top. The trees are zero. Denote the two directions by $L_1,L_2$. Let $\mathcal H$ be the classical joint form with bottom curl and all $J$ discrepancy terms. Its top Schur form is $Q_k$. By stationarity $\mathcal H(L_i,Z)=0$ for every free vertical direction $Z$, and $\mathcal H(L_2,L_1)=Q_k(\ell_2,\ell_1)$. The scalar equations give these identities also for matrix tests by Frobenius projection onto $T$.

Let $S_i=\partial^R_{L_i}P_{\rm joint}$, $H_{21}=\partial^R_{L_2}\partial^R_{L_1}P_{\rm joint}$. Changing each free variable by a right Haar translation in the differentiated integral gives exactly
$$
 K_k(\ell_2,\ell_1)=\mathbb E H_{21}-\operatorname{Cov}(S_2,S_1).
$$
To see the order, first differentiate in direction 1 under the translated integral at an arbitrary top field, then differentiate the resulting quotient in direction 2 with the second translation. All derivatives exist on compact group products. Directions stay fixed in right-flow coordinates.

3. **Local bounds with constants independent of $J$.** If all links are within $b_*$ of 1, each $L_i$ has norm at most $h$ per link. The second derivative estimate of `exists_kernelLog_bounds` for a single normalized link kernel, divided by $\beta$, differs from the discrepancy pairing by at most $C(b_*+g^2/\sqrt\beta)$ times the two sup norms. The path sum in `kernelSize` involves at most 192 words of length at most ten with coefficients independent of $J$. Its smallness condition holds eventually. Wilson has the analogous bound $Cb_*$ by expanding the four factors, differentiating each of the at most sixteen ordered pairs, and telescoping the difference from unitary identity factors. At 1 that derivative is the curl pairing. Sum over at most $n$ terms. Consequently on the good event
$$
 |H_{21}/\beta-Q_k(\ell_2,\ell_1)|\le Cnh^2(b_*+g^2/\sqrt\beta).
$$
For each free variable take its short logarithm of norm at most $2b_*$, zero on frozen variables. The simultaneous radial flow with these logarithms $Z$ stays in the ball (on SU(2) the chord length increases along the short arc). $S_i(1)=0$ by conjugation. Integrate the mixed derivative along this flow and subtract $\mathcal H(Z,L_i)=0$ **before** taking absolute values. This gives
$$
 |S_i|\le C\beta n h\, b_*(b_*+g^2/\sqrt\beta).
$$
In particular there is no linear classical vertical force in the variance. At any field a single path trace and its first two derivatives against bounded directions cost at most a constant times the products of their sup norms by unitarity and bounded word length. The log normalizer contributes the expectation of a derivative and, at second order, also a covariance. Hence globally $|S_i|\le Cn\beta h$, $|H_{21}|\le Cn\beta^2 h^2$. These crude estimates include the normalizers even where the average nearly vanishes.

4. **Put the prices together.** By Cauchy–Schwarz, bounding the covariance by the product of the two score roots of second moments, the unweighted normalized error is at most
$$
 C\{nh^2(b_*+g^2/\sqrt\beta)+
 \beta n^2 h^2 b_*^2(b_*+g^2/\sqrt\beta)^2+
 n^2\beta h^2\beta^{-12}\}.
$$
Here the bad-event loss of the comparison constant $Q_k$ is absorbed since its entries are bounded by $P$. Multiplication by $(1+N)^{20}$ covers every pair including antipodes. Substitution gives (10), with one spare power of $\beta$ in the last term. Depth zero was exact. The first two powers at the extremal side are $\beta^{-1/20}$ and $\beta^{-1/8}$ before logs.

Finally the exact residual obeys $f_k\le(1+F_m)d_\beta$ by (3) and (10) for fixed $m$ once $d_\beta$ is small enough. Thus all the noise prices in (6) go to zero in sum, and every starting level has $v_s\le320d_\beta$. Choose $M_c$ also large enough for the inverse-side condition in (6), or simply use the direct readout from (10) if only the half-floor threshold is met. This is a physical proof in a restricted range. It does not infer unconditioned large-volume comparison from an estimate on a cut-out region. In particular the full free count in (10) can exceed the polylogarithmic count in 2883. The direct full-chain differentiation above supplies the needed estimate in that case.

## 7. The exact LevelBounds interface

**Mean-zero coercivity.** Let $c_*=\mathrm{curlFloor}(a_-,a_+)$, distinct from $C(Q)$. For a real field $Y$ with mean zero in each direction, let $q(Y)=\|dY\|^2$. The zero-mean estimate of 2777, the sixth moment $128u$, the two marginal bounds and `anisoPair_self_le` give
$$
 |\langle Y,DY\rangle|\le L_* u\,q(Y),\quad
 L_*=320+8\cdot128+4\cdot 2000000\cdot128.
$$
Indeed the remainder is bounded by $2000000(128u)\sqrt{q(Y)}\|d^*dY\|$. Fourier diagonalization gives $\|d^*dY\|^2\le16q(Y)$ since each forward multiplier has modulus at most two. Thus if $L_*\eta\le c_*/2$, the physical Hessian on such fields is at least $\beta c_* q(Y)/2$ by `tower_ge_curl` and `iterBlockSchurForm4D_eq_kerForm`. Expand a Lie-valued field in a real Frobenius orthonormal basis and sum. The Frobenius norm and the matrix norm in this interface agree.

**Exact remaining test.** Split $Y$ into its four constant means $a$ and a mean-zero field $Z$. Translation invariance eliminates the cross term since each row sum by orientation is constant in the base point. Curls of $Y$ and $Z$ agree. Consequently, under the preceding smallness bound, `LevelBounds.form` at $c=\beta c_*/2$ holds **if and only if**
$$
 H_{\mu\nu}=\sum_z K_{(0,\mu),(z,\nu)}\quad\text{is positive semidefinite}.
$$
Permutation symmetry reduces this to $H_{00}-H_{01}\ge0$ and $H_{00}+3H_{01}\ge0$ by diagonalization into the zero-sum subspace and the line of ones. Necessity follows by testing constants in one Lie direction. This exact two-scalar test has not been established here for all physical levels.

There is a concrete obstruction to removing the test by locality, gauge symmetry or the zero-curl convention. Put $D_0((x,\mu),(y,\nu))=-a\,1_{\mu=\nu}/V$ with $a>0$. It is negative on constants, kills gradients by telescoping, and has all signed cube symmetries. Set $D=D_0-C(D_0)Q/C(Q)$ on a box with positive floor. Then $C(D)=0$ and $Q$ kills constants (halve a constant at each lift). For $K=\beta(Q+D)$ the sharpness is exactly $\beta$, the error exactly $D$, and both the norm and anisotropy are arbitrarily small as $a\downarrow0$. The form is negative on nonzero constants. Even a gauge-invariant potential can supply the negative projector. For each direction sum $\operatorname{ReTr}(U_{\rm loop})$ around every periodic straight line with positive coefficient. Its Hessian is minus the sum of squared line integrals. This last construction is negative on constants, though it projects onto line averages. To realize the *global* projector, base all parallel loops at one site using arbitrary connecting paths and take the real trace of their ordered product. At 1 the connector derivatives cancel, the first-order logarithm is the sum of all link directions of that orientation, and the Hessian is minus its squared Frobenius norm. Multiply by $a/V$, sum over orientations and average over translations and permutations. This realizes $D_0$. These examples refute an abstract implication and do not assert a negative sign for the physical Wilson measure.

**Other members.** Gauge is proved in Section 1. If the local third bounds have been propagated on a fixed ball, `boundTwo_of_form_and_three` gives the two bound on a smaller ball of radius $h$ with $2h\le r_0$, $h<\mathrm{expSurjDelta}$ and constant
$\beta(P+\eta+2h C_3(2^{20}+1)256)$.
Use $w=p_{10}$ for both members. The two weight weakens from 20 to 10 and `treeW_le_prod` with $s=10$ gives the third with $3\beta C_3$. Row and column sums stay at most 128. To choose constants jointly take $C_2>P+1$, choose $C_3\ge K_3(C_2+1)$ as in `exists_third_step`, then take $h$ sufficiently small. Using a smaller ball for the output by itself would lose radius repeatedly. For the two bound on the *same* small ball one may instead integrate along $U^t$ for $0\le t\le1$ as in Section 6. The entire right geodesic stays in the ball and its logarithm has size at most $2h$. For directions $X$ at one link and $Y$ general, integrate the third derivative with the logarithm in the first slot. Sum that index using the three products in `treeW`. The two factors through the summed vertex cost at most $2^{21}128\,p_{20}$ by the half-distance split, and the two remaining products cost $256\,p_{20}$. This gives exactly the displayed price. The third bound still needs its own propagation for nonunit fields.

At the outermost integration the top variable occurs in just its own link exponent. For a single-link derivative of order $j\le3$ the integrand's log derivative is bounded by $C\beta$ times the direction norms, by the finite path average and unitarity. Differentiating the log integral twice gives a mean and covariance, three times gives a mean, three covariances and a third cumulant. Bounding the covariance by twice the product and the third cumulant by six times the product proves crude constants $m_2=C'\beta^2,m_3=C'\beta^3$ for $\beta\ge1$, uniformly in the box. Wilson itself uses `exists_levelBounds_wilson`. Finally `MixedLe` is a separate annular comparison for arbitrary inner and outer data. On a fixed box taking $R$ at least its diameter makes the outside empty and the mixed difference zero, which gives no useful uniform collar for growing boxes. At fixed volume smoothness also gives finite local derivative constants by compactness. It does not give the required uniform scaling. With the missing mean-sign, local third and mixed estimates the preceding construction supplies all seven fields, as recorded in `assemble_level`.

**Chart route without a sign.** One can retain the actual physical potential and use
$$
 H_F(Y,Y)\ge\beta c_* q(Y)-128\beta\eta\,\|Y\|^2 ,
$$
by the row and column bounds. An even smaller loss $L=\beta c_0\eta/M^5$ works with $c=\beta c_*/2$ by the zero-frequency current estimate and orthogonal splitting. In 2724 use $q=c\,q(H)-L S_2$ in `second_difference_ge`, $S_2=\sum_e\|H_e\|^2$. This replaces $E$ by $E+L$ in `step_modulus_arith`. Indeed after taking the average, the two favorable terms are $(c/2-R_2)q_1$ and $B W_2$, the required payment is $((E+L)/2+K+\kappa_{\rm chart}/2)S_2$. Use $S_2\le65900q_1+256W_2$ and the original two budgets. This is `step_with_loss` in the companion.

**The original modulus survives.** Let $a=\alpha\beta$, retain $\sigma=1/2,\ \vartheta=10^{-6},\ \tau=1$ in the kernel estimate and $\kappa_{\rm chart}=e_1=a/8704$. Take $L\le a/34816$. In `modulus_numbers`, root 2727 lines 1001–1030, keep the old derivative contribution $E/2\le a/34816$. For $s\le\epsilon_{\rm chart}\le10^{-15}$ the actual kernel error satisfies the sharper estimate
$$
 K/a\le14/10^6+
 \left(\tfrac6{17}\cdot5768^2+161256960\right)10^{-30}
 <1/69632.
$$
The new sum divided by $a$ is bounded by
$$
 1/34816+1/69632+1/69632+1/(2\cdot8704)=1/8704 .
$$
Thus the original wire and curl checks survive, including $256e_1=a/34$. For example take $c=c_*/2$, $746560\alpha\le c$ and $128\eta\le\alpha/34816$. The new chart conclusion has the same modulus as 2727 under the six other hypotheses and the weakened form. This is useful even if the harmonic sign is unresolved. The choice of $\alpha$ here is for the chart step. A prescribed next ratio exceeding $c/746560$ is not covered by this chart argument. It would be incorrect to identify this $\alpha$ with every input $b_j\in[1/2,2]$.

## 8. Progress and verification boundary

I checked through [615c4ab5](https://github.com/edwinboston1-svg/III/commit/615c4ab5cb2ede9106458465a810b7eafc3e7b18), including the six commits after the main source snapshot. The [dependency status, sections 5–7](https://github.com/edwinboston1-svg/III/blob/23bedc242fa9d0d4daf08215fe3c60ed16716cd3/DOCS/STATUS_OF_THE_DEPENDENCY_CHAIN_2026-12-26.md) distinguishes the open clean-weight comparison and class propagation. Roots 2893 and 2905 obstruct a universal rough-cell penalty. Roots 2902–2903 concern cost normalizers. The energy result 2904 concerns its specified averages. Root [2906](https://github.com/edwinboston1-svg/III/commit/0b88cc92d3d1c356f3bfc3d9f7b50a15a6a77d24) supplies the useful Wilson and mismatch estimates above. Root 2907 concerns extension, 2908 the conditional end theorem, and [2909](https://github.com/edwinboston1-svg/III/commit/56dccac311997eee5e312722a35e76e788bec261) uses a unit-form floor on free links for a cluster result. None of those statements supplies the global residual sum, harmonic signs, or the other uniform class bounds for this physical ladder.

The original files have Git blob IDs `4041a473cfbe06fca60d27b78c0a921e4390413d` (2883) and `8afe7c4e7e19a985a82f691a8e0e238914ddae6b` (2892). Both recorded build verdicts in `STDLIB/build/aperanton/exothen2/unify/hand_20261210b` say module build and root import check succeeded. The two `owed_probe_forge` records explicitly leave the declaration probes and forged controls outstanding. The separate 17-theorem chain probe does not cover these modules.

The companion is an additive proposal. `FormBudget4D.lean` contains the joined symmetry specialization, fresh-error arithmetic, binary obstruction arithmetic, weighted lift step, prefix induction, sharpness and anisotropy readout, chart arithmetic and conditional assembly. Sections 2–7 above are hand proofs. In particular the Fourier transport lemma and the full physical finite-volume estimate have not been formalized. `checks/chart.py` produces a separate proposed chart module from the pinned sources, in fresh namespaces, so the original statements remain available. `checks/audit.py` generates declaration probes and one negative mutation per root, with positive controls. These are proposed tests and do not clear the historical obligations.

The exact binary calculation was run. The source hashes, probe inventory, mutation anchors and chart generation were checked in preparation mode. No Lean executable or Lake installation was found here. I have no local elaboration, axiom or rejection result to report. No shared checkout, root import list or remote branch was changed.

**Scope.** Equation (10) closes the form estimates at sufficiently large coupling in a volume-dependent regime. Equations (2) and (5) isolate a sufficient global budget at larger volumes and show why the nonlinear square need not be accumulated. Neither a uniform physical induction at arbitrary volume and depth nor the full Yang–Mills mass gap follows.

