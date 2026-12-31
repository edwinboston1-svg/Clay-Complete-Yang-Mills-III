# III/master · The likelihood of a stopped Wilson observation and the cost of keeping every radius

**27 December 2026 UTC. Additive paper note for Edwin, Half-Bit and master.** Read-only source pin `6a12e4e9135929d3195effa9b2d369c044dacd5a`. S means inspected source, P a paper proof, C a conditional implication, O an unpaid estimate. No Lean proof, build, registration or change of dependencies is asserted.

## 1. Decision

* **P.** The inverse density at the end of the nested single-field observation is $1/f_{0,s}$. At $s=1$ its log is just one of the $R$ summands of $R D_u$. A fixed inverse moment of the full observed record would already pay an **uncapped** likelihood moment for the radius average. There is no extra factor $R$ in that implication.
* **P/C.** The proposed predictable stop works with projected residual variance. Sections 4–6 eliminate an independently assumed inverse moment. A common stop gives an event comparison by differentiating the probability of the **same stopped event** along the source. Resetting within deterministic groups allows weaker control on late, lightly weighted observations. The resulting constants can be uniform even when every fixed inverse moment of the complete record diverges. The probability of stopping must still be paid.
* **P.** For the actual growing Wilson sources on free cores, the full variance input fails at the empty history, even conditionally on the exterior. Both full-law higher-moment shortcuts have an excessive price. The exterior projection and the local test-cube projection have different costs. Sections 8–10 give bounds for these laws and a strictly positive finite-volume response for each actual central head.
* **O.** I have no scale-uniform bound for the projected residuals on ordinary histories of the growing-coupling law, or for the separate linear response. A nonzero covariance at each cutoff does not decide its decay. The stronger supremum in 604324 remains open.

The two comparisons below refer to [05D1FF §§2–7, especially (13)–(15)](SKYDIVE_WILSON_DYADIC_SIGNED_MOMENTS_AND_SWAP_COST_20261227_05D1FF.md#L248) and [604324 §§2, 5–7](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md#L14). Their equation numbers differ. I use the former for the weighted posterior and polynomial tests and the latter for the single-layer test with a supremum.

## 2. S and P · Experiment, normalization and target

On the periodic $N^4$ lattice take product probability Haar on positive SU(2) links. Write $P=P_0$ for the probability proportional to $\exp(\beta\sum_p\operatorname{Re\,tr}U_p)$, six positively oriented faces per site. Use unit quaternions and trace of the identity 2. For $h=(1,k,l)=112,123$ put
$$
 A=U_{01}(x),\quad B=U_{kl}(x),\quad C=U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1},
 \quad E_h(x)=8\operatorname{Im}A\cdot(\operatorname{Im}C-\operatorname{Im}B),
 \quad \psi_h(x)=E_h(x)-P E_h(0).
$$
The inverse-orientation differences and negative trace give 8. The wired factor $a_m^5 a_m^{-5}$ is one on the eventual row. I use $|E_h|\le16,\ |\psi_h|\le32$ and the original subtraction throughout, even with conditioning or tilting.

Fix the carrier, tower data and two-loop schedule, $K(m)\ge m$, and use
$$
 a_m=\ell/(2^m M),\quad N=2^{1+K(m)+m}M,\quad
 R=\lfloor\delta/(16a_m)\rfloor,\qquad d=(\lfloor R/2\rfloor+1)^4 .
$$
At each fixed $0<\delta\le r_*$ eventually $4\mid N$, $N>8R+8$, $1\le\beta\le R$ and $\beta=c_1\log R+O_\delta(1+\log\log R)$, $c_1>0$. This uses the schedule formula, without proving its cold premise.

Fix $c_{112},c_{123},r_*>0$, all moment bases, slopes, rate constants and group parameters before any $n\ge1$, ordered list of these heads including repetitions and mixtures, and $\delta$. Allow an onset and an exceptional coefficient depending on $n,h,\delta$. Then use every later level, every placement $a_m d_\infty(z_i,z_{i'})\ge\delta/3$ for $i\ne i'$, and every sign vector at that level. One final exceptional set works for all signs at that placement. No choice of onset after a moment order, boundary, interpolation parameter or placement.

Write $Y_i=z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4$. With $\epsilon_i=\pm1$ put
$$
 u_i=32R\epsilon_i/c_{h_i},\quad C_i=\sum_{x\in Y_i}\psi_{h_i}(x),\quad
 S=\sum_i u_i C_i,\quad X=d\sum_i u_i\psi_{h_i}(z_i),\quad
 V_0=d\sum_i|u_i|,\quad L=32V_0 .
$$
Thus $|S|,|X|\le L$, $PS=PX=0$. Use $Z_s=P e^{sS}$ and $dP_s=e^{sS}dP/Z_s$ with the same **joint** $S$ throughout $0\le s\le1$. Opposite sources are covered by flipping every sign. Extra real values of $s$ used below are specified separately.

Let $\mathcal F_j$ be the exterior of the union of link-base balls of radii $R+j$, $0\le j<R$. They decrease with $j$. A plaquette has base width one. Separation at least $16R/3$ makes the interiors independent given their joint exterior. With $Q_{ij,W}$ the normalized ordinary single-ball Haar kernel,
$$
 f_{j,s}=\frac{P[e^{sS}\mid\mathcal F_j]}{Z_s}
 =\frac{\prod_i Q_{ij,W} e^{s u_i C_i}}{Z_s},\qquad
 h_j=P[X\mid\mathcal F_j],\qquad
 H=\overline{h_j},\quad D=D_u=-\overline{\log f_{j,1}},\quad B_u=H+D .       \tag{1}
$$
The bar always means $R^{-1}\sum_{j=0}^{R-1}$. A tilted kernel divides by its own numerator factor. The joint denominator divides the product once. For held data $b$ reset at the entry using $P^b=P(\cdot\mid b)$ and $Z_s(b)=P^b e^{sS}$. Include all previous observation channels in that kernel. Where an explicit exterior is held, the positive normalized Haar integral gives a version for each boundary. Conditional inequalities derived by integration against testers hold almost surely.

**Tail convention.** Write $\mathcal T(Y)$ for
$$
 \Pr(Y\ge y)\le M_*^n e^{-\gamma y}\qquad (0<y\le R),                       \tag{2}
$$
with fixed $M_*,\gamma>0$. An additional $C_{n,h,\delta}e^{-\gamma_0 R}$ can be absorbed by increasing the onset and reducing the rate. For observed quantities probability includes the noise. For field quantities use ordinary $P$.

For precision, the cut from 05D1FF uses $k_c=\lceil R^{1/4}\rceil$ or $\lfloor R/8\rfloor$, $s_c=6k_c^4$, $q_c=(4R+1)^4e^{-2s_c}$ and $K_D=48((8+6\log50)/6+4)$. In each annulus of bases $R+1$ through $2R-1$ use each contained translate of $\{0,\ldots,k_c\}^4$, testing the six faces per base on its subcube of side $k_c$. $G^-$ requires total $D_p=2-\operatorname{Re\,tr}U_p$ at most $K_Ds_c/\beta$ on each test, $G^+$ uses twice that. Let $P^+=P(\cdot\mid G^+)$ and compute (1) anew under $P^+$ on $G^-$ using the original $\psi$. This includes the restricted global and inner normalizers. The signed dyadic target is
$$
 E_{P^+}\!\left[\big(1_{G^-}\min(R,[B_u^+]_+)\big)^{2k}\right]
 \le A_*^n B_*^k(k!)^2,\qquad k=1,2,4,\ldots,\ k\le R .                   \tag{3}
$$
Here $B_u^+$ denotes the restricted score. The positive part is separate. Section 8 checks the transfer. In particular $P((G^-)^c)\le nq_c$ and on $G^-$
$$
 |B_u^+-B_u|\le32q_c V_0+n[-\log(1-q_c)]-\log(1-nq_c)=o(1).
$$
Taking the largest dyadic below $y/(2\sqrt{B_*})$ for large $y$, or integrating the tail using $(2k)!\le4^k(k!)^2$, gives the equivalence of (3) and $\mathcal T([B_u]_+)$ up to fixed constants. The exceptional probability multiplies at most $R^{2k}$ in this implication. Since $P e^{-D}\le1$ by arithmetic-geometric mean, $\mathcal T([B_u]_+)$ for all signs is equivalent to $\mathcal T(|H|)$ and $\mathcal T([D]_+)$. Indeed $H=B_u-D$, use the opposite vector for $-H$, then $D=B_u-H$. This separates the two estimates while preserving the sign of each log.

## 3. P · The factorization check and the entropy subtraction

Read joint layers of link bases at $2R,2R-1,\ldots,R+1$ from outside in. Within each layer cycle deterministically through its real link coordinates $x_i$ infinitely often. Given the field, independent bits $B_i$ have success probabilities $1/2+x_i/4$ under every law. Index bits in this ordered sequence of finitely many countable blocks, writing $\mathcal B_{i-}$ for the full past and $\mathcal B_i$ after the bit. The channel is fixed. At the end of each block the coordinate averages recover that entire layer almost surely. A subscript $i$ on a bit is distinct from a tuple slot.

At the end of layer $R+j+1$ the posterior density against $P$ of the record is $f_{j,s}$. Indeed conditional on the whole exterior both interior expectations in (1) depend only on that layer. It is recovered and the noises add no further information. Conditional expectation back to the observation field proves the assertion including $h_j$. This argument uses the uncut Wilson law. A cut coupling across layers would require its own proof.

Set $f_{R,s}=1$ as a starting convention. The block likelihoods, given preceding blocks, are $f_{j,s}/f_{j+1,s}$. Thus
$$
 \frac{dP_s^{\rm obs}}{dP^{\rm obs}}=\prod_{j=R-1,\ldots,0}
       \frac{f_{j,s}}{f_{j+1,s}}=f_{0,s},\qquad
 R D=\log\prod_{j<R}f_{j,1}^{-1}.                                        \tag{4}
$$
The product on the right uses overlapping marginal information. Even if every layer reveals the same nonconstant density $f$, the record has density $f$ and the product is $f^R$. Independent replicas would change the probability space. A geometric average $g=\prod f_{j,1}^{1/R}$ instead gives $D=\log(dP/d\bar Q)-\log P g$ for $d\bar Q=g\,dP/P g$. The correction $-\log P g\ge0$ cannot be discarded.

In particular for $p>1$,
$$
 K_{\rm obs}(s,p)=E_s[(dP^{\rm obs}/dP_s^{\rm obs})^p]
 =P f_{0,s}^{1-p}\le Z_s^{p-1}Z_{-(p-1)s},\qquad
 P e^{(p-1)D}\le R^{-1}\sum_j P f_{j,1}^{1-p}\le K_{\rm obs}(1,p).           \tag{5}
$$
The first inequality is conditional Jensen on $dP/dP_s$ under $P_s$. The last uses $f_{j,1}=P[f_{0,1}\mid\mathcal F_j]$. There is no $R$ multiplying $D$ in this sufficient moment. It already supplies the uncapped likelihood estimate, leaving $H$ separate. A proof using it as a free input would hide part of the problem.

**Exact signed object.** Write $m_j=P[S\mid\mathcal F_j]$. With $\mathrm{KL}$ oriented from ordinary to tilted, the identities are
$$
 B_u= H-\overline{m_j}+PS+
 \mathrm{KL}(P\Vert P_1)-
 \overline{\mathrm{KL}(P(\cdot\mid\mathcal F_j)\Vert P_1(\cdot\mid\mathcal F_j))}.
                                                                            \tag{6}
$$
Subtract the conditional $\log P[e^S\mid\mathcal F_j]-m_j$ from $\log Z_1-PS$ to check the signs. Equivalently the curvature of $\log f_{j,s}$ is $\operatorname{Var}_s(S\mid\mathcal F_j)-\operatorname{Var}_s S$. For the sharp exchange of 05D1FF (9)–(11), $\nu=K\otimes P_1$, $\rho=K^S\otimes P$, $K=P(\cdot\mid\mathcal F_j)$ at that exterior, $K^S=e^SK/(Ke^S)$. If $\mathcal T_0$ swaps the cores preserving reference Haar and $L_0$ is old minus new log weight,
$$
 -\log f_{j,1}= E_\nu L_0-\mathrm{KL}((\mathcal T_0)_\#\nu\Vert\rho).
$$
The same algebra applies with the restricted pair of laws when the cut is preserved. The sharp swaps there pay at least $c nR^3$ in the subtracted term. The observation proof below keeps the exact ratio, so it never replaces this difference by its first term.

## 4. P · Observed score, signed bracket and the proposed tail

For any fixed observation $V$ with law-independent channel, differentiation of the positive normalized finite integral gives
$$
 \partial_s\log dP_s^V=E_s[S\mid V]-E_s S,\qquad
 \mathcal I_V(s)=\operatorname{Var}_s(E_s[S\mid V])
 =\operatorname{Var}_s S-E_s\operatorname{Var}_s(S\mid V).
$$
Here the derivative is of a density against a fixed dominating law. Thus
$\operatorname{TV}(P_t^V,P_0^V)\le\frac12\int_0^t\sqrt{\mathcal I_V(s)}\,ds$
for $t\ge0$, by the fundamental theorem of calculus in $L^1$ and Cauchy. These statements hold under a fixed entry $b$ with both expectations recomputed. TV is an integrated absolute change. It gives no fixed positive inverse moment by itself.

Put $p_i(s)=E_s[B_i\mid\mathcal B_{i-}]$, $\omega_i=(j+1)/R$ on layer $R+j+1$, and
$$
 U_i(s)=p_i'(s)=\operatorname{Cov}_s(B_i,S\mid\mathcal B_{i-})
 =\tfrac14\sum_a u_a\operatorname{Cov}_s(x_i,C_a\mid\mathcal B_{i-}),\qquad
 v_i(s)=\frac{U_i(s)^2}{p_i(s)(1-p_i(s))}.
$$
If the variable in the proposed covariance is the raw quaternion coordinate, its square needs the factor $1/16$. Each $p_i(s)\in[1/4,3/4]$. Regressing the posterior score on the next binary outcome gives increment
$U_i(s)(B_i-p_i(s))/(p_i(s)(1-p_i(s)))$ of $E_s[S\mid\mathcal B_i]$. Its conditional variance is $v_i(s)$. Thus
$$
 I_u=\sum_i\omega_i(p_i(1)-p_i(0))^2
 \le\int_0^1 A_s\,ds,\qquad A_s=\sum_i\omega_i U_i(s)^2
 \le\tfrac14\sum_i\omega_i v_i(s).
                                                                            \tag{7}
$$
Cauchy acts on the interpolation **after** summing the signed covariances. In fact
$E_s\sum_i\omega_i v_i(s)=\overline{\mathcal I_{\mathcal F_j}(s)}$ by orthogonality and counting each bit at every endpoint to which it contributes. This is under the moving law. The desired tail in (2) uses $P$. Replacing one by the other without a change-of-law argument loses the main issue.

For one bit let $\Delta l$ be the log ratio of its conditional probabilities under $P_1$ and $P$. Put $p=p_i(0),p'=p_i(1)$. Its conditional half-moment is $\sqrt{pp'}+\sqrt{(1-p)(1-p')}\le e^{-(p-p')^2/4}$ by the squared root differences. Its inverse moment is $1+(p-p')^2/(p'(1-p'))$. Since $-D=\sum\omega_i\Delta l$, conditional Jensen for powers $\omega_i$ and iteration give
$$
 E_0 e^{-D/2+I_u/4}\le1,\qquad E_0 e^{D-(16/3)I_u}\le1 .                  \tag{8}
$$
Consequently $\Pr(I_u\ge y)\le\Pr(D\ge y/4)+e^{-y/8}$ and
$\Pr(D\ge y)\le\Pr(I_u\ge3y/32)+e^{-y/2}$. This recovers precisely the likelihood part of 05D1FF (13), including the single power of the weight.

### Conditional bracket lemma

In a consecutive group let $V$ include the record through its end. Given entry data, define the remaining **projected** variance just before a bit by
$$
 r_i(s)=\operatorname{Var}_s(E_s[S\mid V]\mid\mathcal B_{i-})
       =E_s\left[\sum_{j\ge i\ {\rm in\ group}}v_j(s)\mid\mathcal B_{i-}\right].
                                                                            \tag{9}
$$
The full residual variance dominates (9). Stop **before** the first bit where (9) exceeds $C>0$, or earlier by any predictable rule. For the stopped sum $T_s=\sum v_i(s)1_{\{i\ {\rm taken}\}}$ the conditional expectation of the remaining sum at every past is at most $C$. Before stopping this follows from (9) and positivity, and on a stopped path the remainder vanishes. For $k\ge1$,
$$
 E_s T_s^k\le k! C^k,\qquad E_s e^{T_s/(2C)}\le2 .                          \tag{10}
$$
Indeed dominate the power by $k!$ times the sum over nondecreasing indices. Sum the final index starting **at** the penultimate index and condition just before that penultimate bit. All retained factors through it are predictable, including ties. Peel repeatedly. This proves (10) also conditional on entry. When $C=0$ the taken variances vanish.

**Audit of the transfer with a supplied moment.** For one group $\omega_i\le\Omega$ and $q=p/(p-1)$, assume $K\ge\sup_{s\in[0,1]} E_s[(dP^V/dP_s^V)^p]$, with the appropriate held laws. For stopped $A_s^*$, (7), (10) and Hölder yield $E_0 e^{2A_s^*/(q\Omega C)}\le K^{1/p}2^{1/q}$. On the event $G$ of no failure for every $s$ the integral of $A_s^*$ dominates $I_u$ for the group. Jensen in $s$ then gives
$$
 P(I_u\ge y)\le P(G^c)+K^{1/p}2^{1/q} e^{-2y/(q\Omega C)} .                \tag{11}
$$
This version allows a separate stop at each $s$ when using the supplied density bound for the complete group. A variance bound for all prefixes without failure sets gives $P(G^c)=0$. The conditional variance of the full $S$ is unnecessary. If it is available with the same $C$ throughout $[-1,1]$ starting from a trivial past, $(\log Z_t)''=\operatorname{Var}_t S\le C$ there, hence $Z_s Z_{-s}\le e^{Cs^2}$. At $p=2$ (11) has prefactor $\sqrt2 e^{C/2}$ and rate $1/(\Omega C)$. With held data this argument bounds the product $Z_s(b)Z_{-s}(b)$ separately. An unconditioned initial record has its own density $Z_s(b)/Z_s$ and initial score. A conditional variance bound cannot price that marginal.

**Infinite reading audit.** All arguments take place at fixed finite $N,\beta,R,n$. Conditional densities are ratios of bounded positive integrals, $e^{-2L}\le dP_s/dP\le e^{2L}$ on $[0,1]$. Conditional on earlier layers, the finite-bit posteriors of bounded variables are bounded martingales. Orthogonal increments give the $L^2$ limit and conditional expectation onto the generated field by approximation with finite cylinder tests. Almost sure convergence follows also from the martingale maximal inequality applied to the tails along an $L^2$-Cauchy subsequence. Empirical averages recover the layer under every law, with the same null sets by equivalence. The end of a block adds no extra score jump. Iterate through finitely many layers. The isometry (9) follows by conditioning and adding these block identities. For (10) one may restrict the ordered sums to finite sets of indices and increase them to all bits, using the true past throughout. Exponential supermartingale inequalities pass by conditional Fatou at each layer limit. Once stopped there is no added terminal reveal.

For simultaneous $s$ take ordinary conditional kernels and reweight by the bounded $e^{sS}$. Rational parameters and continuity give common versions for the score and (9), including at layer ends. Conditional laws agree with the ordinary kernel for null-set purposes. A strict crossing of $C$ is detected on a countable dense parameter set. Thus first failures are measurable and predictable even after a completed layer. No diagonal limit in cutoff, noise or source is being used.

## 5. P · Removing the assumed inverse moment

Here the stopping record itself must be the **same map** of the data for all $s$. At fixed group entry $b$, stop before the first bit with $\sup_{0\le t\le1}r_i(t)>C$, keeping the stopping decision and the observations actually taken. The sup uses the deterministic family of posterior kernels computed on that past. It never uses the unknown sampling parameter. Denote the stopped field by $\mathcal D$. Use $P_s^b$ throughout this paragraph. For each $s$ the stopped score
$$
 W_s=E_s[S\mid\mathcal D]-E_s[S\mid b]
$$
has the taken martingale increments. There is no score for a predictable decision given the data that made it. The squared range of each increment is $v_i(s)/(p_i(s)(1-p_i(s)))\le(16/3)v_i(s)$. Conditional Hoeffding, proved by integrating the bound width-squared over four on the tilted variance twice, gives
$$
 E_s^b e^{tW_s-(2/3)t^2T_s}\le1,\qquad
 E_s^b e^{\pm W_s/(4\sqrt C)}\le\sqrt2 .                                   \tag{12}
$$
For the second inequality use Cauchy with the first at $2t$ and (10) at $(8/3)t^2\le1/(2C)$, $|t|=1/(4\sqrt C)$.

For a **fixed** $\mathcal D$-event $A$, $a(s)=P_s^b(A)>0$ unless null under every tilt. Differentiating its normalized integral and using Jensen on $A$ in (12) gives
$$
 |(\log a)'(s)|=|E_s^b[W_s\mid A]|
 \le4\sqrt C\log(\sqrt2/a(s)).
$$
Integrate the logarithmic derivative of $\log(\sqrt2/a(s))$. For $\alpha=e^{-4\sqrt C}$,
$$
 P_0^b(A)\le(\sqrt2)^{1-\alpha}P_s^b(A)^\alpha
 \le\sqrt2\,P_s^b(A)^\alpha .                                              \tag{13}
$$
This is uniform in $b$ for the reset law. Using $e^{-4|s|\sqrt C}$ instead is allowed. The proof would omit a moving-set term if the stop were changed inside the derivative.

Two consequences test circularity directly.

1. On the stopped record let $L_s^*=d(P_0^b)^{\mathcal D}/d(P_s^b)^{\mathcal D}$. Taking $A=\{L_s^*>e^y\}$ with the threshold and the **chosen** $s$ frozen throughout (13) gives $P_0^b(A)\le\sqrt2 e^{-\alpha y}$ for $y\ge0$. Thus $E_s^b(L_s^*)^{1+\xi}\le1+\sqrt2\,\xi/(\alpha-\xi)$ for $0<\xi<\alpha$. This is a derived bound and concerns only observations actually taken. No original terminal density has been bounded on the branches omitted after stopping.
2. For each fixed $s$, the event $\{A_s^*\ge y\}$ is readable from $\mathcal D$. By (10) and (13),
$$
 P_0^b(A_s^*\ge y)\le2\sqrt2 e^{-2\alpha y/(\Omega C)} .
$$
Integrate the tail and apply Jensen to the $s$ integral. With $I^*$ the sum in (7) for the taken bits, the **same** bits at both ends,
$$
 E_0^b e^{\lambda I^*}\le 1+2\sqrt2\,\lambda\Omega C/\alpha,
 \qquad 0\le\lambda\le\alpha/(\Omega C).                                   \tag{14}
$$
In fact $I^*\le\int A_s^*ds$ pathwise. This proof uses no $K_{\rm obs}$ hypothesis, stopped or complete.

## 6. C · A scale-uniform replacement for the two tests

Here is one sufficient set of hypotheses with explicit losses. The observation and $P_s$ are those of §2, including all slots at once. Use dyadic bands $2^{-k-1}<\omega_i\le2^{-k}$, $0\le k\le\lfloor\log_2 R\rfloor$. They are consecutive. Subdivide each into at most $c_0 n$ nonempty deterministic consecutive groups. A single group per band is permitted. Use the actual preceding history at each group entry. A stop is local to that group. For purposes of analysis continue the **original** sampling to obtain every later entry, even if an earlier group stopped. There is no resampling of the field.

For a group $g$ in band $k$ write $\Omega_k=2^{-k}$, $V_g$ for the observed field through its end and use (9) with $V=V_g$. In addition use
$$
 r_i^X=\operatorname{Var}_0(E_0[X\mid V_g]\mid\mathcal B_{i-}).
$$
Take $C_k=(a+b k)^2$, $a>0,\ 0\le4b<\log2$, $\alpha_k=e^{-4\sqrt{C_k}}$, and $C_k^X=a_X^2 2^k$, $a_X>0$. In each group use the common stop of §5 with $C_k$, also stopping if $r_i^X>C_k^X$. Define $G_{\rm rec}$ by **no** such failure in any group, including the variance at each entry. Assume
$$
 P_0(G_{\rm rec}^c)\le C_{n,h,\delta} e^{-\gamma_0 R}.                      \tag{15}
$$
The event may be sign-specific here. For (15) without the likelihood part use just the $X$ stop. One can instead impose separate stops for the two proofs. All group laws refer to the integrated exterior and the joint posterior. This is an assumption on the conditional projections, without a supremum over all physical outer fields.

**Proof of the implication.** Taking conditional expectations at each group entry and iterating (14) gives
$$
 E_0\exp\left(\lambda\sum_g I_g^*\right)
 \le\exp\left(2\sqrt2\,\lambda c_0 n\sum_k \Omega_k C_k/\alpha_k\right)
$$
for any $0<\lambda\le(\sup_k\Omega_k C_k/\alpha_k)^{-1}$. The sum is finite independently of $R$ by $4b<\log2$. For $X$, let $v_i^X$ be the conditional variance of its ordinary posterior increment. The second quantity in 05D1FF (13) is exactly
$$
 V_u=\sum_i\omega_i^2
 \left(\frac{\operatorname{Cov}_0(X,x_i\mid\mathcal B_{i-})}{4p_i(0)(1-p_i(0))}\right)^2
 \le(16/3)\sum_i\omega_i^2 v_i^X.
$$
On taken bits in a group, (10) gives
$E_0^b e^{\lambda V_g^*}\le(1-(16/3)\lambda\Omega_k^2 C_k^X)^{-1}$
when the subtracted number is below one. Here $V_g^*$ means that group's contribution to $V_u$ on taken bits. Choose it at most $1/2$ and use $-\log(1-x)\le2x$. Since $\sum_k\Omega_k^2 C_k^X<\infty$, the total stopped exponential is again at most a fixed base to the power $n$. Entry tower arguments use the original filtration, in which previous stopped costs are known.

On $G_{\rm rec}$ these sums are the complete $I_u,V_u$. Add (15) to their tails. Since $H=\sum_i\omega_i\Delta E_0[X\mid\mathcal B_i]$ with the difference taken from the previous posterior, conditional Hoeffding gives $E_0\exp(\pm H-V_u/8)\le1$, hence
$\Pr(|H|\ge y)\le\Pr(V_u\ge y)+2e^{-7y/8}$. Equation (8) gives the other tail. This proves (2) for $|H|,[D]_+$, and (3). The proof uses no insertion of $G_{\rm rec}$ into a product of conditional expectations.

For an actual common **field** event take $\bigcap_u\{[B_u]_+<R\}$ and, if cuts are used, intersect with $G^-$. The union cost is at most $2^n M_*^n e^{-\gamma R}+nq_c$ with adjusted constants. Integrate (2) at slope $0<\lambda'<\gamma$ on this event to get $P[1_G e^{\lambda' B_u}]\le D_*^n$. With $\theta=\lambda'/(1+\lambda')$, Hölder and $P e^{-D}\le1$ give $P[1_G e^{\theta H}]\le D_*^{n/(1+\lambda')}$. Maximize over all signs using a sum of exponentials. Since $d|u_i|\ge2R^5/c_{h_i}$, this yields the linear bound
$$
 P\!\left[1_G\exp\!\left(\sum_i (2\theta/c_{h_i})R^5
 \left|\overline{Q_{ij,W}\psi_{h_i}(z_i)}\right|\right)\right]\le D_{**}^n .
                                                                            \tag{16}
$$
A set of favorable noisy readings is never substituted for this field event. With zero failure almost surely, the exponential bounds before adding (15) extend through every height and the uncut $H,D,B_u$ admit the indicated small fixed exponents without deletion.

### The other (15), the linear polynomial test in 05D1FF

The $X$ part alone gives an alternative input for that test. Take $Y=\sum_i\epsilon_i a_{h_i}\psi_{h_i}(z_i)$, initially $a_h=1/c_h$. The weighted ordinary posterior at radius scale $R$ is $32dR$ times the averaged projection of $Y$. The $X$ argument alone gives a common retained exponential for its absolute value by (2), with a fixed positive slope. For other fixed positive weights first maximize over signs and then rescale by the largest weight ratio.

Apply this result at **the same level** with $\delta/2$, so $R'=\lfloor R/2\rfloor$. A probe $0\le F\le1$ on the joint layers $R,R+1,R+2$ is outside every smaller ball since $2R'-1<R$ and the centers are separated. Thus $P[YF]=P[F\overline{P[Y\mid\mathcal F'_j]}]$. For $p=PF$ use Jensen under $F\,dP/p$ with the retained variable set to zero on the deleted set. Since $R/R'\le3$, this costs $C n+C'\log(1/p)$ after multiplying the conditional expectation by $R^5$. The omitted absolute cost is at most $C_a n R^5 C_{n,h,\delta/2}e^{-\gamma R'}/p$. For $p_+=P^+F\ge e^{-\kappa R}$ choose $\kappa<\min(12,\gamma/2)$. The transfer $|p-p_+|\le nq_c$ and the mixture bound on the covariance difference $O_a(n^2q_c)$ are negligible after scaling and dividing by $p_+$. As $PY=0$, eventually
$$
 R^5|\operatorname{Cov}_{P^+}(Y,F)|
 \le p_+\big(C n+C'\log(1/p_+)\big).                                      \tag{17}
$$
This includes every invariant polynomial of degree at most $36L_f$ per link with $4e^{24\beta}(1+1/(24\beta))^{-L_f}\,24\beta\le R^{-12}$ in 05D1FF (15)–(16). The proof covers even bounded measurable probes on the three layers. It does not establish the variance hypothesis from the polynomial test. For the unweighted site in a single slot, the outer band $X$ budget asks for projected variance of order $R^{-10}$ because $d|u|\asymp R^5$. The $S$ test concerns the entire signed filled core.

### Pricing the common bad event

A direct proof of (15) under $P_0$ needs no transport. Here is a sufficient alternative with the cost of changing measures explicit. For the group, under $P_s^b$, suppose the probability of **any** crossing $r_i(s)>C_k/2$ along the original continuation, averaged over ordinary incoming histories $b$, is at most
$$
 C_{n,h,\delta}\exp(-\gamma_1 R/\alpha_k)                                  \tag{18}
$$
at each grid parameter specified below. For $X$ assume an ordinary bound $C_{n,h,\delta}e^{-\gamma_1 R}$ per group for any crossing. A power loss from $\alpha_k$ matters when $C_k$ grows. For bounded $C_k$ a fixed exponential rate under the moving reset laws suffices.

For a fixed past put $M_s=E_s[S\mid V_g]$. Then $|M_s|\le L$, $|M_s'|=\operatorname{Var}_s(S\mid V_g)\le L^2$. Differentiate $E_s[M_s^2\mid\mathrm{past}]-(E_s[S\mid\mathrm{past}])^2$. In the first term differentiating the integrand and the law costs at most $2L^3+2L^3$. The derivative of the squared mean costs at most $2L^3$. Thus $|\partial_s r_i|\le 6(1+L)^3$ simultaneously. Use a grid containing 0 and 1 of mesh at most $\min(1,C_k/(12(1+L)^3))$. It has $O_a(1+L^3)$ points, polynomial in $R$ at fixed tuple. No union over the number of bits is used.

At the first common variance stop in the group at least one grid value exceeds $C_k/2$. For a fixed grid value the event of that witness **at the stop** is in $\mathcal D$. Apply (13) at that grid value and Jensen in the ordinary entry distribution. Its ordinary probability is at most $\sqrt2(C_{n,h,\delta})^{\alpha_k}e^{-\gamma_1 R}$. The stop caused by $X$ is priced directly. The union over the grid, $O(n(1+\log R))$ groups and if desired $2^n$ signs fits (15) at a reduced rate. This argument requires control of an entire history under the indicated reset law. Marginal rarity at each bit or a bound under the wrong incoming distribution gives no such union.

At an empty entry the first projected variance is deterministic. If it exceeds the budget the whole group stops at once. For a single group covering everything it equals $\mathcal I_{\mathcal F_0}(s)$ at parameter $s$. With groups it is the variance projected to the **first group end**. Grouping changes that question and still needs the same check at every later random entry. Neither (13) nor the grid proves (15) or (18) for Wilson.

## 7. P · Two checks on lost tails and a comparison to 604324

**Rare observation with a cost invisible to the stopped record.** Take an independent flag of probability $\pi=e^{-2R}$ and $S=\pm R^2$ equiprobably. First recover the flag by repeated noisy bits with probabilities $1/4,3/4$. Next, on the flag, recover the sign by the same channel, and off the flag send independent fair bits. This can be made the first layer, with later layers uninformative. Take $X=0$. For every $s$ the flag is unchanged by the tilt. In the flag stage the projected residual is exactly the posterior flag probability times $R^4\operatorname{sech}^2(sR^2)$. Stop commonly at budget one. Under $P_0$ the maximal inequality for the nonnegative posterior flag martingale gives failure probability at most $R^4\pi$. On a true flag the threshold is crossed before any sign readings almost surely. All observations retained by this rule have the same law for all $s$, including the continuation off the flag. Hence $K_{\rm stopped}=1$.

The completed record has likelihood one off the flag and $e^{\pm R^2}/\cosh(R^2)$ on it. The same endpoint is reused by every radius. For either tilt sign on the adverse half of the flag, $D\ge 2R^2-\log 2$. For **every** fixed $p>1$,
$$
 K_{\rm obs}(1,p)\ge\tfrac12 e^{-2R}\exp((p-1)(2R^2-\log2))\longrightarrow\infty .
$$
The clipped tail passes, and the true uncapped moment diverges. This disproves the supposed need for any fixed full inverse exponent in the stopped method. If instead $\pi=e^{-\sqrt R}$ and $S=\pm R$, then $\mathcal I_{\rm obs}(s)\le R^2e^{-\sqrt R}$ at every $s$ while $P(D\ge R)\ge e^{-\sqrt R}/2$. Even vanishing observed Fisher and TV cannot replace the bad-history price. These are channel examples, with no identification as Wilson configurations.

**Actual single-origin comparison.** In 604324 (1) let $z_u=Q_{R,W}e^{u C_1}$, $a_u=Q_{2R+1,W}e^{u C_1}$, $M_u=\sup_W a_u$ and $Z_1=P e^{u C_1}$. Its test requires, off $C_{h,\delta}e^{-\gamma R}$,
$$
 |P[\psi_h(z_1)\mid\mathcal F_0]|\le J_s R^{-5},\qquad
 -\log f_{0,1}\le J_t-\log(M_u/Z_1)
$$
for both signs. $\log(M_u/Z_1)\ge0$ because $M_u\ge Z_1$. A moment at a fixed slope gives ordinary exponential tails in height. At fixed height it gives no $e^{-\gamma R}$ improvement. Equations (15)–(17) here do not give this supremum or this fixed-height assertion. Conversely the stronger test would transfer to (16) and the signed retained estimate by the tower and Jensen as in 604324 §2. Its exact-link prefix range budgets $O(R^{-11}),O(R^{-1})$ in (14) there include that stronger concentration objective.

The two pins of 604324 §5 distinguish an adjacent-layer detector $F_w$ using many stencils. In its notation $L_p$ copies, $B_p\le12L_p$ pins, $D_*=72\beta B_p+L_p\log3$ and $\eta_p=e^{-L_p v/2}$. Deletion of mass $p<e^{-D_*}/4$ leaves two backgrounds with row values $\ge1-2\eta_p$ and $\le2\eta_p$ for the same normalized indicator. With $L_p$ of order $R/\log^2 R$ and $v$ of order $\beta^{-2}$, $D_*=o_\delta(R)$ and $L_pv\to\infty$. Thus uniform contraction on every adjacent test is still obstructed. The indicator depends on the background and uses nearby copies. It need not equal either central score of (9). A range over exterior pairs is also different from the posterior variance at a known ordinary prefix. The high-temperature proof in 604324 §7 uses $18\tanh(2\beta_0)<1$ and does not extend down this schedule in $a_m$.

### 7.1 P · Audit of the new posterior-energy note

I checked `DOCS/SKYDIVE_POSTERIOR_ENERGY_REDUCTION_20261227.txt`, lines 4–20, SHA-256 `12D71C348A70CD4B7975D1A3D891F7E968A3C79B396CCDAE4864E479CAFE37B5`. Use $b_s=\Omega C_s/4$ locally, distinct from the held entry $b$. For a general $[0,1]$-valued reveal, conditional covariance with $S$ equals that with $M_i-M_{i-1}$ since the reveal is measurable at $i$. Cauchy and variance at most $1/4$ give $U_i^2\le v_i/4$. Equality of the binary regression formula in §4 requires the binary filtration used there. The note's induction on the tail sum is valid by telescoping powers and pulling out the predictable factor. The proof of (10) extends it to the ordered infinite readings.

For each $s$ separately, let $\theta_s$ record all observations taken before its first excess, and $B_s^{\rm fail}$ denote failure. **First** differentiate the original predictive means. **Then** split $A_s=A_s^*+A_s^{\rm rem}$ at this predictable stop. $A_s^*$ is measurable in $\mathcal D_s=\mathcal B_{\theta_s}$, with the stop decision included. The remainder vanishes off $B_s^{\rm fail}$. The $s$-dependent indicators are jointly measurable by the conditional kernels of §4 and countability. When the threshold depends on $s$, require a Borel threshold. There is no derivative of an indicator in this decomposition. In particular one uses
$I_u\le\int A_s^* ds+\int A_s^{\rm rem} ds$.
For a moving stop one may not identify the first integral with the squared change in the predictions of a single stopped experiment.

Put $D_p^*(s)=(p-1)^{-1}\log E_s[(dP_0^{\mathcal D_s}/dP_s^{\mathcal D_s})^p]$ at the fixed entry. With $1/p+1/q=1$,
$$
 E_0 e^{\lambda A_s^*}
 \le \exp(D_p^*(s)/q)(1-q\lambda b_s)^{-1/q},
 \qquad q\lambda b_s<1 .                                                   \tag{19}
$$
This follows from $E_s(A_s^*)^j\le j! b_s^j$ and Hölder on the stopped marginal alone. Integrate in $s$ by Jensen. Entropy transport gives
$E_0 A_s^*\le2 b_s(D_1^*(s)+\log2)$ by Jensen on the density-adjusted exponential at $1/(2b_s)$. The zero budget case has zero taken energy.

For integer $m\ge2$ (a moment multiplier here), $q=mk$, $p=q/(q-1)$, the calculation on line 20 gives
$$
 E_0(A_s^*)^k
 \le e^{D_p^*(s)/(mk)} b_s^k ((mk^2)!)^{1/(mk)}
 \le e^{D_p^*(s)/(mk)} (e m b_s)^k(k!)^2 .                                \tag{20}
$$
Indeed group the factorial into $k$ runs of length $mk$, bounding run $i$ by $(imk)^{mk}$, then use $k^k\le e^k k!$. If $D_p^*(s)\le d_0 n+d_1 k^2$ this gives prefactor $e^{d_0 n/m}$ and base $e^{1+d_1/m}m\sup b_s$ for the squared factorial. KL alone does not entail that divergence hypothesis. Also, a squared factorial for the **$k$th energy moment** gives a square-root exponential tail in general. Substituting $2k$ here leaves $((2k)!)^2$, which does not pay (3). A constant $q$ in (19), or the common-stop proof, gives the ordinary exponential needed for (3).

### 7.2 P · How much stopped Rényi transport is really available

For a common group stop, or any fixed stop satisfying the same conditional remaining-bracket budget at **every interpolating parameter**, §5 proves, for $0<p-1\le\alpha/2$,
$$
 D_p^*(s)\le \frac{\log(1+\sqrt2(p-1)/(\alpha-p+1))}{p-1}
 \le 2\sqrt2/\alpha .
$$
Thus $m=\lceil1+2/\alpha\rceil$ pays (20) with prefactor $\le e^{\sqrt2}$, base $e m\Omega C/4$. The $q=m$ choice pays (19) in a single group. For many groups (14) avoids accumulating the constant factors. With $C_k$ of §6 the base in (20) is summable over bands per slot. These are usable uniform stopped estimates **conditional on the failure accounting**. When $C$ is very large, $1/\alpha=e^{4\sqrt C}$ is expensive. A bound constant only at the fixed terminal parameter does not justify (13) along the intervening path.

To see the last problem on the very flag experiment of §7, use budget one, $s=1$ only and $M=R^2$. The projected variance during flag recovery is at most $M^2\operatorname{sech}^2 M<1$ eventually. On the flag let $p_-$ be the posterior probability of the unfavorable sign under $P_1$. Initially its odds are $e^{-2M}$. Each noisy sign observation multiplies these odds by 3 or $1/3$. Conditional on the unfavorable sign they tend to infinity almost surely by the law of large numbers. They must cross $4M^2p_-(1-p_-)>1$ for large $M$ since they cannot jump over the entire interval. At the first such past $p_-\ge1/(4M^2)$. On that stopped record the inverse likelihood is
$$
 \cosh(M)\big(p_- e^M+(1-p_-)e^{-M}\big)\ge e^{2M}/(8M^2).
$$
The event has ordinary probability at least $\pi/2$. Thus **even the separately stopped** $p$-moment at $s=1$ is at least $(\pi/2)(e^{2M}/(8M^2))^{p-1}$. The moving stop is valid for (19) and (20), but a small fixed-order divergence does not follow. In this example the joint stop has divergence zero.

For a fixed terminal $s$ there is an intermediate choice. Stop on the sup over $[0,s]$ instead of $[0,1]$. In (13) freeze that stopped map throughout differentiation on $[0,s]$, obtaining $\alpha_s=e^{-4s\sqrt C}$. This permits different terminal maps without differentiating a moving map. Any price of subsequent missed energy must use the stop actually chosen.

### 7.3 P · Averaged failures at polynomial cost

Let $\eta_s=P_0(B_s^{\rm fail})$, $L_{\rm osc}=\operatorname{osc}S\le32V_0$ and $b_{\rm all}=\Omega L_{\rm osc}^2/16$. The unconditional remaining variance is bounded by $L_{\rm osc}^2/4$ for every past. Thus $E_s A_s^4\le24 b_{\rm all}^4$. Two applications of Cauchy, first under $P_0$ on the failure set, then under $P_s$ for $E_0 A_s^2$, verify the proposed bound $24^{1/4}b_{\rm all}K_s^{1/4}\eta_s^{1/2}$ with the complete-record second inverse moment $K_s$. The remainder generally cannot be evaluated on the stopped marginal.

One can avoid the exponential price of $K_s$ altogether in this step. Suppose the **log** of the complete inverse likelihood is bounded above by $w$ on the group. Always take $w=L_{\rm osc}$ for the reset tilted experiment. Section 9 gives a smaller physical choice. By (10) without stopping, $P_s(A_s>t)\le 2e^{-t/(2b_{\rm all})}$. Therefore
$$
 E_0 A_s^{\rm rem}
 \le\int_0^\infty \min(\eta_s,2e^{w-t/(2b_{\rm all})})\,dt
 =2 b_{\rm all}\eta_s(1+w+\log(2/\eta_s)).                                 \tag{21}
$$
Use the continuous value zero at $\eta_s=0$. This only costs the **logarithm** of the crude likelihood bound. Concavity allows replacement of $\eta_s$ by its average $\bar\eta$ after averaging over parameters and ordinary entrance histories, with common $w,b_{\rm all}$. Markov at one prices a total remainder exceeding one by the sum of (21) over the groups. With $w\le32V_0$ and $b_{\rm all}\le64\Omega V_0^2$ the price is at most
$$
 256 c_0 n V_0^2\,\bar\eta(1+32V_0+\log(2/\bar\eta))
$$
when $\bar\eta$ bounds each group's average. At fixed tuple, $V_0=O(nR^5)$, so $\bar\eta\le C_{n,h,\delta} e^{-\gamma_0R}$ pays a reduced exponential rate. No union over bits is needed. On the remaining event allow an additive one in the energy threshold. The first moment in (21) does not pay the uncapped exponential on failures.

There is also a direct bridge from **averaged ordinary moving-stop failures** to the common rule. Use threshold $C_k/2$ for measuring those failures. Whenever a group has any crossing of $C_k$ at any parameter, the same past has residual above $C_k/2$ on an interval of length at least
$\ell_k=\min(1,C_k/(12(1+L)^3))$ in $[0,1]$ by §6, up to endpoints. A preceding stop already counts as failure. Hence the ordinary common failure probability is at most $\bar\eta/\ell_k$ per group by Fubini. This pays the simultaneous event in (15) at polynomial cost from an averaged exponential input with slack in the threshold. For the $X$ failure use the direct ordinary estimate. This route needs neither terminal nor moving stopped Rényi estimates as assumptions.

### 7.4 P · Explicit factorial base through the clipped order

For example choose $\lambda_I=(\sup_k\Omega_k C_k/\alpha_k)^{-1}$ and $\lambda_V=3/(32\sup_k\Omega_k^2 C_k^X)$. Put
$$
 L_I=2\sqrt2\,\lambda_I c_0\sum_k\Omega_k C_k/\alpha_k,\qquad
 L_V=(32/3)\lambda_V c_0\sum_k\Omega_k^2 C_k^X.
$$
Use the infinite band sums here. Under (15) the two stopped exponential bounds are $e^{nL_I},e^{nL_V}$. The direct thresholds $H\ge y/2$, $D\ge y/2$ in §6 and (8) yield (2) for $[B_u]_+$ with
$$
 c=\min(\lambda_V/2,7/16,3\lambda_I/64,1/4,\gamma_0/2),\qquad
 M_*=e^{L_I}+e^{L_V}+5 .
$$
Indeed the two failure terms together are eventually at most $e^{-\gamma_0R/2}$, and the two exponential inequalities contribute at most $3e^{-cy}$. The averaged remainder version with threshold one adds at most a factor $e^{\lambda_I}$ to the $I$ prefactor if the good energy alone has that same exponential bound, and uses the reduced exceptional rate. At cut error $\le1$ and $P(G^+)\ge1/2$, $P^+(T_u\ge y)\le2e^c M_*^n e^{-cy}$ for $0<y\le R$ with $T_u$ the variable in (3). Integration gives the explicit choice
$$
 A_*=2e^c M_*,\qquad B_*=\max(1,4/c^2).
$$
This costs a single onset independent of the dyadic order. It requires the projected inputs of §6 or their stated replacements.

### 7.5 P · Amended line 22 and a budget for the untruncated post-stop energy

The line-22 snapshot of `DOCS/SKYDIVE_POSTERIOR_ENERGY_REDUCTION_20261227.txt` had SHA-256 `38FA14F2C3959D2C8392492ED1B41F2ADCB13B9A6420388A9D387AFA4D7CE32A`. The correction on that snapshot is valid. For fixed integer $m\ge2$, $p=m/(m-1)$ and $b_s=\Omega C_s/4$,
$$
 E_0(A_s^*)^{2k}\le
 e^{D_p^*(s)/m} b_s^{2k} ((2km)!)^{1/m}
 \le e^{D_p^*(s)/m}(4m^2 b_s^2)^k(k!)^2 .                                  \tag{22}
$$
Group $2k$ runs of length $m$ to get $((2km)!)^{1/m}\le m^{2k}(2k)!$. Jensen integrates the estimate for the parameter-averaged good energy when the prefactor and base are uniform. This is an alternative to exponential Markov. For a common stop use $m=\lceil1+2/\alpha\rceil$ independent of $k$, getting prefactor $\le e^{\sqrt2}$ and base $m^2\Omega^2 C^2/4$. This is noncircular for that stopped variable. With the weaker late-band budgets of §6, $m$ may vary by band and grow with its index. For a single fixed $m$ across all bands this argument needs bounded $C$ or another divergence bound. Applying (14) and the tower before taking moments avoids multiplying a fixed prefactor once per band.

For the uncapped remainder, still under the full log bound $w$ of (21), put $\ell_\eta=w+\log(2/\eta_s)$. Conditional on failure the tail comparison in (21) is dominated by $2 b_{\rm all}(\ell_\eta+E)$ with $E$ a unit exponential. For every $k\ge1$ this gives
$$
 \|A_s^{\rm rem}\|_{2k,0}
 \le 2 b_{\rm all}\,\eta_s^{1/(2k)}
       \big(w+\log(2/\eta_s)+2k\big).                                      \tag{23}
$$
Indeed $\|E\|_{2k}=((2k)!)^{1/(2k)}\le 2k$. This estimate also holds for the parameter integral with $\eta_s$ replaced by its average, by using the joint law of a uniform parameter and the observations, then Jensen. Include ordinary entry histories in this joint law. The right side is increasing in $\eta_s$ on $(0,1]$. Sum the bounds for different groups in $L^{2k}$.

At 604324 scaling, $b_{\rm all}=O(n^2\Omega R^{10})$. Section 9 gives $w=O_\delta(nR^3\beta^{2/3})$ for exterior records. With failure allowance $e^{-\gamma R}$ the displayed **price** at a dyadic $k$ comparable to $R$ is still of polynomial order up to $R^{13}\beta^{2/3}$ in the outer band, against a required $O(k)$ norm. Taking $\beta=\Theta_\delta(\log R)$, an averaged allowance $\le C_{n,h,\delta}e^{-a_0 R\log R}$ with $a_0>24$ suffices for all $1\le k\le R$ at once. Indeed after an onset replace $a_0$ by any $a'\in(24,a_0)$. The factor $e^{-a'R\log R/(2k)}/k$ increases up to $R$, where it equals $R^{-1-a'/2}$. The remaining bound divided by $k$, summed over groups using $\sum\Omega_k\le2$ across bands, is $O_{n,h,\delta}(R^{12-a'/2}\beta^{2/3})=o(1)$. With only $w=O(nR^5)$ take $a_0>28$. These thresholds suffice for this estimate and have no asserted necessity. The joint failure allowance of (15) alone does not give them.

For example if the summed right side in (23) is $\le U k$, the contribution to the $2k$ moment is $\le(e^2 U^2)^k(k!)^2$. Combine norms with (22), or use $(x+y)^{2k}\le 2^{2k-1}(x^{2k}+y^{2k})$. If needed, (8) transfers to $(D)_+$ at this order by integrating its two tails, at a cost of $(32/3)^{2k}$ on the $I_u$ moment plus $2^{2k}(2k)!$. The $X$ estimate requires its own failure accounting. For the final score one can instead bound $|B_u|\le3L$ deterministically on failures. A probability $\le C_{n,h,\delta} e^{-a_0 R\log R}$ with $a_0>8$ then suffices for its uncapped $2k$ moments through $k\le R$ by the same calculation using $R^5$. For a full exponential on the failures, a sufficient crude bound is $P(\mathrm{failure}) e^{3\lambda L}\le M_*^n$. None of these stronger prices is implied by exponential rarity at rate $R$. For the requested **capped** (3), §7.4 already pays failures at that rate. No post-stop untruncated moment assumption is required there.

### 7.6 P · Exact tail-minimum price and the largest dyadic order

For $A\ge0$, $P(B)\le\eta\le1$, $P(A>t)\le K e^{-a t}$, $K\ge1$, $a>0$, take $\eta>0$ and $\ell=\log(K/\eta)$. The zero-mass case is immediate. For $r=2k$ the proposed sharper formula is correct,
$$
 E[A^r1_B]\le r\int_0^\infty t^{r-1}\min(\eta,K e^{-at})\,dt
 =\eta\,r! a^{-r}\sum_{j=0}^r \frac{\ell^j}{j!}
 \le \frac{\eta}{2}\left[(4(\ell/a)^2)^k+(16/a^2)^k\right](k!)^2 .
$$
The integral is $\eta E[(\ell+E)^r]/a^r$ with the unit exponential from (23). Expand the power for equality, or apply convexity to the two terms and $(2k)!\le4^k(k!)^2$ for the final bound. Here $K=2e^w$, $a=1/(2b_{\rm all})$. The shifted-exponential norm bound in (23) preserves a useful $1/k$ when comparing the translation term with $(k!)^{1/k}$. The last displayed simplification loses it.

Strictly, 604324 (1) and (14) have **no dyadic order binder**. The finite dyadic test applied to those observables is 05D1FF (3), repeated in (3) here. The final $k_*=2^{\lfloor\log_2 R\rfloor}$ satisfies $R/2<k_*\le R$ and $R<2k_*\le2R$. For $2k\gg\ell$ the truncated sum can be of order $e^\ell$, leaving $\eta e^\ell=K$. For example when $2k\ge2\ell$ at least half that mass is present by Markov on a Poisson variable of mean $\ell$. Even in the opposite regime $\ell\gg2k_*$ the last summand alone makes the **bound's** $2k_*$ root at least $\eta^{1/(2k_*)}\ell/a$. With $\eta=e^{-\gamma R}$ the rarity factor is between $e^{-\gamma}$ and $e^{-\gamma/2}$. Thus the large surface allowance and full bracket range still defeat this numerical certificate. No lower bound on the actual missed moment follows. With a cap of $R$ one instead spends at most $\eta R^{2k}\le(2k)!\gamma^{-2k}$ for $\eta\le e^{-\gamma R}$. A tuple-dependent coefficient is absorbed by halving the rate after the onset.

## 8. S and P · Interacting laws, cut retention and the full tilt obstruction

At a fixed held law $\mu$ take $W=e^{sS}$, $Z=\mu W$, $Q=W\mu/Z$. Let $\eta=\mu(G^c)<1$, $\eta_Q=Q(G^c)$ and $Z_G=\mu[W\mid G]$. Then
$$
 \eta_Q\le (\mu(W/Z)^p)^{1/p}\eta^{1-1/p},\qquad
 \log(Z/Z_G)=\log(1-\eta)-\log(1-\eta_Q).
$$
The first moment factor here is **forward**. The $K$ of (11) is inverse. For the fully observed law, using $Z_s=\mu e^{sS}$ in this paragraph,
$$
 K_{\rm fw}=Z_{ps}/Z_s^p,\qquad K_{\rm inv}=Z_s^{p-1}Z_{-(p-1)s}.
$$
These use a single base throughout. Deterministic shifts of $S$ cancel. Recentring the linear site score moves $H$. In particular one cannot subtract a different center from each conditional site and leave the score unchanged. For any held random variable $Y$ with mean $m$ the shift upon retention has absolute value at most $\eta^{1-1/p}\|Y-m\|_{p}/(1-\eta)$ by integrating over the removed set. Clipping the centered variable into $[0,R]$ and exponentiating at $\lambda\ge0$ costs at most $\eta(e^{\lambda R}-1)$ for the change of law plus $\lambda e^{\lambda R}$ times this shift by the Lipschitz bound. The partition still needs the log identity.

### The physical event that can be paid

Here is the relevant part of [4892D5 §3](SKYDIVE_WILSON_EXTERIOR_RETENTION_AND_RING_TESTS_20261227_4892D5.md) with the held cases separated. For each test cube of §2 under the torus, or with the exact first layer and/or exterior beyond $2R+1$ fixed, freeze all remaining links off its free links. No source reads a free link. The resulting conditional law is exactly the ordinary Wilson kernel for **every** real tilt and every exterior. At most $32(k_c+1)^3$ links are lost to fixing the first layer, by its eight hyperplanes. Omit touching test faces at charge cost $O(k_c^3)$. For an inner kernel at radius $R+j$ with $W\in G^-$ the free part is the cube intersected with the ball, a rectangle in the lifted coordinates. Fully fixed faces use at most $K_Ds_c/\beta$ out of the doubled threshold, by nonnegativity. Partly fixed faces number $O(k_c^3)$. Entirely frozen cubes already pass. This proves the needed slack for $G^+$ within that inner kernel.

For either geometry only $O(k_c^3)$ faces cross the free set, each costs at most $4\beta$ in log weight and normalization at most doubles the price. Hence any two such kernels have density ratio at most $e^{w_B}$, $w_B=O(\beta k_c^3)$. Mixing one over the ordinary torus exterior compares to its free-link marginal. For the remaining set $J$ of fully free test faces the inspected `joint_moment` declaration gives
$$
 P\exp[(\beta/48)\sum_{p\in J}D_p]\le \exp[(8+6\log50)|J|/6]
$$
at $4\mid N$, $0\le\beta\le N$. Markov and the comparison give failure probability $\le\exp[-4s_c+O(\beta k_c^3)]\le e^{-2s_c}$ since $\beta/k_c\to0$. These bounds hold for every fixed exterior of the explicit kernel in the indicated domains. They hold for a torus $G^-$ test and the $G^+$ tests just described. The union uses at most $n(4R+1)^4$ cubes. The free-cube projection of either density ratio between the ordinary and tilted laws with the same held data is itself $\le e^{w_B}$ by mixing the same family of kernels. Its second moment against the denominator law is at most $e^{w_B}$. Even a projected Hölder test works at this scale, with a reduced exponential rate if necessary.

This proves the retention claims of §2. Use the log identity once per inner factor with both losses $\le q_c$ on $G^-$, and once for the torus with both losses $\le nq_c$. For the site mean the width 32 costs $32q_c$ per row. These are the three terms in the error of §2. If the entire first exterior $\mathcal F_0$ is held the event is already decided. Arbitrary noisy histories distributed throughout a cube do not have the stated free-cube geometry. In particular the charge event and the bad projected-variance event have different definitions. There is no inclusion proved in either direction.

### Why the full $K_p$ is too expensive

This calculation applies to the full torus and to conditional experiments leaving the enlarged cores free. In particular it applies given joint exteriors, first layers, outer data, exterior readings and positive-mass collar restrictions. Require that any conditioning or weight factor read no links in the disjoint core cubes enlarged by one in each direction. Inside those cubes use the ordinary Wilson conditional law before the new tilt. The upper and lower estimates are uniform over such exterior mixtures. For a single inner kernel use the single slot only.

Let $\widetilde S$ omit deterministic centering and $\widetilde Z_t=\mu e^{t\widetilde S}$. On each lifted core enlargement choose diagonal fields with angles
$$
 \theta_0=0,\quad \theta_1=-(-1)^{x_0}\pi/4,\quad
 \theta_l=-\operatorname{sgn}(t)\epsilon_i(-1)^{x_0}\pi x_k/2
$$
and remaining angles zero. For $t\ne0$ the electric and the two magnetic angles in the order $A,B,C$ are $(-1)^{x_0}(\pi/2)(1,-\operatorname{sgn}(t)\epsilon_i,\operatorname{sgn}(t)\epsilon_i)$. This includes $k=1$ since $\theta_1$ is independent of $x_l$. Hence $E_{h_i}=16\operatorname{sgn}(t)\epsilon_i$. A radius $1/R$ operator neighborhood of each required link costs at most $24\beta+\log(3\pi^3/8)+3\log R$ in negative log probability. Indeed the conditional density is $\ge e^{-24\beta}$ against Haar, and the ball has mass at least $8/(3\pi^3 R^3)$ by integrating $(2/\pi)\sin^2 x$ up to $1/R$. The four length-ten and four length-eight traces change by at most $144/R$ total. Successively condition at at most $12nd$ links. This checks the signs and constants in [5E7040 §8](SKYDIVE_PROJECTED_WILSON_LIKELIHOOD_20261227_5E7040.md) and gives
$$
 0\le16|t|V_0-\log\widetilde Z_t
 \le144 |t| V_0/R+12nd[24\beta+\log(3\pi^3/8)+3\log R].                    \tag{24}
$$
Thus for fixed $s\ne0,p>1$, with fixed head constants,
$$
 \log K_{\rm inv}=32(p-1)|s|V_0+O_{p,s}(nd(\beta+\log R)),\qquad
 0\le\log K_{\rm fw}\le O_{p,s}(nd(\beta+\log R)).
$$
These leading statements do not take $s$ to zero jointly with the cutoff.

For a forward lower bound let $U=\sum_{i,x\in Y_i}|E_{h_i}(x)|$. The unit quaternion inequality $|\operatorname{Im}A|^2\le D_A$ and $2ab\le a^2+b^2$ give $|E|\le4(2D_A+D_B+D_C)$. At most weight 8 lands on one face across the sum, including translated magnetic overlaps. Compare the free enlarged cubes to the ordinary torus as above, with $O(nR^3)$ crossing faces, to obtain
$$
 \log\mu e^{\beta U/384}\le(8+6\log50)nd/2+O(n\beta R^3).
$$
In particular $\mu U=O(nd/\beta+nR^3)$. By (24), $E_{Q}U\ge(16-o(1))nd$ at fixed nonzero $s$, since the event $U<(16-\epsilon)nd$ loses at least $\epsilon nd |s|\min_i|u_i|$ relative to the maximum. The entropy inequality at $\beta/384$ and Jensen on the density powers now give
$$
 \frac{\log K_{\rm fw}}{p-1}\ge\mathrm{KL}(Q\Vert\mu)
 \ge(1/24-o(1))nd\beta,\qquad
 \frac{\log K_{\rm inv}}{p-1}\ge\mathrm{KL}(\mu\Vert Q)
 \ge(16-o(1))|s|V_0 .
$$
For the last bound use $\log\widetilde Z_s-s\mu\widetilde S$. The KL lower bounds work for any $p>1$ even when it varies.

For the global ordinary cut at either threshold there is also a lower bound $e^{-O(s_c)}$ on its failure probability. Force $\lfloor K' s_c/(2\beta)\rfloor+1$ disjoint 01 faces in one cube to deficit greater than 2 with $K'=K_D$ or $2K_D$. Even offsets provide at least $k_c^4/16$ faces eventually sufficient as $\beta\to\infty$. Put one link within $1/16$ of $-1$ and three within $1/16$ of 1 per face. The same one-link floor proves the claim. Therefore even varying $p$ cannot make the full forward Hölder price $\exp((1-1/p)(\log\eta+\log K_{\rm fw}/(p-1)))$ useful here. The lower bound on $\eta$ is for the ordinary torus event, without imposing arbitrary data that already force it. The successful local comparison uses the correct smaller marginal.

## 9. P · Projected physical costs and a full-variance obstruction on these cores

For the uncut record, [05D1FF §4 (7)](SKYDIVE_WILSON_DYADIC_SIGNED_MOMENTS_AND_SWAP_COST_20261227_05D1FF.md#L115) gives
$$
 \operatorname{osc}_{W}\log\prod_i Q_{i0,W} e^{s u_i C_i}
 \le w=C_0 nR^3\beta^{2/3},\quad s\in\mathbb R.                             \tag{25}
$$
This is the earlier paper bound from the source-free collar and the exchange with tree gauge, independent of the tilt strength. A self-contained weaker bound $w=O(n\beta R^3)$ follows immediately by counting crossing plaquettes on the radius-$R$ balls as in §8. Both suffice for the exponent thresholds above. The product averages to $Z_s$. Any prefix, stopped subrecord or group between two such exterior readings has density equal to a conditional average of the same positive product divided by another such average, after resetting at entry. This follows by conditioning first on the exact exterior and the independent observation noise. Thus **both** log ratios are $\le w$, including after reset. The same reasoning applies on an exterior held fiber with the free balls intact. With $G^+$ held one can use the same first-ball bound since $G^+$ is exterior there. A kernel at another radius need not have the same cut Markov property.

In particular $D_p^*\le w$ in either direction for all $p>1$. This is a real physical cap, too large for a uniform constant. In (22) its substitution gives $e^{w/m}$, already excessive at $k=1$ with fixed $m$. Increasing $m$ to order $w$ would instead put $w^2 b_s^2$ in the factorial base. At $k=1$ the crude majorant $4m^2 b_s^2 e^{w/m}$ is minimized in the continuous range $m\ge2$ at $m=w/2$ for $w\ge4$ and there equals $e^2 w^2 b_s^2$. This is the failure of the **price**, without a lower bound on the actual observed divergence. In contrast, the common-stop price in (22) is bounded in the outer band for a fixed projected budget. The untruncated estimate (23) uses only $w$ itself, never $e^w$ as a prefactor.

### Lower bound at the empty prefix for the full score

For each slot pack at least $d/7^4$ core bases by taking every seventh coordinate in each direction starting at the low corner. At each chosen $x$ leave just
$$
 \xi=U_0(x+\hat1),\qquad \zeta=U_k(x+\hat0+\hat l)
$$
free and condition on all nonpivots. These are the translated pivots of 604324 §5, now **inside** the actual sum. No plaquette has both since their bases differ in direction $l$ outside $\{0,k\}$. No term couples different pairs by spacing. The temporal pivot occurs in a summand only at $x$ or $x+\hat1$. The spatial pivot there is in the upper magnetic face at $x$. At $x+\hat1$ neither magnetic base pattern reaches it, nor is it the electric spatial link when $k=1$. Thus the unique joint term is $8u_i\operatorname{Im}A\cdot\operatorname{Im}C$ at $x$. In particular the transport $U_0(x)$ is fixed.

At $s=0$ the two single-link laws are independent quaternion tilts with field norms $z\le12\beta$. For a transverse component $q$ and axial component $T$, integrating the derivative of $qT e^{zT}$ under rotation $q'=T,T'=-q$ gives $1=4E q^2+z E(Tq^2)$. Thus $E q^2\ge1/(4+z)$, with zero transverse mean. After orthogonal changes, each imaginary covariance dominates $(4+12\beta)^{-1}$ times a rank-two projection in three dimensions. The planes intersect in at least one line. Subtract the two marginal means in the bilinear term. The centered product is orthogonal to every one-variable term. Its variance is $64 u_i^2$ times the trace of the covariance product, at least $64u_i^2/(4+12\beta)^2$.

At $|s|\max_i|u_i|\le1$ the added log weight of each pair has oscillation at most $24\cdot32=768$ by at most twelve translates per link and width 32. Pairwise factorization survives. By the infimum characterization of variance over constant approximants, the conditional variance loses at most a factor $e^{-768}$. Integrate the conditional bound to get
$$
 \operatorname{Var}_s(S\mid b)\ge
 \frac{64e^{-768}d}{7^4(4+12\beta)^2}\sum_i u_i^2 .                         \tag{26}
$$
Here $b$ may hold the full exterior or exterior readings or a positive-mass exterior restriction as in §8. At zero omit $e^{-768}$. The order at zero is at least $c n R^6/(1+\beta)^2$, with fixed head constants. Even the integral of the **full** standard deviation over this short initial source interval is at least $c\sqrt n R^2/(1+\beta)$. Consequently the full-residual uniform input fails already at the ordinary empty history. Taking the variance of the projected score subtracts the expected conditional variance. The local lower bound can occur in both terms. No violation of (9) for the observed group is proved by (26).

## 10. P · Two physical checks on the central projections

### A regime in which even the projected input follows

For $0\le\beta\le\beta_0$ with $q_0=18\tanh(2\beta_0)<1$, consider all core assignments on balls of radius $b_0=\lfloor R/2\rfloor+1$. Between these and the exact exterior at $R$ the conditional buffer under every $P_s$ is source free. Two different inner assignments with the same exterior induce single-link influence sum at most $q_0$ in the buffer. Indeed a changed neighbor changes the one-link log kernel by oscillation at most $8\beta$ in one plaquette, giving TV at most $\tanh(2\beta)$ by the chord bound on the positive part of the likelihood ratio. Count eighteen neighbors. For detail, if a mean-one ratio lies in $[l,h]$, its positive excess has expectation at most $(1-l)(h-1)/(h-l)$, maximized at fixed $h/l$ by $hl=1$.

Start with correct conditional marginals, update a uniformly random free link by a maximal coupling and average disagreement probabilities over time. The update inequality and telescoping at each link imply along a converging subsequence that each averaged disagreement is bounded by the sum of neighbor influences times neighboring disagreements, with inner changes charged one. Iterate to distance $d'$ to get $q_0^{d'}$. Only the one-step range is used.

For a fixed interior assignment, differentiate the log of its **normalized marginal density** with respect to a unit tangent of an exterior link at $R+1$. It is $\beta$ times the difference of expected incident trace derivatives with the assignment fixed and with it integrated. Each expectation uses its own buffer law. The varying parts read at most eighteen buffer links, distance at least $R-b_0$ from the inner assignments, with range at most 24 in sum. The coupling estimate above, then mixing over the second assignment, bounds this derivative by $432\beta q_0^{R-b_0}$. Source terms are independent of that exterior link. Integrate along great circles of length at most $\pi$ on $O(nR^3)$ links. For every $s$ the marginal densities at any two exteriors have log ratio bounded by
$$
 w_{\rm hot}=O(n\beta R^3 q_0^{R-b_0}).
$$
This bound also compares mixtures. Each exterior observation posterior of $S$ under $P_s$ has range at most $2L(e^{w_{\rm hot}}-1)$ over all outcomes by mixing the exact-exterior kernels. The same bound applies to $X$ at $s=0$. Thus (9) and the $X$ variances are eventually below any fixed positive budgets for every group and every prefix. There is no failure, and the projection likelihood costs are small even before stopping. This is a concrete interacting check for arbitrary signs and source strengths as in §2, outside the growing regime. Along $\beta_m\to\infty$ the row bound tends to 18.

### A nonzero response on the actual periodic torus

Here is a separate finite-volume sign test at **every** $\beta>0$ on the large periodic sides of §2. Write $F$ for either $E_h$ or any nonzero real linear combination of the two at one base. If $F_j$ translates it by $j$ in time, then
$$
 \operatorname{Cov}_P(F,F_j)>0\qquad(1\le j<N).                            \tag{27}
$$
It concerns the ordinary central observables. It does not assign a sign to arbitrary mixed-head pairings.

Use two successive spatial slices $U,V$, temporal links $g_x$ and one oriented spatial edge $e=(x,y)$. The kinetic weight is the product over edges of $\exp(2\beta\operatorname{Re}(g_x V_e g_y^{-1} U_e^{-1}))$ where $\operatorname{Re}$ is the real quaternion component. Divide each factor by its one-link Haar integral. Integrate in the $g$ variables to get kernel $K$. Write $M$ for multiplication by the square root of the spatial Wilson weight, $T=MKM$ on spatial gauge-invariant $L^2$ of product Haar. On invariants the change $V_e\mapsto g_x V_e g_y^{-1}$ identifies $K$ with independent central convolutions. Their product kernel is strictly positive as a quadratic form. Expand $\exp(2\beta U_e\cdot V_e)$ in tensor powers on each edge. The quadratic form is a sum of nonnegative multiples of squares of all polynomial moments, with positive coefficients. Zero forces all moments to vanish, hence the function to vanish by polynomial density on the compact product. $M$ is positive with bounded inverse at fixed volume. Thus $T$ is positive, compact, self-adjoint and injective there. Integral kernels are bounded. The gauge averages annihilate the orthogonal complement of the invariant space.

Insert $E_h$ in the time bond weight before integrating in $g$ and sandwich by $M$ to give $B_h$. It is self-adjoint by swapping $U,V$ and inverting the temporal links. This simultaneously reverses the electric face and interchanges the two magnetic faces after conjugation. In one slice let $D_h$ be the left rotation derivative on $U_1(x)$ with imaginary vector coefficient $\operatorname{Im}U_{kl}(x)$. Acting on the kinetic integrand with the sum of the $U,V$ derivatives multiplies it by $-\beta E_h/4$ since the two left rotations give $2\beta\operatorname{Im}A\cdot\operatorname{Im}B$ and $-2\beta\operatorname{Im}A\cdot\operatorname{Im}C$. Integration by parts on the $V$ link yields on invariant polynomials
$$
 B_h M^{-1}f=-(4/\beta)M\{D_h K f-K D_h f-K((\operatorname{div}D_h)f)\}.
$$
The divergence is zero for 123 and $3\operatorname{Re}U_{12}(x)$ for 112 by differentiating the three components of the imaginary vector under left multiplication. Let $\rho$ be the mean real component under the normalized one-link weight $e^{2\beta\operatorname{Re}q}$. It lies strictly between 0 and 1 by symmetry and positive density. $K$ multiplies gauge-invariant functions multilinear in $j$ distinct links by $\rho^j$, since each conditional mean is $\rho U_e$. Consequently
$$
 B_{112}M^{-1}1=(12/\beta)\rho^4 M\operatorname{Re}U_{12}(x),\qquad
 B_{123}M^{-1}1=0,\qquad T M^{-1}1=M1.
$$
For $f=\operatorname{Re}U_{1,-2}(x)$, the backwards-2 plaquette shares no link with $U_{23}(x)$. Then $D_{123} f=-\operatorname{Im}U_{23}\cdot\operatorname{Im}U_{1,-2}$ is nonzero and multilinear in eight distinct links. Therefore $B_{123}M^{-1}f=-(4/\beta)(\rho^4-\rho^8)M D_{123}f\ne0$. These tests show no nonzero combination of the insertions is a scalar multiple of $T$.

For the corresponding insertion $B_F$ put $J=B_F-(PF)T$. Integrating the periodic chain one bond at a time gives (27) as
$\operatorname{Tr}(J T^{j-1}J T^{N-j-1})/\operatorname{Tr}(T^N)$.
The scalar normalizers cancel. In a complete eigenbasis of $T$ the numerator sums squared moduli of the entries of $J\ne0$ with strictly positive eigenvalue powers. Products are trace class since the kernels are Hilbert-Schmidt. This proves strictness, including adjacent bonds.

At $j=R+1$ the second observable lies in the first exterior. Hence $\|P[F-PF\mid\mathcal F_0]\|_2\ge\operatorname{Cov}_P(F,F_{R+1})/\operatorname{sd}_P(F)>0$ for one slot. In contrast, a forest of observed links alone has the same product Haar law under any gauge-invariant tilt, by independent vertex gauge averaging along the trees. Such a record has zero projected score. Neither finding prices the entire layer.

As a necessary decay check, (16) at $\delta/2$ for each single head would give $\|P[F-PF\mid\mathcal F_0]\|_2=O(R^{-5})$. Indeed the smaller-radius average has this norm by integrating the retained exponential and using boundedness on the exceptional set. Conditioning back onto the radius-$R$ exterior preserves the mean and contracts the norm. For two centers separated by $2R+4$ in time, the two radius-$R$ interiors factor given the joint exterior, and each projected value depends only on its own boundary. Cauchy would give $0<\operatorname{Cov}_P(F,F_{2R+4})=O(R^{-10})$. This last step uses single-slot tests and conditional independence, without asserting that this pair meets the original joint separation binder. The finite trace formula has supplied no uniform rate.

## 11. P and C · Testing the proposed projected-square concentration

Use $T_s=E_s[S\mid V]$ at a fixed group end, $M_i=E_s[S\mid\mathcal B_i]$, $\mathcal V_i(s)=\operatorname{Var}_s(T_s\mid\mathcal B_i)$, and $L_o=\operatorname{osc}S$. At each fixed entry the proposed identity holds,
$$
 \mathcal V_i'(s)=E_s[(T_s-M_i)^3\mid\mathcal B_i]
 +2\operatorname{Cov}_s(T_s,\operatorname{Var}_s(S\mid V)\mid\mathcal B_i).
$$
Indeed $T_s'=\operatorname{Var}_s(S\mid V)$, and differentiating the posterior law on $V$ gives score $T_s-M_i$. The absolute cubic is bounded in mean by $L_o^3/4$ and twice the covariance by $2L_o(L_o^2/4)/4$ by the range variance bound. Thus $3L_o^3/8$ is valid. In §6 the sharper grid can have mesh $\min(1,4C_k/(3L_o^3))$. This is $O(1+L_o^3/C_k)$ points, still up to order $R^{15}$ at fixed tuple.

Assume for deterministic (or entry-measurable) $c_s$ that $E_s e^{\lambda(T_s-c_s)^2}\le K$ uniformly. The martingale of conditional expectations of this exponential dominates $e^{\lambda\mathcal V_i(s)}$ by conditional Jensen. Stopping at its first crossing gives the proposed $K e^{-\lambda C}$, including infinite blocks by increasing finite sets of times. With grid slack $C/2$ the ordinary cost for a common crossing is at most the grid size times
$$
 \min\{e^w K e^{-\lambda C/2},\ \sqrt2 (K e^{-\lambda C/2})^\alpha\} .
$$
The first price uses (25) or $w=L_o$, the second uses (13) for a first witness at the common stop. This bound concerns the likelihood stop alone, or the first variance failure before another stop. The $X$ crossings need separate payment. With fixed outer $C$ and fixed $\lambda,K$, neither price supplies $e^{-\gamma R}$. The second suffices if $\lambda C/2-\log K$ beats $(\gamma R+\log(\text{grid size}))/\alpha$ with the group union paid. The first must also pay $w$, which can be replaced by the smaller surface price only for the exterior experiment. Taking $C$ proportional to $R$ destroys the outer-band uniform base of §6.

**A better use of that input.** If a uniform square exponential is available at the **whole final record**, it can bypass historical failures altogether for the likelihood. Set $\lambda'=\lambda/4$. Jensen gives $(E_s T_s-c_s)^2\le\log K/\lambda$, so $E_s e^{\lambda'(T_s-E_s T_s)^2}\le K$ by Cauchy and the elementary square inequality. For any fixed record event of mass $a_s>0$,
$$
 |(\log a_s)'|\le\sqrt{\log(K/a_s)/\lambda'} .
$$
It follows that $\sqrt{\log(K/a_s)}\le\sqrt{\log(K/a_0)}+s/(2\sqrt{\lambda'})$ by integration (use $K+\epsilon$ at zero). Squaring gives
$a_0\le\sqrt K e^{s^2/(4\lambda')}a_s^{1/2}$.
Testing the inverse log likelihood above $y$ gives $a_0\le K e^{s^2/(2\lambda')} e^{-y}$. Thus for $0<\xi<1$,
$$
 K_{\rm obs}(s,1+\xi)\le1+K e^{s^2/(2\lambda')}\xi/(1-\xi).
$$
By (5) this suffices for the uncapped radius likelihood if $K\le K_0^n$ and $\lambda$ is fixed positive. It does not control the separate $X$ test. A still sharper version retains the square-root inequality in place of squaring with factor two. This proof derives an inverse moment from a stronger, independently stated projection hypothesis. Assuming that hypothesis without proof would overreach (3).

At 604324 scaling the elementary range estimate only supplies $\log K\le \lambda L_o^2/4$ via midpoint centering, with $L_o$ of order $nR^5$ by the two extremizers of (24). This bound is too large, and shrinking $\lambda$ to pay it worsens $1/\lambda'$. The full-score substitute fails by (26). The projected square hypothesis for the actual growing-source history remains open.

**A fixed-height variant on exactly the 604324 experiment.** For a single slot read only the layer $R+1$ from a trivial history. Use the same noisy channel. Its endpoint likelihood is $z_u/Z_1$. Suppose the preceding projected-square hypothesis holds on this record with $\lambda\ge c R$ and $K=O(1)$ along the interpolation for each sign. For each fixed $s$ the fixed-event comparison just proved applied to $|T_s-E_s S|>x$ gives
$$
 P_0(|T_s-E_s S|>x)\le K e^{1/(4\lambda')}e^{-\lambda' x^2/2}.
$$
Integrate at coefficient $\lambda'/4$ in the square to get an exponential-square moment at most $1+K e^{1/(4\lambda')}$. Since $\log(z_u/Z_1)=\int_0^1(T_s-E_s S)\,ds$, Jensen gives that same moment bound on the endpoint log. Every fixed positive log threshold then costs $O(e^{-c'R})$. An analogous ordinary square exponential with coefficient of order $R$ for the single-layer projection of $X$ pays a fixed threshold there too, hence the unscaled site height $J_s R^{-5}$. One still needs a uniform upper bound on $\log(M_u/Z_1)$, or a direct comparison relative to $M_u$, before choosing $J_t$. This layer experiment has no repeated radius factor. The concentration hypotheses are stronger than those for the clipped proof and are open.

## 12. P · Direct noisy-bit bridge without any $2k$ energy estimate

In the proposed split take the terminal variable to be $D$ in (1). The negative log increments are weighted by $(j+1)/R$, since an increment at layer $R+j+1$ occurs in exactly $j+1$ endpoints. Equation (8) gives
$$
 P(D\ge t,I_u\le u)\le e^{-t+(16/3)u}.
$$
More generally $0<\lambda\le1$ allows $B(\lambda)=16\lambda/3$ by concavity. Given $P(I_u\ge u)\le\eta+K e^{-\alpha u}$ through $R$, choose $u=\lambda t/(\alpha+B(\lambda))$. This is at most $3t/16$, so the energy hypothesis is used within its domain. For $0<t\le R$,
$$
 P(D\ge t)\le\eta+(K+1)e^{-ct},\quad
 c=\frac{\alpha\lambda}{\alpha+B(\lambda)},\qquad
 E_P[\min(R,[D]_+)^{2k}]
 \le\eta R^{2k}+(K+1)(4/c^2)^k(k!)^2 .
$$
The best choice within this displayed family is $\lambda=1$. The tail is valid after the infinite reveal by §4. Under §6 one may take $K=e^{nL_I}$, $\alpha=\lambda_I$ and $\eta$ from (15). In the averaged missed-energy version increase $K$ by $e^{\lambda_I}$ and add (21) at threshold one to $\eta$. For the signed score use $P(B_u\ge t)\le P(H\ge t/2)+P(D\ge t/2)$ and the separate $V_u$ estimates. A possible rate is $\min(c,\lambda_V,7/8)/2$ before absorbing the failures. Transfer to $P^+$ and $G^-$ as in §7.4. This proof avoids (22)–(23) for the clipped target. The log is the normalized radius average, with the two actual signed sources tested separately and one final event by the sign union. It is neither a supremum over outer fields nor a fixed-height bound with probability $1-e^{-\gamma R}$. The ordinary exponential failure input and the useful uniform energy constants remain unproved in the growing regime.

## 13. Source ledger and next falsifiable checks

Lean paths are relative to `LEAN/aperanton/Aperanton/`. The first group is read at the opening pin. The newer pair is read separately at `10088f156c376b448d09aeb95f6bce7b38174783`. These are statement checks. The stochastic and transfer-operator proofs above are paper work.

| Source and lines | Scope |
|---|---|
| `LatticeGaugeModel4D.lean` 334–342, 469–472, 499–503, 566–576, 604–611, 654 | Fundamental carrier, orientation, action and Haar law. |
| `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` 162–178, 456–464, 4696–4708, `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` 329–335, 369–381, 714–757, `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758 | `icnrCurvQuadCovDerivRem`, representative indices, power five, switching and deterministic subtraction. |
| `SignedWilsonIntervals4D.lean` 125–128, `TwoLoopRescaledSchedule4D.lean` 144–153, 246–264, 439–456, `EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean` 1610–1615, 1655–1667, 1732–1741 | Schedule and supplied tower. `su2_complete_of_cold_schedule_on_scalar_loop_rows` has additional all-label obligations. |
| `UVCompositeOperatorLocalization4D.lean` 369–374, 501–508, 522–527, 925–944, 2424–2444, `MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean` 342–352, 367–375 | `ballLinkPred`, normalized ball kernels, `annulusCondCentred`, radius, `coreSum`, `coreOsc`. |
| `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` 124–137, 174–185, 235–251, 461–482, 704–716, 766–794, 807–840 | `boxTilt` is $32 c^{-1}R^p/R^4$. `JointExcessVarianceHyp` requires on a single retained set for every radius, every signed coefficient choice at that magnitude and every $r\in[0,1]$ a pointwise lower bound $-n C_v$ on conditional tilted variances weighted by the squared coefficients less the joint tilted variance. Also the retained oscillation exponential and a separate exception estimate. `jointMomentClause_of_jointExcessVariance` requires continuity, shift, support, positive constants and tower growth. No reverse implication used. |
| `FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean` 312–358 | `AnnulusBoundOfTheTowerAtScheduleHyp` existentially quantifies general orders and nonnegative constants before tuples. Equation (16) would cover the two types at order one with adjusted constants. An all-label clause and fixed prescribed constants require separate checks. |
| `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` 75–79, 109, 146–160, 440–444 | `joint_moment` under its ordinary isotropic side and coupling hypotheses, before any change of law. |
| `IndependentLinksWithLocalCostsOfRoughLinksFadeExponentiallyAtAnyOutside4D.lean` 18–29, 1415–1421, 1480–1486 | `RareRough.abs_costMean_sub_le` and `RareRough.abs_costCov_le` require product base, roughness, clean-factor and distance conditions. For the direct Haar factorization $e^{-\beta D_p}$ at $\beta>0$ the clean-factor identity fails on any product of positive-Haar clean link sets. Fix three links and equality determines the fourth. A different representation would have to be established. |
| `LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D.lean` 320–324, `PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D.lean` 789–793, 815–819 at the second pin | `clusterDensity_between` needs a pointwise additive potential comparison throughout the prescribed product set. `NearValues.abs_cov_sub_le` and `NearValues.abs_cumFour_sub_le` assume `NearValues` for four clusters with $0\le\epsilon\le1/8$, $0\le\rho\le1/2$. No verified substitution for all noisy prefixes, all signed cores and all lengths is supplied by these statements. |

Local SHA-256 prefixes of 604324, 05D1FF, 5E7040 and 4892D5 are respectively `63380D6B47CD`, `AA433FE4391D`, `B0FABA5D0A6D` and `076581638DFF`. The successive manual-note hashes in §7 identify read snapshots. The addition through line 24 (`1D7A1FC24887D575EF55481710E792992C2E73A9609E08D655721651DB9D20E5`) gives the same sharp shifted exponential tail as §7.6. Equality is attained by assigning its shifted exponential on mass $\eta$ and zero elsewhere. This is a generic extremizer.

I compared the fifteen cited Lean files bytewise by Git blob ID at the second pin with the local files. In-memory checks covered 2,601 pairs of bit probabilities in hundredths, the dyadic endpoints for integer radii 1 through 1,024, 324 signed local angle assignments across the two stencils and the factorial grouping bound for $1\le k\le25$ and $2\le m\le50$. These controls check arithmetic, without estimating a Wilson tail or verifying a proof in Lean.

**Handoff.** At a fixed tuple and placement first test the outer band's **projected** empty-past variance in (9), then the averaged ordinary probability of any half-budget crossing in §7.3. Use $X$ separately at its $d u_i$ normalization. Failure at the deterministic first test blocks that choice of budget. If the two estimates hold uniformly in §2's order, (13)–(16) and §12 pay the clipped target without any externally assumed inverse moment or an uncapped post-stop estimate. For a direct likelihood alternative test the full-record projected square exponential in §11. No estimate here establishes those inputs on the growing schedule. The first-layer supremum, full annulus hypothesis, cold sequence, reconstruction and continuum gap remain separate obligations.
