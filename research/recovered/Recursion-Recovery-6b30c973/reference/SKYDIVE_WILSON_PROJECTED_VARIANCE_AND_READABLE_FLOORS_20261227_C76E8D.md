# III/master · Projected Wilson variances and lower bounds visible in an exterior record

**27 December 2026 UTC · Additive paper snapshot for Edwin, Half-Bit and master.** Lean source pin `c76e8d16bf532a0ceb255222140ec7f6459024b0`. S denotes inspected statements, P a paper proof, C a conditional statement and O an open estimate. The proofs here have no new kernel check. This extends [6A12E4](SKYDIVE_WILSON_OBSERVED_SCORE_AND_HELD_TILTS_20261227_6A12E4.md). All conditioning, tilting and observation experiments are in finite volume before any limit.

## 1. Decision

* **P.** For the two actual heads, I obtain an ordinary projected $L^p$ estimate $C(p/\beta)^{5/4}$ per unscaled site, including exterior observations through any of the prescribed layers. The gain over the absolute plaquette estimate comes from the time difference of the magnetic face. The resulting empty and conditional variance bounds in §5 are still much larger than the desired budgets. Section 9.3 does achieve an arbitrary fixed budget at late prefixes of the terminal layer under **all** the growing tilts, with an explicit polynomial reading cutoff.
* **P.** I obtain a lower bound in the other direction. For every fixed $\eta>0$ and sufficiently late cutoffs, a single site's projected standard deviation at a shielding layer a distance $b+1$ away is at least $c_\eta\beta^{-1}e^{-\eta(b+1)}$. For the filled source at zero interpolation the lower bound is $c_\eta |u|\beta^{-1}e^{-\eta(b-\ell_0+2)}$, with $\ell_0=\lfloor R/2\rfloor+1$ the core side. These estimates survive the specified charge restriction at the actual radii. They rule out a fixed exponential rate in lattice distance and the fixed budgets with only logarithmic buffers. At distance comparable to $R$ they allow the required powers.
* **P.** These lower bounds use physical covariances under the interacting law. I prove a fixed-offset weak-coupling limit and use a finite-volume transfer inequality to extend a lower estimate to long distances. I do not substitute a growing separation into the fixed-offset limit. Section 9 constructs a finite noisy test and accounts for early stopping. No probability lower bound for one deterministic boundary configuration is needed.
* **P.** The noisy-cube odds comparison holds simultaneously at all original prefixes. The charge risk can be made negligible at fixed tuple length, and there is a slot-local alternative for separated conditional problems. A single budget independent of the number of slots for an empty history exposing a complete joint layer would imply a stronger vanishing statement. An extension with onset uniform over all lengths and sufficiently large volumes fails.
* **O.** I cannot prove or disprove the fixed-tuple projected budgets at the prescribed distances and growing coupling. The high-source estimate in §6 and the obstruction to a direct near-unit restriction concern both signs. The zero-interpolation lower bound does not establish a fixed-strength endpoint lower bound.

## 2. S · Which law and which budgets

Take the fundamental SU(2) Wilson probability $P$ on positive links of the periodic $N^4$ torus, product probability Haar weighted by $\exp(\beta\sum_p\operatorname{Re\,tr}U_p)$ and divided by its integral. There are six increasing pairs per site, trace of the identity 2, and unit quaternions have real part half their trace. Put $D_p=2-\operatorname{Re\,tr}U_p=|1-U_p|^2$. For $h=(1,k,l)=112,123$ use
$$
 A=U_{01}(x),\quad B=U_{kl}(x),\quad C=U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1},
 \qquad E_h(x)=8\operatorname{Im}A\cdot(\operatorname{Im}C-\operatorname{Im}B).
$$
The factor 8 comes from the negative trace of two opposite-orientation differences. The eventual exponent-five raw row has $a_m^5 a_m^{-5}=1$. Set $\psi_h(x)=E_h(x)-PE_h(0)$. The subtraction is fixed even when changing laws. We have $|E_h|\le16$, $|\psi_h|\le32$ and $\operatorname{osc}(\psi_h)\le32$.

Fix the carrier, tower, two-loop schedule and $K(m)\ge m$. Put
$$
 a_m=\ell_{\rm conf}/(2^m M_1),\quad N=2^{1+K(m)+m}M_1,\quad
 R=\lfloor\delta/(16a_m)\rfloor,\quad d=\ell_0^4 .
$$
For fixed $0<\delta\le r_*$, eventually $4\mid N$, $N>8R+8$, $1\le\beta=\beta_m\le N$ and $\beta=c_1\log R+O_\delta(1+\log\log R)$, $c_1>0$. The cold condition is a separate premise.

Fix the head constants $c_h>0$, length cutoff $r_*>0$, slopes, budgets, exponents and moment bases first. Then take any $n\ge1$, ordered heads $h_1,\dots,h_n$ including repetitions and mixtures, and $\delta$. The onset and exceptional coefficient can depend on these data. At every later level use every placement $a_m d_\infty(z_a,z_{a'})\ge\delta/3$ for distinct slots, and all signs. Use one final event per placement working for every sign. This order does not supply an onset uniform in $n$. A fixed outer supremum over boundary values is a different quantifier.

For the filled core $Y_a=z_a+\{0,\ldots,\ell_0-1\}^4$ write
$$
 u_a=32R\epsilon_a/c_{h_a},\quad \epsilon_a=\pm1,\quad
 C_a=\sum_{x\in Y_a}\psi_{h_a}(x),\quad
 S=\sum_a u_a C_a,\quad X=d\sum_a u_a\psi_{h_a}(z_a),\quad
 V_0=d\sum_a |u_a|.
$$
In particular $\operatorname{osc}(S),\operatorname{osc}(X)\le32V_0=O(nR^5)$. The earlier surface price $O(nR^3\beta^{2/3})$ bounds a **log partition oscillation**. It is not the source range. Put $Z_s=P e^{sS}$, $dP_s=e^{sS}dP/Z_s$. For a fixed entry history use instead $P(\cdot\mid\mathcal H)$ and $P[e^{sS}\mid\mathcal H]$ in the denominator. Write $P^+=P(\cdot\mid G^+)$ for the charge cut of §4, $Z_s^+=P^+e^{sS}$, and $P_s^+=e^{sS}P^+/Z_s^+$. A superscript plus on a law denotes this restriction, independently of source signs.

The exterior $\mathcal F_j$ holds all links with bases outside the union of radius $R+j$ balls, $0\le j<R$. The balls have disjoint one-step collars. For ordinary normalized interior kernels $Q_{aj,W}$, define
$$
 f_{j,s}=\frac{P[e^{sS}\mid\mathcal F_j]}{Z_s}
        =\frac{\prod_a Q_{aj,W}e^{s u_a C_a}}{Z_s},\quad
 h_j=P[X\mid\mathcal F_j],\quad H=R^{-1}\sum_j h_j,\quad
 D=-R^{-1}\sum_j\log f_{j,1},\quad B_u=H+D .
$$
The cut version recomputes every expectation, including the denominator, under $P^+$. At an admissible exterior each slot then carries its own normalized conditional cut. The global normalizer always divides the entire product once.

Read the joint layers at radii $2R,2R-1,\ldots,R+1$. In each layer cycle through the real quaternion coordinates $x$ of the links, taking conditionally independent Bernoulli readings with success probability $1/2+x/4$. The layer is recovered at the end of its countable block. Give its bits weight $\omega=(j+1)/R$ at radius $R+j+1$. All probabilities of record events include this same auxiliary channel under each law.

For a group ending at observed field $\mathcal V$ and preceding history $\mathcal H$ within that group, put
$$
 r_{s,\mathcal H}(Z)=\operatorname{Var}_{P_s}
       (E_{P_s}[Z\mid\mathcal V]\mid\mathcal H),\qquad
 r^+_{s,\mathcal H}(Z)=\operatorname{Var}_{P_s^+}
       (E_{P_s^+}[Z\mid\mathcal V]\mid\mathcal H).                          \tag{1}
$$
The projected $S$ test uses $0\le s\le1$, the $X$ test uses $s=0$ for each signed $X$. In [6A12E4 §6](SKYDIVE_WILSON_OBSERVED_SCORE_AND_HELD_TILTS_20261227_6A12E4.md#L201) a sufficient proposal divides each band $2^{-k-1}<\omega\le2^{-k}$ into at most $c_0 n$ deterministic consecutive groups. It asks for $r(S)\le(a+b_0 k)^2$ with $a>0$, $0\le4b_0<\log 2$, and $r(X)\le a_X^2 2^k$ except on a common ordinary record failure of probability at most $C_{n,h,\delta}e^{-\gamma R}$. A deterministic first failure costs probability one. Empty-history tests below refer to groups whose endpoint contains at least the specified complete layer, or to the explicit finite partial read in §9.

## 3. P · Center first, then cap

Let $P_i,Q_i$ be the probabilities of the next bit given the same past under the reference and tilted laws. For predictable $0\le w_i\le\Omega$, $\Omega>0$, consider
$$
 L=\sum_i w_i\log(P_i(B_i)/Q_i(B_i)),\qquad
 m=E_P L=E_P\sum_i w_i\,\mathrm{KL}(P_i\Vert Q_i)
 \in[0,\Omega\,\mathrm{KL}(P_{\rm rec}\Vert Q_{\rm rec})].                 \tag{2}
$$
This is the conditional chain rule. Under $P$, the exponential of $-\lambda L$ has expectation at most one for $0\le\lambda\le1/\Omega$ by conditional Hölder. Hence
$$
 P(m-L\ge t)\le\min(1,e^{(m-t)/\Omega}).
$$
If $P(L\ge t)\le\eta+(K+1)e^{-ct}$ through $R$, then $P(L-m\ge t)$ has the same upper bound since $m\ge0$ and one may test at $t$ itself. Layer cake through $R$, extending only the decaying integrals to infinity, yields precisely
$$
 \boxed{\ E\min(R,|L-m|)^{2k}\le
 \eta R^{2k}+(K+1)(2k)!\,c^{-2k}
 +(2k)!\,\Omega^{2k}\sum_{j=0}^{2k}\frac{(m/\Omega)^j}{j!}\ }.               \tag{3}
$$
The final term is the moment of $m+\Omega E$ with $E$ a unit exponential. At $\Omega=0$ take $L=m=0$. This proof uses the center of the untruncated variable. Replacing it with the expectation of its clamp changes the experiment.

For the uncut readings $L=D$ and $\Omega=1$. At the layer endpoint the log density equals $\log f_{j,1}$ by width-one Wilson shielding. The total record has likelihood $f_{0,1}$. A bit at block $j$ contributes to $j+1$ of the $R$ endpoints. Thus
$$
 m=R^{-1}\sum_j\mathrm{KL}(P|_{\mathcal F_j}\Vert P_1|_{\mathcal F_j})
 \le \mathrm{KL}(P|_{\mathcal F_0}\Vert P_1|_{\mathcal F_0}).
$$
All statements extend by taking the block limits first at fixed $N,\beta,S$. Posterior densities stay between the full positive minimum and maximum. Logs converge boundedly within each block, and the conditional KL sums converge by monotonicity. For a stopped record (2) is about that record only. Under the cut the chain rule still holds, but the cut may read several layers across an intermediate endpoint. Work uncut for the radius likelihood identity and transfer the actual cut score by the retention comparisons of §4.

If $I=\sum_i w_i(p_i(1)-p_i(0))^2$, $p_i(s)$ the success probability under $P_s$, the elementary inequality $\mathrm{KL}(\mathrm{Bern}(p)\Vert\mathrm{Bern}(q))\le(p-q)^2/(q(1-q))$ gives $m\le(16/3)E_P I$. The negative log-ratio exponential estimate of 6A12E4 (8) gives $P(L\ge t,I\le u)\le e^{-t+16u/3}$. Thus a through-$R$ tail $\eta+K e^{-\alpha u}$ for $I$ gives $c=\alpha/(\alpha+16/3)$ above. To control $m$ from this clipped statement use the deterministic bound $|D|\le32V_0$ (or the smaller surface bound) beyond the cutoff. For $K\ge1$,
$$
 0\le m\le R\eta+\frac{1+\log(K+1)}c+
 32V_0(\eta+(K+1)e^{-cR}).                                                \tag{4}
$$
At fixed tuple, exponential failure and $K\le K_0^n$ this gives $m=O(n)$ after the allowed onset. This implication assumes the positive tail. Positing bounded completed-record KL as an independent premise needs separate evidence. With $m=O(n)$ the sum in (3) is bounded by $e^{m/\Omega}$ for fixed $\Omega>0$. This is compatible with a base to the power $n$.

Ordinarily $PH=0$, so $P B_u=m$. Under the charge cut $P^+H^+=P^+X$ need not vanish. The global normalizer shifts from $Z_s$ to $Z_s^+$ by the ratio of the tilted and ordinary retained fractions. No deterministic shift of $S$ changes a normalized likelihood. A fresh site subtraction changes $H$. The signed dyadic test of [05D1FF (3)](SKYDIVE_WILSON_DYADIC_SIGNED_MOMENTS_AND_SWAP_COST_20261227_05D1FF.md#L70) uses $1_{G^-}\min(R,[B_u^+]_+)$, at $2k$ for dyadic $k\le R$, without subtracting its own mean. Recovering that test from (3) requires the shift control and the separate linear test. Each choice of source signs is tested before the final event union. The two tails of one likelihood are distinct from the two source choices.

In [604324 (1)](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md#L44) one instead fixes $J_s,J_t,\gamma$ before $\delta$ and requires outside probability $C_{h,\delta}e^{-\gamma R}$ a site mean bounded by $J_sR^{-5}$ and both
$$
 -\log f_{0,1}\le J_t-\log(M_u/Z_1),\qquad
 M_u=\sup_W Q_{2R+1,W}e^{u C_1}\ge Z_1.
$$
Here $Q_{2R+1,W}$ denotes the single-origin ball kernel at the indicated radius. The upper supremum runs over every outer field, at one slot. The entropy term in (2) is nonnegative and consumes margin in this lower partition test. Even with controlled centering, a fixed-slope exponential tail in height gives no exponential rarity in $R$ at a fixed height.

## 4. P · Conditional odds, risk and the order of the union

Take $k_c=\lceil R^{1/4}\rceil$ or $\lfloor R/8\rfloor$, $v=6k_c^4$, $B_0=(4R+1)^4$ and $K_D=48((8+6\log50)/6+4)$. In each annulus of bases $R+1$ through $2R-1$ test each contained translate of $\{0,\ldots,k_c\}^4$ using the six plaquettes per base on its subcube $\{0,\ldots,k_c-1\}^4$. Write $A_B$ for charge above $K_D v/\beta$. $G^-$ excludes every such failure, $G^+$ doubles the threshold. By `joint_moment` at the side and coupling in §2,
$$
 P A_B\le e^{-4v}.
$$
Here and below probability of an event and expectation of its indicator are identified.

**Posterior odds.** Fix a test cube, write $U$ for links based in it, $V$ for all others. The whole source depends on $V$. A finite reading prefix has likelihood $\prod_i(1/2\pm x_i/4)$, a product of a common $U$ factor and a $V$ factor. In particular all denominators are positive. At the end of a completed noisy layer the recovered coordinates pin identical links under both laws. The remaining readings of a finite prefix of the next layer factor as before. Conditional on recovered links, the completed channel noise contains no further information about the other field coordinates.

For the interaction $W$ from crossing plaquettes,
$$
 \Delta_B=\sup_{v_1,v_2}\operatorname{osc}_u(W(u,v_1)-W(u,v_2))
 \le w_B=48\beta[(k_c+3)^4-(k_c-1)^4].                                  \tag{5}
$$
Indeed each term has range width $4\beta$, so a difference has width at most $8\beta$. Enlarging and eroding the cube by one bounds the crossing count by six times the displayed volume difference. Fixed observed links inside do not increase the oscillation for this comparison. With the same past, odds of any local event under two frozen exterior kernels differ by at most $e^{\Delta_B}$. Divide the reweighted mass on the event by that on its complement. The common local likelihood cancels from the Radon–Nikodym ratio. Mixing over the two exterior distributions preserves the bound since the posterior probabilities lie between the two extreme local probabilities. This handles zero and unit probabilities by continuity, or by the common conditional support.

Use explicit finite Haar kernels, or ordinary conditional expectations reweighted by the bounded positive $e^{sS}$ at fixed cutoff. Rational $s$, continuity in $s$, finite signs and the countable collection of pasts in chronological order give common versions up to one null set. The quantifier is almost sure over realized records. The comparison at each fixed finite prefix needs no typicality assumption. For any $0<t\le1$, by the nonnegative martingale maximal inequality,
$$
 P\{\sup_{\mathcal H,s,\epsilon}P_s(A_B\mid\mathcal H)\ge t\}
 \le \min\left(1,\ P(A_B)\frac{e^{w_B}(1-t)+t}{t}\right).
                                                                            \tag{6}
$$
Indeed an ordinary posterior probability at least $t/(e^{w_B}(1-t)+t)$ is required, with the supremum handled by approach from below. One may apply the finite maximal inequality on increasing finite subsets of the ordered pasts, with the true conditional sigma fields. This covers the completed layers as well as finite prefixes. The proof is for $P_s$ compared to $P$ before imposing the collar event. Imposing all overlapping cube indicators first could destroy local factorization.

For unions use $M_{\mathcal H}=\sum_B P(A_B\mid\mathcal H)$, one nonnegative martingale. At every past, simultaneously in every real tilt and all sign choices, $P_s((G^-)^c\mid\mathcal H)\le e^{w_B} M_{\mathcal H}$. Thus for $0<a<4$,
$$
 P\{\exists\mathcal H,s,\epsilon:\ P_s((G^-)^c\mid\mathcal H)>e^{-av}\}
 \le n B_0 e^{-(4-a)v+w_B}.                                               \tag{7}
$$
Here $w_B=o(v)$ for both cube choices. Taking $a=1$ gives $\le nB_0e^{-2v}$ eventually. The same estimate covers $G^+$. At empty past $P_s((G^-)^c)\le nB_0e^{-4v+w_B}$ deterministically.

**Risk.** At a fixed past (1) is the difference of the best constant and the best $\mathcal V$-measurable squared prediction risks for $Z$. Clip each predictor to the actual range of $Z$. On conditioning this posterior on $G^+$, each infimum changes by at most $\operatorname{osc}(Z)^2 P_s((G^+)^c\mid\mathcal H)$. Therefore off (7),
$$
 |r^+_{s,\mathcal H}(Z)-r_{s,\mathcal H}(Z)|
 \le 2\operatorname{osc}(Z)^2 e^{-av}\le 2048 V_0^2 e^{-av},
 \qquad Z=S,\ X.                                                         \tag{8}
$$
This comparison is for the same observation map and past on both laws. On these histories the reset numerator and denominator of the likelihood ratio at the past change by log ratios of retention probabilities. In particular
$$
 \frac{E_{P^+}[e^{sS}\mid\mathcal H]}{E_P[e^{sS}\mid\mathcal H]}
 =\frac{P_s(G^+\mid\mathcal H)}{P(G^+\mid\mathcal H)} .
$$
The analogous identity at the empty past handles $Z_s^+/Z_s$. For a fixed exterior $W\in G^-$ of a ball of radius $R+j$, fully frozen faces of a partially cut cube consume at most the lower threshold. The free rectangle has only $O(k_c^3)$ crossing or partly fixed faces. The same comparison to the ordinary free marginal and the charge bound give inner failure $\le e^{-4v+O(\beta k_c^3)}$ per test under both ordinary and tilted inner laws. Thus writing $q_c=B_0e^{-2v}$, the signed score error on $G^-$ is at most $32V_0 q_c+n[-\log(1-q_c)]-\log(1-nq_c)$ eventually at fixed tuple. This is the transfer of 6A12E4 §8. Equation (7) addresses the distinct partial-record question.

**Growth.** For the combined bounds (7)–(8), fixed tuple length is sufficient. A useful explicit stronger allowance is $\limsup\log n/v<4/3$. Choose $a$ so that $2\limsup\log n/v<a<4-\limsup\log n/v$. Polynomial factors in $R$ cost $e^{o(v)}$ and both errors decay exponentially in $v$. This allowance concerns the rough-history and risk comparison, with (7) also controlling the empty denominator. It does not change the onsets of other results. For $a=1$ alone the analogous sufficient strict ratio is $1/2$. The geometric packing condition must also hold. The volume need not have a polynomial upper bound in $R$.

There is a genuinely local form. At any one slot the same posterior proof, allowing all other sources and observations, gives $B_0 e^{-(4-a)v+w_B}$ for its own rough history. After the joint layer at $2R$ is recovered, the $n$ interiors of radius $2R-1$ are conditionally independent under the ordinary law, each tilt, and the product of the slot restrictions. This follows by conditioning first on the entire exterior and then integrating back onto the shielding layer. The subsequent noise kernels factor by slot. For a group entirely after this point, conditionally on its incoming record the variance of the posterior sum is the sum of the slot variances. Slots with no new readings have zero contribution. The change caused by the cuts then costs at most
$2\sum_a (32 d |u_a|)^2 e^{-av}$ on histories passing all individual tests. For a group in a single slot there is no length factor in that price. The probability of **any** slot failing still costs a union unless a different argument is supplied. Before the first complete separator the incoming exterior law can correlate all slots. There one cannot replace the joint risk by a sum by appealing to separation alone.

## 5. P · An ordinary upper bound using the time difference

This section proves the following estimate on the actual uncut law. For every $p\ge2$ and large $\beta$ as in §2, at any site $x$ and for an exterior observation field $\mathcal E$ separated from $x$ by at least $cR$ in link bases with fixed $c>0$,
$$
 \left\|E_P[\psi_h(x)\mid\mathcal E]\right\|_p
 \le C(p/\beta)^{5/4}.                                                    \tag{9}
$$
Noise generated solely from that exterior is permitted. The constant is independent of $N$, $x$ and $p$ after an onset making the local calculation fit. In particular the estimate applies at each site of each translated core for any record of §2. The distance need only accommodate a patch of order $\sqrt{\beta/p}+O(1)$ when $p\le\beta$.

### Local frames, curvature and error estimates

Use lattice spacing one until §10. Put the origin at $x$. In a lifted patch take the coordinate-ordered shortest paths from the origin to $y$, using signed steps in directions $0,1,2,3$ in order. Write $T_y$ for their products, from the origin to $y$. For each increasing pair set
$$
 F_{\mu\nu}(y)=\sqrt\beta\,\operatorname{Im}(T_y U_{\mu\nu}(y)T_y^{-1})
 \in\mathbb R^3 .
$$
These are exact random variables, with three color components. Set $d_\square$ to be the linear cubical exterior derivative by forward differences, $d_\square^*$ its counting-measure adjoint. In the local computations denote these by $\partial,\partial^*$ to distinguish the core cardinality $d$.

From the singleton `joint_moment` bound, for every $p\ge2$,
$$
 \|1-U_p\|_{L^p}\le C\sqrt{p/\beta},\qquad \|F_{\mu\nu}(y)\|_{L^p}\le C\sqrt p .
$$
Here the subscript on $U_p$ denotes a face. For example bound powers by the exponential of $\beta D_p/48$ and optimize the scalar ratio. The discrepancy $T_y U_i(y)T_{y+\hat i}^{-1}$ is within $C(1+|y|_1)\sqrt{p/\beta}$ of one in $L^p$. Commute the appended step past the later coordinate segments and cancel opposite steps. This needs at most $|y|_1$ elementary plaquette interchanges up to a fixed additive constant. The errors add in norm by unitarity. The estimates may be crude for long paths, and are used additively.

Two consequences for each color follow, with $r(y)=1+|y|_1$.

1. On a unit cube,
$$
 \|(\partial F)(y)\|_p\le C r(y)p/\sqrt\beta .                             \tag{10}
$$
To see the linear cancellation, compare the two paths that reorder steps $i,j,k$ to $k,j,i$ by the adjacent swaps $12,23,12$ and $23,12,23$. The products of the three intervening plaquettes, transported by the common step prefixes to the cube base, agree. Their signed linear difference consists of the opposite faces in the cubical curl. In expanding the products around one, the remainder is bounded by a constant times the sum of products of two face errors, since all factors are unitary. Replacing each local transport by the prescribed rooted transport costs a neighboring path discrepancy times the face error in conjugation. Take imaginary parts and multiply by $\sqrt\beta$. Hölder with the bounds at $2p$ gives (10).
2. Let $h$ be a finite real oriented 1-cochain in one color in the patch and $A_0=F_{01}(0)$ in the same color. Then
$$
 \left\|E_P[A_0\langle F,\partial h\rangle\mid\mathcal E]
       -\tfrac12(\partial h)_{01}(0)\right\|_p
 \le C p^{3/2}\beta^{-1/2}\sum_{e}|h_e|r(y_e).                             \tag{11}
$$
Here $F$ in the inner product is that color. All varied links and paths must be disjoint from the readings. To prove it, vary one positive link $e=(y,i)$ by infinitesimal left multiplication with the unit imaginary axis transported back by $T_y$, times $1/\sqrt\beta$. Its vector field is a linear combination of left invariant derivatives. Its Haar divergence is $O(1/\sqrt\beta)$ since the path uses the varied link at most once. In the derivative of a face trace, each incident occurrence gives $-2$ times the signed imaginary component of the scaled rooted face, up to transport error. The relative path from the face base to the occurrence has bounded length. Comparing its frame to $T_y$ uses the preceding neighboring discrepancies and at most a fixed number of plaquette errors. This works also for an inverse occurrence, with opposite incidence. Thus
$$
 \mathcal D_e\log(dP/d{\rm Haar})=-2\langle F,\partial 1_e\rangle+\mathcal R_e,
 \qquad \|\mathcal R_e\|_p\le C r(y)p/\sqrt\beta .
$$
Indeed the generator contributes $\beta/\sqrt\beta$, the face imaginary part contributes $F/\sqrt\beta$, and $\operatorname{Re\,tr}(a q)=-2a\cdot\operatorname{Im}q$ for an imaginary unit $a$. Direct differentiation of $A_0$ gives $(\partial 1_e)_{01}(0)$ with error $\le C r(y)\sqrt{p/\beta}$ in $L^p$ by the same frame comparison and the face error. It is zero for nonincident links. Multiply by an arbitrary bounded exterior tester and integrate the derivative of $A_0$ times the Wilson density on the link. The divergence term must be included for the moving axis. Taking conditional expectations, using their $L^p$ contraction and Hölder on $A_0\mathcal R_e$ proves (11) by linearity. The resulting estimate is in the ordinary norm over exteriors. It is not asserted for every frozen boundary.

### A finite-range decomposition

Take the 2-cochain $\theta$ equal to the unit $kl$ face at $\hat0$ minus that at zero. The magnetic difference in $\beta E_h(0)$ is exactly $\langle F,\theta\rangle$ since $T_{\hat0}=U_0(0)$. The cubical Laplacian $\mathcal L=\partial\partial^*+\partial^*\partial$ is the componentwise nearest-neighbor positive scalar Laplacian. This follows by cancellation of the mixed terms using the commuting coordinate differences and the alternating signs. Put $P_* = I-\mathcal L/16$, the lazy walk with stay probability $1/2$ and steps of probability $1/16$ each. For an integer $T\ge1$,
$$
 W_T=\tfrac1{16}\sum_{j=0}^{T-1}P_*^j\theta,\quad
 h_T=\partial^* W_T,\quad g_T=\partial W_T,\qquad
 \theta=\partial h_T+\partial^*g_T+P_*^T\theta.
$$
The support fits within distance $T+3$ of the origin, with a constant extra margin for the links. The needed deterministic estimates are
$$
 \|P_*^T\theta\|_1\le C/\sqrt T,\qquad
 \sum_y r(y)(|h_T(y)|+|g_T(y)|)\le C\sqrt T.                              \tag{12}
$$
Here sums include orientations. For detail, choose a coordinate uniformly at each step and on it move by $-1,0,1$ with probabilities $1/4,1/2,1/4$. Conditional on coordinate counts the spatial kernel is a product of shifted binomials of sizes twice those counts. A one-dimensional difference has $\ell^1$ norm twice the central mass by unimodality, at most $C/\sqrt{1+j_i}$ by the central binomial bound. Its first absolute spatial moment is bounded by a constant by telescoping on each side of the mode. Other coordinates have first moment at most $\sqrt j$ up to a constant. Averaging the count $j_i$ gives $E(1+j_i)^{-1/2}\le C/\sqrt{1+j}$ by splitting at $j/8$ and using Chebyshev on the lower part. Thus a first difference of the $j$-step kernel has norm $O((1+j)^{-1/2})$ and first absolute moment $O(1)$. For two differences split the walk in two nearly equal times and put one difference on each factor of the convolution. The first moment of the convolution is bounded by the sum of the products of one first moment and the other norm. This gives $O((1+j)^{-1/2})$ in the weighted norm, also for two differences in the same direction. Summing over $j<T$ proves (12), since $\theta$ already contains one difference.

Apply (11) to the exact part and (10) to the coexact part after summation by parts. The latter costs $C p^{3/2}\sqrt{T/\beta}$ after multiplication by $A_0$. The remainder costs $C p/\sqrt T$ by (12). Do this for all three colors, multiply by 8, and subtract the ordinary mean to cancel the deterministic exact term. The result is
$$
 \left\|E_P[\beta\psi_h(0)\mid\mathcal E]\right\|_p
 \le C\big(p/\sqrt T+p^{3/2}\sqrt{T/\beta}\big).
$$
Choose $T=\lceil\sqrt{\beta/p}\rceil$ when $2\le p\le\beta$ and use boundedness for $p>\beta$. This proves (9). The argument uses a **linear identity for the tested difference**, with curvature and frame errors retained. It does not linearize the full Gibbs law at growing radius.

### Empty and conditional upper budgets at zero tilt

For $Z=X,S$ and every group end, (9) and Minkowski give $\|E_P[Z\mid\mathcal V]\|_p\le C V_0(p/\beta)^{5/4}$. More strongly, let $T_Z=E_P[Z\mid\mathcal F_0]$. For any past and any later record built from exterior coordinates and independent noise,
$$
 r_{0,\mathcal H}(Z)\le E_P[T_Z^2\mid\mathcal H].
$$
Indeed the final posterior is the conditional expectation of $T_Z$ given that record. Conditional Jensen proves the inequality. Thus
$$
 r_{0,\emptyset}(Z)\le C V_0^2\beta^{-5/2},\qquad
 P\left\{\sup_{\mathcal H} r_{0,\mathcal H}(Z)>
  e^2 C^2 V_0^2(p/\beta)^{5/2}\right\}\le e^{-p}.                           \tag{13}
$$
For the last display apply the martingale maximal inequality to $E[|T_Z|^p\mid\mathcal H]$, adjusting $C$ to that of (9). For simultaneous signs take a sum of absolute projected slot values in place of $|T_Z|$ with the same norm bound. Equation (8) transfers these bounds to cut posteriors up to the stated small failure and risk terms. Probabilities under $P^+$ cost at most division by $P(G^+)$. In particular this verifies an improved actual zero-tilt bound, while $V_0^2\beta^{-5/2}$ is of order $n^2R^{10}/(\log R)^{5/2}$. Taking $p$ of order $R$ loses the gain. This method does not pay a constant empty budget or a fixed-budget exponential failure rate.

## 6. P · What can be bounded throughout the growing tilt

For $s>0$ put $\widetilde S=\sum_a u_a\sum_{x\in Y_a} E_{h_a}(x)$ and $J=16V_0-\widetilde S\ge0$. Consider any entry law $\mu$ before tilting that leaves the enlarged cores free with the ordinary Wilson specification given the rest. This includes the specified exterior prefixes, cuts of positive mass, and the empty history. The following estimate is uniform in those data.

In lifted local coordinates put diagonal link angles $\theta_0=0$, $\theta_1=-(-1)^{x_0}\pi/4$, $\theta_l=-\epsilon_a(-1)^{x_0}\pi x_k/2$, with other directions zero, separately at each enlarged core. The three face angles in order $A,B,C$ are $(-1)^{x_0}(\pi/2)(1,-\epsilon_a,\epsilon_a)$, including $k=1$. Thus $E_{h_a}=16\epsilon_a$. A radius $1/R$ operator neighborhood of each prescribed link has conditional probability at least $8 e^{-24\beta}/(3\pi^3 R^3)$ by the six incident faces and probability Haar on the 3-sphere. At most $12nd$ links are prescribed. The four length-ten and four length-eight traces in one difference change by at most $144/R$ by telescoping. As in [6A12E4 (24)](SKYDIVE_WILSON_OBSERVED_SCORE_AND_HELD_TILTS_20261227_6A12E4.md#L423), for $0<s\le1$,
$$
 \mu e^{-sJ}\ge e^{-D_s},\qquad
 D_s=144sV_0/R+12nd(24\beta+\log(3\pi^3/8)+3\log R).
$$
This symbol $D_s$ is a deterministic allowance in this section only. The deterministic centering in $S$ cancels in the ratio. Under the reset tilt $d\mu_s=e^{-sJ}d\mu/(\mu e^{-sJ})$,
$$
 \mu_s(J>y)\le\min(1,e^{D_s-sy}),\qquad
 r_{s,\mathcal H}(S),\ r^+_{s,\mathcal H}(S)
 \le\min\{256V_0^2,(D_s^2+2D_s+2)/s^2\}.                                \tag{14}
$$
Use the second moment of the translated exponential for $J$ and contraction of variance under projection. Each variance in (14) uses its corresponding entry law. This holds for every admissible entry, any later observation, and every sign. In particular at $s=1$ the price is $O(n^2R^8(\beta+\log R)^2)$, still excessive. For small $s$ one can also compare the conditional joint risk to zero tilt. The likelihood ratio of the two joint conditional laws given the past is between $e^{-32sV_0}$ and $e^{32sV_0}$. The difference of the two optimal-risk differences is at most $2\operatorname{osc}(Z)^2\min(1,e^{32sV_0}-1)$. This comparison alone is useful only very near zero.

**Obstruction to a proposed near-unit prerequisite.** If all four electric-face links at a site can be made within operator radius $\rho<1/4$ of 1, even in a chosen gauge, then $|\operatorname{Im}A|\le4\rho$ and $|E_h|\le64\rho$. If a fraction $\tau$ of the $nd$ sites has this property, then
$$
 J\ge (16-64\rho)\tau nd\min_a|u_a|.
$$
Hence for fixed $\tau>0,\rho<1/4$ its probability tends to zero at least as $e^{-c s nd R}$ whenever $s R/(\beta+\log R)\to\infty$. This is an actual obstruction on both growing signs, even with the physical charge cut. It concerns physical links. A transformed fine field relative to a coarse background would need a new comparison. At $s=0$ a direct near-unit condition on the raw links also pays for gauge coordinates. At empty past, under any of these gauge-invariant laws the variables on a forest are joint independent Haar, by vertex gauge averaging. This latter argument does not extend to arbitrary fixed noisy readings. Neither obstruction bounds the projected variance from below at $s=1$.

## 7. P · A fixed-offset curvature limit and its temporal covariance

Here the starting measure is the **ordinary periodic law**. We prove the limit needed for a lower bound, including its possible constant mode. Only $\beta\to\infty$, $4\mid N$ and $\beta\le N$ are needed. Local offsets are fixed first. We use the product of finitely many rooted patches whose mutual torus distances tend to infinity. Each patch has its own frame. No estimate asserts a free-field approximation throughout a ball of radius $R$.

### 7.1 Gaussian part and the remaining constant

The singleton charge bound gives tightness of all local coordinates $F$ and uniform moments of every fixed degree. Take a common subsequence on the countable set of fixed offsets in each patch. This gives convergence of all finite moments, by uniform integrability. Write $\mathsf B$ for any resulting field. For any finite collection of tests use a fixed finite lifted box in each patch, with the roots and paths of §5. Equation (10) yields $\partial\mathsf B=0$.

The link integration by parts proving (11) works with any smooth bounded cylinder function with bounded first derivatives in place of $A_0$, in particular a characteristic function, and also with linear tests. For a fixed finite list, differentiation of a transported component gives the signed incidence in its color, with error tending to zero in $L^p$. Derivatives of transporters cost at most a fixed path length times $|F|/\sqrt\beta$, and changes of axes use the neighboring path estimate of §5. In the action derivative the term that would grow as $\sqrt\beta$ vanishes because the imaginary unit is traceless. The remaining term is exactly the $-2$ term of (11) up to a vanishing error. The divergence of a transported derivative is $O(\beta^{-1/2})$ in each fixed patch. Eventually a varied link in one patch enters none of the other test paths. Summing a finite cochain of link directions gives
$$
 E[\mathrm D_g f(\mathsf B)]=2E[f(\mathsf B)\langle\mathsf B,g\rangle],
 \qquad g=\partial h,\quad h\ \text{finitely supported}.                  \tag{15}
$$
The Hilbert space here is the direct sum of real square-summable oriented 2-cochains, one per patch and color, increasing pairs counted once. Let $P_{\rm ex}$ project onto the closed span of these exact $g$. Linear tests give $E\langle\mathsf B,g\rangle\langle\mathsf B,g'\rangle=\langle g,g'\rangle/2$ for such $g,g'$. Consequently the pairing extends in $L^2$ to $X_g$ on that closed subspace. The whole random field need not be square summable.

Independence of the residual is important. For a finite 2-cochain $a$, let $\phi(a)=E e^{i\langle\mathsf B,a\rangle}$. Differentiating in direction $g$ and using (15), then taking the $L^2$ extension, yields
$$
 E e^{i\langle\mathsf B,a\rangle+iX_g}
 =\phi(a)\exp[-\langle a,g\rangle/2-\|g\|^2/4].
$$
Define $\mathsf G_p=X_{P_{\rm ex}1_p}$ and $\mathsf H=\mathsf B-\mathsf G$ coordinatewise. Substituting $g-P_{\rm ex}a$ for $g$ shows joint characteristic function factorization between $\mathsf H$ and $\mathsf G$. Thus $\mathsf G$ is centered Gaussian with covariance $P_{\rm ex}/2$ and independent over the patches and colors, and $\mathsf H$ is independent of it. There is no independence assumption between possible $\mathsf H$ components.

The Gaussian field is closed since $\partial^*$ of a test 3-cochain is orthogonal to exact forms. The residual is closed and is orthogonal by construction to all compactly supported exact forms, so $\partial^*\mathsf H=0$. Hence each component is harmonic on $\mathbb Z^4$. Its $L^2$ norm is bounded uniformly over sites by the charge bound. A bounded Hilbert-valued harmonic sequence is constant here. Apply the lazy walk of (12) for arbitrarily many steps and compare adjacent sites by the $\ell^1$ first-difference estimate. Thus $\mathsf H$ is spatially and temporally constant within each patch.

### 7.2 Finite-volume transfer positivity

For any real linear combination $F$ of spatial translates of the two heads on one time bond, let $C_F(t)=\operatorname{Cov}_P(F_0,F_t)$. For $1\le t\le N-1$ it is nonnegative and log-convex at interior indices.

Here is a direct verification. Use consecutive spatial fields $U,V$ and temporal links $g_x$. The kinetic density for an edge $(x,y)$ is proportional to $\exp(2\beta\operatorname{Re}(g_x V_e g_y^{-1}U_e^{-1}))$ where real part is the quaternion component. Divide by its one-link Haar integral. After integrating all $g_x$ the kernel $K$ on the invariant subspace is the restriction of the product of central one-link convolutions. Indeed change variables in $V$ by that spatial gauge on invariant inputs. Each convolution is positive as a quadratic form by expansion of $e^{2\beta U\cdot V}$ in tensor powers, and the product expansion likewise sums nonnegative squared polynomial moments. Density of polynomials gives injectivity on invariants. Multiplication $M$ by the square root of the spatial weight gives $T=MKM$ compact positive self-adjoint and injective on this subspace. The averaged kernel and each invariant insertion annihilate its orthogonal complement. These are finite-volume bounded integral kernels.

Insert $F$ before integrating $g$ into that bond kernel, including the two $M$ factors, to give $B_F$. Interchanging $U,V$ and inverting temporal links reverses the electric plaquette up to conjugacy and also interchanges the two magnetic expressions. Their two sign changes preserve the head. Thus $B_F$ is self-adjoint. Let $J=B_F-(P F)T$. Successive slice integrations give
$$
 C_F(t)=\frac{\operatorname{Tr}(J T^{t-1} J T^{N-t-1})}{\operatorname{Tr}(T^N)}
 =\frac{\sum_{a,b}|J_{ab}|^2\lambda_b^{t-1}\lambda_a^{N-t-1}}
        {\sum_a\lambda_a^N}.                                               \tag{16}
$$
The eigenvalues are positive. Products are trace class and all normalizing constants cancel. Cauchy in this positive sum proves log-convexity. The proof is for the ordinary law. Neither a hard cut nor a single time-asymmetric tilt is assumed to preserve (16).

### 7.3 Removing the constant using the actual even head

On fixed patches the limiting scaled head $\beta E_h$ is
$$
 8(\mathsf G_{01}+\mathsf H_{01})\cdot\nabla_0\mathsf G_{kl},
 \qquad \nabla_i f(x)=f(x+\hat i)-f(x).
$$
At the root the formula for the magnetic difference is exact before the limit. At other fixed offsets the frame mismatch is $o(1)$ in every fixed moment by §5. The constant magnetic mode disappears in the difference. The electric constant must be tested.

Here are details of the two-point computation. For a spatial Fourier variable $p\in[-\pi,\pi]^3$ put $z_j=e^{ip_j}-1$, $h_p^2=\sum_{j=1}^3|z_j|^2$, $P_\perp=I-zz^*/h_p^2$, $2\cosh\omega_p=2+h_p^2$. Write $dp_*=dp/(2\pi)^3$. Values at the isolated zero can be assigned arbitrarily in these integrals. The exact-form projection has symbol exterior multiplication by the four-vector of forward differences times its adjoint divided by its squared length. This follows from the identity for $\mathcal L$ in §5 or directly by projecting onto the image of exterior multiplication. The image formula holds in the closure by cutting off frequencies near zero and approximating the resulting 1-cochain in $\ell^2$ by finite ones.

For one color, the electric block of $P_{\rm ex}/2$ at temporal frequency $q$ equals
$$
 \frac{|e^{iq}-1|^2 I+zz^*}{2(|e^{iq}-1|^2+h_p^2)}
 =\tfrac12 I-\frac{h_p^2 P_\perp}{2(|e^{iq}-1|^2+h_p^2)}.
$$
By closure, $\nabla_0\mathsf G_{kl}=\nabla_k\mathsf G_{0l}-\nabla_l\mathsf G_{0k}$. Put
$L_p=\binom{e_1^\top}{z_k e_l^\top-z_l e_k^\top}$.
For integer $t\ge1$ the cross-time covariance of the two components $(\mathsf G_{01},\nabla_0\mathsf G_{kl})$ at zero spatial displacement is
$$
 -\begin{pmatrix}A_t&C_t\\ C_t&B_t\end{pmatrix}
 =-\int \frac{h_p^2 e^{-t\omega_p}}{4\sinh\omega_p}
             L_p P_\perp L_p^*\,dp_* .                                    \tag{17}
$$
Indeed the constant in $q$ contributes only at zero time. The Fourier coefficient of $(2\cosh\omega-2\cos q)^{-1}$ is $e^{-|t|\omega}/(2\sinh\omega)$ by the two geometric series. The integral is real by $p\mapsto-p$, $B_t>0$, $C_t^2\le A_tB_t$ and $A_t\to0$.

Wick pairing of the two Gaussian factors at each of the two times, with the within-time pairing subtracted by centering, and independence of $\mathsf H$ give
$$
 \lim \beta^2 C_{E_h}(t)/64
   = 3(A_t B_t+C_t^2)-E|\mathsf H_{01}|^2 B_t                             \tag{18}
$$
along the subsequence. The cross term with three Gaussian variables vanishes. Formula (16) is nonnegative for **each fixed $t$** on all sufficiently late members. Dividing by $B_t$ in (18) gives $E|\mathsf H_{01}|^2\le6 A_t$ for every $t\ge1$. Now let $t$ increase within the limiting field. This forces the electric constant to vanish. Relabeling the axes in the same argument eliminates each component. The choice of root paths is immaterial for fixed comparisons since their discrepancies tend to zero. Thus every subsequential limit has the same Gaussian law, also jointly on the finitely many mutually escaping patches. This proves fixed-offset convergence, including the finite moments used below.

As a normalization check define $J_j(t)=\int h_p^j e^{-t\omega_p}/(4\sinh\omega_p)\,dp_*$. Cubic symmetry gives $A_t=2J_2/3$, $B_t=2J_4/3$ and $C_t=B_t/4$ for 112, zero for 123 in the displayed convention. The cross entry for 112 integrates $-\overline{z_2}$, whose real part is $|z_2|^2/2$. Scaling $p=y/t$ in a small neighborhood of zero, $h_p,\omega_p\sim|p|$, with the complement exponentially small, gives $A_t\sim(2\pi^2)^{-1}t^{-4}$ and $B_t\sim10\pi^{-2}t^{-6}$. Domination follows from $\omega_p\ge c|p|$ on the cube and $1/\sinh\omega_p\le C/|p|$. For either head,
$$
 \lim_{t\to\infty}t^{10}\left(\lim_{\beta\to\infty}\beta^2 C_{E_h}(t)\right)
 =960/\pi^4 .                                                             \tag{19}
$$
The inner limit is along the sides specified above with $t$ fixed. This order is essential. In particular (19) supplies no estimate of $\beta^2 R^{10} C_{E_h}(R)$.

## 8. P · Carrying a lower bound to the true growing distances

### 8.1 The site and a spatially differenced filled slice

For $F=E_h$ the fixed-$t$ limits of $\beta^2 C_F(t)$ are strictly positive. Their ratio at successive large integer times tends to one by (19). For every fixed $\eta>0$ choose a finite $T$ at which this ratio exceeds $e^{-\eta}$. Then take a common cutoff onset for $T,T+1$ and the earlier finite times. By log-convexity the subsequent finite-volume ratios are nondecreasing. Starting from the positive pair keeps them defined through the time circle. Thus
$$
 \beta^2 C_{E_h}(t)\ge c_\eta e^{-\eta t},\qquad 1\le t<N .                 \tag{20}
$$
This argument chooses $\eta$ **before** the onset. It gives no rate for an $\eta$ selected as a function of the cutoff. Variances at time zero are at most $C/\beta^2$ by the charge and two factors of curvature. The same upper bound holds for any linear combination with bounded sum of absolute coefficients.

The filled-box case needs a sign argument since correlations at different spatial displacements could cancel. For spatial translations $\tau_i$ by one step put
$$
 D_{\rm sp}=\prod_{i=1}^3(1-\tau_i),\quad
 A_\ell(t)=\sum_{x\in\{0,\ldots,\ell-1\}^3} \psi_h(t,x),\quad
 Z_\ell(t)=D_{\rm sp}^2 A_\ell(t)
         =\prod_{i=1}^3(1-\tau_i^\ell)\,D_{\rm sp} E_h(t,0).
$$
Here $\ell=\ell_0$ tends to infinity with $R$, and $Z_\ell$ is a time-slice observable, distinct from the scalar normalization $Z_s$. The second equality telescopes the long sums. There are eight widely separated corner stencils each of bounded size. Their joint fixed-offset limiting fields are independent by §7. The limiting $\beta^2 C_{Z_\ell}(t)$ is eight times the limiting covariance of the single stencil $D_{\rm sp} E_h$.

For clarity that limiting covariance is strictly positive and has no positive exponential rate. Put $a_p=e_1^\top P_\perp$, $b_p=(z_k e_l^\top-z_l e_k^\top)P_\perp$, $g_p=h_p^2/(4\sinh\omega_p)$, and $d(p)=\prod_{i=1}^3(1-e^{ip_i})$. Expand the two Wick contractions of (17) at arbitrary spatial displacements. Filtering both insertions gives the integral
$$
 96\int\!\!\int |d(p+q)|^2 g_p g_q e^{-t(\omega_p+\omega_q)}
 \|a_p\otimes b_q+b_p\otimes a_q\|^2\,dp_*\,dq_* .                         \tag{21}
$$
The factor 96 is $8^2\cdot3/2$. Expanding the square, the two diagonal terms agree after interchanging frequencies and the two cross terms give the second contraction. Subtraction of the mean removes the disconnected term. The integrand apart from the exponential is nonnegative and integrable. At $p=q$ with sufficiently small equal nonzero coordinates, $a_p$ and $b_p$ are nonzero and the symmetric tensor is nonzero for both heads, as is $d(2p)$. By continuity every neighborhood of zero energy contains a set of positive mass. For a finite positive measure with this property, the ratio of consecutive Laplace integrals tends to one. Indeed after exponential weighting, mass above any $\varepsilon$ is negligible in comparison to the mass below $\varepsilon/2$. Apply this to the factor $e^{-(\omega_p+\omega_q)}$. Hence the proof of (20) using (16) also yields, eventually,
$$
 \beta^2 C_{Z_\ell}(t)\ge c'_\eta e^{-\eta t},\qquad 1\le t<N.              \tag{22}
$$
The moving spatial support was handled by separated finite patches at fixed temporal offsets. No spatial Fourier limit of a growing Dirichlet kernel was taken.

### 8.2 Quantitative covariances and the exact-layer projection

Use one slot at the origin. Let $b$ be a radius, $Y_b$ all links based on the sphere of radius $b+1$, and $\mathcal O_b$ the entire exterior beyond $b$. The core lies inside whenever $b\ge\ell_0$. A site alone needs only $b\ge1$. Use $b\le2R$, and $N>8R+8$. For $X$ and $S$, respectively, use the following exterior tests at time $t=b+1$,
$$
 \Phi_X=E_h(t,0),\qquad \Phi_S=(D_{\rm sp}^2)^* Z_{\ell_0}(t),
$$
where the star reverses all translations. The sums of absolute coefficients in these tests are bounded by $1$ and $64\cdot64=4096$, respectively. They are supported outside the ball by their time coordinates, whether or not every link belongs to the single sphere. For the single filled signed core, translation invariance gives
$$
 \operatorname{Cov}_P(S,\Phi_S)=u\sum_{r=0}^{\ell_0-1} C_{Z_{\ell_0}}(t-r).
$$
The adjoint transfers the spatial difference to the full slice sum. No summand changes sign after extracting $u$. Keep the last summand and apply (22). Together with (20) this proves, writing $a_X'=d|u|$, $a_S'=|u|$, $j_X=b+1$, $j_S=b-\ell_0+2$,
$$
 |\operatorname{Cov}_P(Z,\Phi_Z)|\ge c_\eta a_Z'\beta^{-2} e^{-\eta j_Z},
 \qquad \operatorname{sd}_P(\Phi_Z)\le C/\beta,\qquad Z=X,S .              \tag{23}
$$
One can multiply the probe by the known source sign to make the pairing positive. No signed contribution from another core is being silently discarded.

Under the uncut law the exact sphere shields the central variables from all other exterior data. Consequently the **layer function**
$$
 F_Z(Y_b)=P[\Phi_Z\mid Y_b]
$$
has the same covariance with $Z$ and no larger variance. In fact $P[Z\mid\mathcal O_b]=P[Z\mid Y_b]$ and conditional independence follows by the width-one face factorization. Cauchy therefore gives
$$
 \boxed{\quad \|\ E_P[Z-PZ\mid Y_b]\ \|_2
   \ge c''_\eta a_Z'\beta^{-1}e^{-\eta j_Z} .\quad}                         \tag{24}
$$
At fixed $b$ the unscaled site version is $c_b/\beta$. This uses the actual integrated probability of a measurable probe. No lower bound is inferred from a single background assignment.

Use the *same bounded layer function* on the cut law. The covariance perturbation is at most $6\,P((G^+)^c)\|Z\|_\infty\|F_Z\|_\infty$ by the mixture identity. The variance perturbation of $F_Z$ costs at most $6P((G^+)^c)\|F_Z\|_\infty^2$. Since $\|Z\|_\infty\le32d|u|$ in one slot and $\|F_Z\|_\infty\le16\cdot4096$, (23) still holds for this layer function with a reduced constant for all sufficiently small fixed $\eta>0$ and all $b$ in range. Indeed $v\ge6R$ eventually for the small cubes, and the large cubes grow faster. Any larger requested $\eta$ follows by weakening a smaller one. This proves (24) for $P^+$ too. It avoids an incorrect Markov assertion across a cut spanning several radii.

For any group at trivial entry whose endpoint includes that sphere, $r^+_{0,\emptyset}(Z)$ is at least the square of (24) with changed constants. The result is unchanged in order by further removal of arbitrary mass $\le C e^{-\gamma R}$, choosing $\eta$ sufficiently small first. The bounded-probe covariance and second moment change by at most a fixed polynomial in $R$ times that mass. Positive histories cannot all be discarded at the allowed rate. The result is at $s=0$, which belongs to every required interpolation and works for either sign. For a small nonzero interpolation the proof survives whenever
$$
 (e^{32sV_0}-1)\,d |u|=o(a_Z'\beta^{-2}e^{-\eta j_Z})
$$
in the one-slot case, by the normalized likelihood ratio range. This window does not justify setting $s=1$.

### 8.3 What is refuted and what remains at the required radius

At any actual radius $R\le b<2R$, the bounds for the unnormalized projected standard deviations at zero tilt have the following orders, up to constants and the indicated quantifiers,
$$
 \frac{R^5}{\beta}c_\eta e^{-\eta(b+1)}
 \ \le\ \sqrt{r_{0,\emptyset}(X)}\ \le C R^5\beta^{-5/4},\qquad
 \frac{R}{\beta}c_\eta e^{-\eta(b-\ell_0+2)}
 \ \le\ \sqrt{r_{0,\emptyset}(S)}\ \le C R^5\beta^{-5/4}.                     \tag{25}
$$
Take an empty record to the indicated sphere in one slot. The upper bounds persist after the prescribed cut by (8). Consequences follow in the stated order.

1. A fixed positive exponential **in lattice distance**, even with polynomial prefactors, cannot upper bound either of these actual projected quantities. Choose $\eta$ smaller than that rate and then pass its onset. This also rules out exponentially small ordinary projected energy as a way to get an exponential failure probability by a bare maximal inequality. It does not rule out a distribution with bounded variance and rare exceptional histories.
2. If a proof moves the observation to a buffer $j_X=O(\log R)$ for the site or $j_S=O(\log R)$ from the far face of the filled core, keeping the required $R^5$ or $R$ scaling, the constant empty budget fails. Choose $\eta$ so small that the power of $R$ left after $e^{-\eta j_Z}$ is positive. A near-boundary approximation of that form cannot be justified by arbitrary deletion of $e^{-\gamma R}$ mass. Those shortened geometries differ from the actual $R$ to $2R-1$ radii.
3. At $j_Z$ comparable to $R$ no contradiction with a bounded scaled variance follows. Even a stretched exponential can satisfy the lower estimate. A mass in physical units multiplies the lattice distance by $a_m$. There is no inference against a physical mass gap from (20) or (25).

## 9. P · Finite record, conditional detectability and stopping

All inequalities in this section can be conditioned on a held history $\mathcal H$ using the corresponding normalized law. We use them below at trivial entry for the physical lower test. We do not assume (23) under arbitrary frozen histories.

### 9.1 Audit of readout estimates

If $U$ is a field variable and $F$ a future measurable tester, conditional projection and Cauchy give a lower bound on $\operatorname{Var}(E[U\mid\mathrm{record},\mathcal H]\mid\mathcal H)$ by the squared conditional covariance divided by the conditional variance of the record tester. For an approximating event $C$ with $P(C\triangle A\mid\mathcal H)\le\epsilon$, the numerator before squaring loses at most $\operatorname{osc}(U)\epsilon$ since the centered variable is bounded by its range. The variance of an indicator is at most $1/4$, giving the factor 4 in the question. Zero tester variance has zero covariance and only the trivial conclusion.

For each of $D$ coordinates take $M$ fresh bits, independent given the field and past, with the specified means. Clip $\widehat x=4(\overline B-1/2)$ coordinatewise to $[-1,1]$. Conditional Hoeffding gives $2D e^{-M\delta^2/8}$ for exceeding sup error $\delta$. Thresholding a $K$-Lipschitz statistic at zero costs in addition $P(|f(x)|\le K\delta\mid\mathcal H)$. I have no uniform estimate of that threshold mass. Integrating the squared-error tail instead gives
$$
 \|\widehat F-F\|_{2\mid\mathcal H}\le
 \sigma=K\sqrt{8(1+\log(2D))/M},\qquad
 r(U)\ge
 \frac{(|\operatorname{Cov}(U,F\mid\mathcal H)|
       -\operatorname{sd}(U\mid\mathcal H)\sigma)_+^2}
      {(\operatorname{sd}(F\mid\mathcal H)+\sigma)^2}.                     \tag{26}
$$
Extend $f$ from the product of unit spheres to the containing cube with the same Lipschitz constant by the infimum of $f(y)+K\|x-y\|_\infty$, clamping its range. Formula (26) is conditional Cauchy and the triangle inequality. It needs no threshold regularity.

For a directly available head, each unprojected four-coordinate quaternion estimate has conditional mean-square error at most $16/M$. Nearest unit normalization at most doubles the norm error, using an arbitrary fixed unit at zero. Telescoping unit products of lengths 4, 4 and 6 gives
$$
 \|\widehat E_h-E_h\|_{2\mid\mathcal H}
 \le 8(2\cdot4+4+6)8/\sqrt M=1152/\sqrt M .
$$
The deterministic ordinary center can be subtracted exactly.

**Unbiased version.** Use unprojected estimates and disjoint fresh readings for each factor occurrence, including conjugates of a repeated link. Quaternion inversion on an actual unit link is implemented by linear conjugation of the estimate, **without** dividing by the estimated squared norm. Independence here is conditional on the entire field and the past. Quaternion multiplication is real bilinear, hence product estimates are unbiased. Multiplicativity of the quaternion norm and the conditional second moments give error variance $\le v_j=(1+16/M)^j-1$ for a length-$j$ product.

Let $a,b,c$ denote the imaginary parts of the actual three words. Use independent centered error vectors $e_a,e_b,e_c$ conditional on the field. The three errors before the factor 8 are
$$
 e_a\cdot(c-b),\qquad a\cdot(e_c-e_b),\qquad e_a\cdot(e_c-e_b).
$$
They are conditionally orthogonal. Their variance sum is bounded by $4v_4+(v_6+v_4)+v_4(v_6+v_4)$. Thus
$$
 W=64[5v_4+v_6+v_4(v_6+v_4)]\le 28032/M\quad(M\ge1600).                  \tag{27}
$$
Indeed $M W$ has nonnegative coefficients in powers of $1/M$, and at 1600 it is less than 27514 by direct substitution of $101/100$. For any field-measurable $U$ the conditional covariance with the estimate is exact, and the tester variance is at most the true variance plus $W$. The denominator-only loss in the question follows. If the same read averages are reused the conditional product unbiasedness can fail, for instance on a link times its conjugate. For a signed linear combination of heads with total absolute coefficients $B$, independent blocks across heads give noise variance bounded by $B^2W$. It suffices to use the corresponding sum of coefficient squares when those blocks are disjoint.

With a data-dependent stop extend the noise independently to a full potential record. For the proxy equal to the direct head estimate upon completion and zero on failure, the squared error on completion is bounded in expectation by the full squared error, and on failure by $256$ times its probability. Thus the line-34 fallback in the manual note, $\sigma^2=W+256P(\tau<T\mid\mathcal H)$, is valid in (26) where $\tau<T$ denotes noncompletion. No conditional unbiasedness on the selected records is required.

### 9.2 Which bits are actually available

The time-translated $\Phi_Z$ of (23) can read links at $b+2$. Thus the direct word estimate (27) need not be a statistic of $Y_b$. For the **original** record use $F_Z(Y_b)$ computed by the uncut exterior integral instead. There are $J_b=4[(2b+3)^4-(2b+1)^4]$ links on this single sphere and $D=4J_b$ coordinates. A unit-speed tangent change in a single link differentiates $F_Z$ into the expected derivative of the tester and the covariance with the exterior action derivative. The latter log derivative has uncentered absolute value at most $12\beta$ from the six incident faces. The tester has absolute value at most $16B$ and single-link derivative at most $144B$, by the word telescoping bound. Cauchy bounds the covariance by $192B\beta$. These are uniform in the integrated exterior volume. With $B=1$ or $4096$ as above, a valid sup-norm Lipschitz constant is
$$
 K_b=\pi J_b B(144+192\beta).
$$
Indeed the spherical distance is at most $\pi/2$ times chord length and the four-coordinate Euclidean difference is at most twice the sup difference. Moving one link at a time proves the claim. We apply this **uncut** function as a bounded statistic also under the cut law. No differentiation of a hard cut is required.

Let $q_Z=c_\eta a_Z'\beta^{-2}e^{-\eta j_Z}$ be a lower bound in (23) after the transfer to $F_Z$ and any indicated cut. It suffices in (26) to choose
$$
 M\ \ge\ 8 K_b^2(1+\log(2D))
    \max\left\{\beta^2,\ (64d|u|/q_Z)^2\right\}.                           \tag{28}
$$
The numerator loses at most half and the denominator is $O(\beta^{-2})$. For the site the factor $d|u|/a_X'$ is one. For the filled sum it is $d$. At fixed $\eta$ the sufficient reading count per coordinate is polynomial in $R,\beta$ times $e^{2\eta j_Z}$. For each desired positive exponential allowance one can first choose a smaller fixed $\eta$ and then pass its onset. This is not a polynomial reading bound at $j_Z\asymp R$.

At $b=2R-1$ these are finitely many cycles of the **first** layer, before the first block limit. At $b=R$ in the single-layer 604324 experiment they are likewise finite. In the nested record at an inner layer the earlier layers have already completed their countable readings. The assertion there concerns a finite additional segment or the marginal statistic ignoring earlier noise. The original order puts countably many earlier readings before that segment. The unrestricted record contains it. If a common predictable stop is claimed to fail with probability at most $C e^{-\gamma R}$ under the ordinary law, define the bounded estimator to be zero whenever it is unavailable. Its covariance changes by at most $2\|Z\|_\infty16B C e^{-\gamma R}$ and its second moment error is at most a constant times $B^2 C e^{-\gamma R}$. With sufficiently small $\eta$ this preserves the lower bound. The same proof handles the ordinary cut by its retained mass. Without a failure estimate there is no assertion that the required bits have been taken. A deterministic stop at the empty history is already a failure of that budget.

There is an optional **different** channel for the very first layer. Prepend finite fresh reads of the exterior words $\Phi_Z$ at $2R$, all of whose links are outside the radius $2R-1$ balls in one slot. Include these with weight one. Every ordinary completed endpoint in §2 is unchanged by shielding. Before any stop, (27) with $M\ge\max(1600,28032 B^2\beta^2)$ gives a denominator of order $\beta^{-2}$ with exact covariance, by reading each factor separately. The estimates are uniformly bounded because each raw estimated quaternion has norm at most 4 and the word lengths are bounded. The same deletion price therefore works on this augmented channel. Its intermediate variance tests would have to be checked anew. One cannot insert extra unobserved factors into the original stopped record.

### 9.3 P · A uniform conditional budget on the part of a layer after many readings

There is an upper application of finite noisy readings which does work at the actual $R$ and every source strength. Take a group ending exactly at completion of a joint layer $Y_b$ with $R\le b<2R$. Take histories during its last layer. The posterior of $Z=S$ or $X$ at the terminal record under the **uncut** $P_s$ is a function $g_{s,Z}(Y_b)$ alone. The same shielding argument applies to all previous, more exterior readings. Set $L_Z=\operatorname{osc}Z$, $J=n J_b$, $D=4J$. On the layer, the uncut inner expectation is smooth with a Lipschitz constant at most
$$
 K_Z=12\pi\beta J L_Z .
$$
The source and tested variable have no explicit layer derivative. A varied link contributes by covariance with at most six incident trace derivatives of size at most $2\beta$ each. Integrating the resulting bound along link geodesics gives the stated constant. Extend this function to the coordinate cube preserving the range. The bound works for every real $s$ and all signs.

On the entire underlying exterior and observation channel the normalized likelihood ratio between $P_s$ and $P$ has logarithmic **oscillation** at most
$$
 w=48 n\beta[(2R+3)^4-(2R-1)^4].
$$
Compare the ordinary normalized radius-$R$ interior integrals at two exteriors. Each affected face changes by at most $4\beta$ and the normalization at most doubles the log price. The positive integrand $e^{sS}$ is common. The density for exterior events is the projection of this integral divided by its ordinary average. Here the underlying exterior means the sigma field of links outside the $R$ balls, together with the observation noises. In particular after any past, for an event $A$ on these variables,
$P_s(A\mid\mathcal H)\le e^w P(A\mid\mathcal H)$.
This is a ratio of conditional averages and uses $w$ once.

Take the first $M$ readings of each coordinate in this layer. Let $A$ be sup error larger than $\delta_0$ for the clipped estimator. Then $P(A)\le 2D e^{-M\delta_0^2/8}$. For all later pasts within this layer simultaneously, except on ordinary mass at most $2D e^{w-M\delta_0^2/8}/q$, the ordinary posterior probability of $A$ is at most $q e^{-w}$ by the maximal inequality. On those histories the tilted conditional risk of using $g_{s,Z}(\widehat Y_b)$ is at most $K_Z^2\delta_0^2+L_Z^2q$. It dominates the optimal conditional variance in (1). This is uniform in $s$ and signs since the bad event concerns only the measurements and the true coordinates.

For example, target any fixed variance $C_*>0$, use $L_Z\le L=32V_0$, $K=12\pi\beta J L$, $\delta_0=\sqrt{C_*}/(2K)$, $q=\min(1,C_*/(4L^2))$, and take
$$
 M\ge\frac{8}{\delta_0^2}\big[w+\gamma R+\log(2DR/q)\big].                 \tag{28a}
$$
The uncut bound is at most $C_*/2$ after those readings. Union over at most $R$ layers costs at most $e^{-\gamma R}$. By (7)–(8) the actual **cut** bound is at most $C_*$ after increasing the onset, with the additional failure $nB_0 e^{-3v+w_B}$. At fixed tuple (28a) costs $O_{n,h,C_*,\gamma}(R^{19}\beta^3)$ readings per coordinate on this schedule. They are finitely many within the prescribed infinite cycle. This is an upper bound on a sufficient reading count, without a numerical efficiency claim. It also controls the unobserved tail of that layer in the original extension when a stop was contemplated. It gives no budget before the indicated prefix. For a group ending deeper than the current layer, uncertainty of the remaining inner layers must still be added. Thus this result eliminates an infinite tail of conditional tests but leaves the empty and earlier histories open.

## 10. P · Length, the area of the boundary and the actual binder

There is a further test on the strength of the budget in §2. Assume the empty-entry group endpoint contains at least the first complete joint layer, with the same layer included for every sign. More observations only increase the empty projection norm. Work at $s=0$. The law and the charge event do not depend on the signs. For $Z=X$ or $S$ let $Z_a$ be one slot with its positive coefficient. If the empty budgets are all $\le C$ independently of $n$, orthogonality of the sign functions gives
$$
 \sum_a \operatorname{Var}_{P^+}(E_{P^+}[Z_a\mid\text{joint layer}])
 =2^{-n}\sum_{\epsilon}
 \operatorname{Var}_{P^+}(E_{P^+}[\sum_a\epsilon_a Z_a\mid\text{joint layer}])
 \le C .                                                                  \tag{29}
$$
No union over a random history enters (29). Each term dominates the projection onto just its own sphere. At $s=0$ the uncut single-slot variance is translation independent. In the cut problem comparison by the risk identity at empty history costs at most $2(32d |u_a|)^2 nB_0 e^{-4v+w_B}$ per slot. Repeating one label $n$ times is allowed, with distinct centers. Every fixed $n$ fits eventually since $N/R\to\infty$. First take the limsup in the cutoff for that fixed $n$. The uncut single-slot scaled variance on the first sphere has limsup at most $C/n$. Now let $n$ range over all fixed integers. Thus this particular whole-layer budget requires **vanishing** single-slot scaled variance at $b=2R-1$. At $s=0$ this applies separately to both $S$ and $X$.

For $X$ this condition implies vanishing $R^{10}$-rescaled two-head covariances at positive separated distances. Choose a smaller fixed $\delta'$ so the radius-$2R'-1$ balls have disjoint closures for the given physical separation. Conditional independence on the joint exterior and Cauchy give the product of the two single-slot projected norms, $o((R')^{-10})$. Since $R'/R$ has a positive limit, the assertion follows. It is compatible with (19), which took the fixed-offset limit first. There is no cited nonzero separated floor for these two wired derivative rows in this argument. The reflected difference at `EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean` 1725–1731 instead involves the difference of two curvature-quadratic tag channels.

**A refuted stronger reading.** Suppose the onset had to work uniformly in all admissible lengths on all sufficiently large sides, with a fixed empty bound for a first whole joint layer. Take $n=\lfloor e^{\xi R}\rfloor$, for example $\xi=1$, and sides admitting this many separated centers. One can take the geometric side sequence with $K(m)=m+4^m$ at fixed $\delta$, so that even a one-coordinate packing with steps $\lceil\delta/(3a_m)\rceil+1$ fits. This example uses only the geometric and coupling assumptions. It makes no assertion that further continuum premises hold on those sides. The simultaneous rough-event error and per-slot cut comparison decay exponentially. Use (24) at $b=2R-1$ with a fixed $\eta<\xi/4$ small enough for the cut error. Each single-slot projected variance is at least $c_\eta (a_Z')^2 \beta^{-2}e^{-4\eta R}$ up to a constant. The left side of (29) diverges. Thus that uniform extension fails for both heads. If an exception coefficient is allowed to grow so fast with $n$ that the test can discard every record at the proposed cutoff, the strengthened hypothesis would no longer impose the empty bound there.

**Limits and repair.** This is not a counterexample to the actual fixed-tuple binder. It also does not apply to an initial group that ends before a complete layer is revealed. Deterministic subdivisions within that layer can distribute the empty variance across $O(n)$ groups. After a complete joint shield, reveal individual slots, using the product rule of §4. Another sufficient input for the ordinary $X$ process alone is an exponential moment with base $D^n$ on its weighted bracket off an ordinary exponentially small event, instead of a uniform bound for the entire empty projection. For example if $V_X$ is the sum of squared widths of the weighted binary posterior increments, $E[1_G e^{\kappa V_X}]\le D^n$ and $P(G^c)\le C_{n,h,\delta}e^{-\gamma R}$, the conditional width inequality gives $E e^{2\lambda H-\lambda^2 V_X/2}\le1$. Cauchy gives $E[1_G e^{\lambda H}]\le D^{n/2}$ when $\lambda^2/2\le\kappa$. This change still needs a proof and leaves the $S$ law comparison separate.

The site test of 604324 is one-origin. Its own outer supremum over fields creates no arbitrary-$n$ union. The multiplication of the one-origin partition bounds uses $P e^{\sum u_a C_a}\le\prod_a M_{u_a}$ by conditional independence given the outer exterior and the one-slot supremum. Its loss in the log is extensive, and the site exceptions add at fixed $n$. Equation (29) should not be imposed on this other proof without checking the proposed extension.

## 11. P · A direct coercivity obstruction at the actual growing source

Consider the physical tilted negative log weight up to an additive constant,
$$
 \mathcal P_s=\beta\sum_p D_p-s\sum_a u_a C_a .
$$
At the all-unit field choose one slot, with axes $1,k,l$, and an abelian unit imaginary generator. Vary the positive links with bases in the translated cube $\{0,\ldots,\ell_0\}^4$ by angles $\lambda v_i(x)$ with
$$
 v_1(x)=(-1)^{x_0+x_k},\qquad v_l(x)=-\epsilon_a(-1)^{x_0+x_k},\qquad
 v_i=0\ \text{otherwise}.
$$
Outside this enlarged cube leave all values at the unit. The source reads only these bases, and all other sources are disjoint. Write $f=(-1)^{x_0+x_k}$ at a core site. Its electric plaquette angle is $-2\lambda f$, its present magnetic angle $2\epsilon_a\lambda f$, and the next magnetic angle $-2\epsilon_a\lambda f$. When $k=1$, the $\Delta_l v_1$ term is still zero. The temporal transport is the identity. Hence
$$
 E_h(x)=16\epsilon_a\sin^2(2\lambda)
       =64\epsilon_a\lambda^2+O(\lambda^4).
$$
There are at most $2(\ell_0+1)^4$ varied links and at most six incident faces per link. Each angle has modulus $\le4|\lambda|$ and $2(1-\cos\theta)\le\theta^2$. The coefficient of $\lambda^2$ from the Wilson cost is therefore $\le192\beta(\ell_0+1)^4\le3072\beta d$. The tilted source contributes **$-64s |u_a|d$**. Centering and scalar partition normalizers have no second derivative in this link variation. The active charge tests lie off the cube and are unchanged. Thus
$$
 s|u_a|>48\beta\quad\Longrightarrow\quad
 \left.\frac{d^2}{d\lambda^2}\mathcal P_s\right|_{\lambda=0}<0.             \tag{30}
$$
The sufficient threshold can be reduced to $3\beta(1+1/\ell_0)^4$ by keeping the size ratio. At every fixed $s>0$ and either sign this threshold is eventually exceeded. The variation has nonzero curl, hence it is no pure gauge direction. Already at $s=0$, an unpinned pure-gauge variation gives zero quadratic cost when a full gauge star remains free.

This is a direct check against the positive floor in `UnitForm.coercive` in the newer source below. If these variations are in its free space and the potential is the actual tilted action at the unit, the required coercivity is false. The argument does not apply when a different change of variables, held set or reference potential removes the variation. A repair using such a chart must explain the domain, control the retained mass under each tilt, restore its normalizing ratio, and estimate the resulting projected response. Section 6 explains why merely requiring small physical links through the filled core would lose that mass. This is an obstruction to a proposed input, with no conclusion that $r^+_{1,\mathcal H}(S)$ exceeds its budget.

## 12. Evidence and obligations

Paths in this table are under `LEAN/aperanton/Aperanton/` at the opening pin, except for the last row inspected at `8bc3679a0273e30157f2c65362db935c252f6efe`. This is source inspection without a build.

| Source | Role in the calculation |
|---|---|
| `LatticeGaugeModel4D.lean` 334–342, 469–472, 499–503, 566–576, 604–611, 654 | Fundamental carrier and trace, link convention, face, gauge and measure. |
| `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` 61, 75–79, 109, 146–160, 440–444 | `joint_moment` for any finite plaquette set at sides divisible by four, $0\le\beta\le N_i$. The singleton gain is for fundamental deficiency, excluding the opposite central element as well as generic large rotations. |
| `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` 162–178, 456–464, 4696–4708, `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` 329–335, 369–381, 714–757, `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758 | `icnrCurvQuadCovDerivRem`, `emCovDerivHead` and mix, row, switching, exponent and subtraction. |
| `TwoLoopRescaledSchedule4D.lean` 144–153, 246–264, 439–456, `EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean` 1610–1615, 1644–1667, 1725–1741 | `twoLoopSpacing`, `twoLoopBetaSchedule`, side growth and `su2_complete_of_cold_schedule_on_scalar_loop_rows`. The latter still asks for the all-label tower hypotheses. |
| `UVCompositeOperatorLocalization4D.lean` 369–374, 501–508, 522–527, 925–944, 2424–2444, `MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean` 342–352, 367–375 | Link bases, normalized ball conditional, radius, annulus average and core sum. |
| `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` 124–137, 704–716, 766–794, 807–840 | `boxTilt` and `JointExcessVarianceHyp`. Its retained inequality is pointwise at all radii and interpolation parameters. It also asks for the oscillation exponential and the exception bound. `jointMomentClause_of_jointExcessVariance` goes in the stated sufficient direction. |
| `MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D.lean` 219–223, 263–273, 339–349, 514–522 | `torusTiltMean_boxExcessVar`, `variance_condTiltMean_le`, `torusTiltMean_jointExcessVar`, `mul_sq_le_mul_sq_condMean_sub_mean`. They distinguish the negative mean excess from the pointwise hypothesis. In the disjoint-support uncut case the negative average excess is the true projection energy. No retained-cut or noisy-history upper bound is inferred from the identity. |
| `LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D.lean` 1415–1442 | `abs_mean_sub_response_of_links` uses `SetFrame`, chart, `NearMoves`, response, small parameters, support of the tested variable and a bound on a near-set complement. The filled-source charge restriction does not verify those hypotheses. |
| `LiftsOfAFewSetsOfLinksFromACoerciveSecondDerivativeAtTheUnitField4D.lean` 182–209, 1007–1019, `EveryFunctionOfASetOfLinksThatConstantRotationsKeepHasAResponse4D.lean` 1018–1026 at the second pin | `UnitForm.exists_nearMoves` needs a coercive second derivative on the specified free directions. `response_sets` assumes a rotation frame and gives the response of `centredOn` on the designated near law. Equations (14) and (30) concern direct use on physical links. |

The manual note `DOCS/SKYDIVE_POSTERIOR_ENERGY_REDUCTION_20261227.txt` was read through line 34, SHA-256 `96D0FD8135552AA15DEBCC48BFF41A9D98AF189457CC5C1496EF80903A50D00A`. Lines 26, 28, 30, 32 and 34 correspond respectively to the energy split, negative likelihood tail, noisy-cut odds, smooth readout and unbiased readout. Equation (3) audits the additional center-before-cap refinement in chat. The preceding local note 6A12E4 was checked at SHA-256 `26A49CAE60A8C1A525D9B5536F5286D54DDF913B41C0DA2D46F3C8D044F4380C`. These snapshots do not pin subsequently appended material.

The fourteen cited Lean files were compared by blob identity at the second pin with their working copies. In-memory arithmetic controls tested the phase variation in (30) at 784 signed and translated choices and telescoping of the one-dimensional filled sum for sides 2 through 70. A discrete Fourier quadrature checked 49 instances of the scalar temporal kernel identity in (17) with absolute error divided by one plus the absolute analytic answer below $5\cdot10^{-12}$. Integer substitution gives $1600 W_{1600}=2751353354642274406502400/10^{20}$. These controls do not establish a lattice asymptotic by simulation.

**Next checks for master.** For the actual one-slot budget at $s=0$ on a sphere with $b\asymp R$, prove a uniform upper bound for the scaled projection beyond (13), or refute it with a normalized layer probe improving (23) to a sufficiently large power-law floor. At growing $s|u|$ any direct unit-field coercivity proof must address (30). In a grouped argument test whether the first group spans the whole joint layer, since (29) is then compulsory. After a complete layer work with the conditional product over slots. The physical posterior-rough comparison (7)–(8) removes only that part of the failure event. The projected budget on the retained law, the outer supremum, all-label annulus, cold schedule and continuum mass gap are open here.
