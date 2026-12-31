# The common exterior test and the cost of changing the Wilson record law

**III · 27 December 2026 · Continuation of the mirror and signed scores paper**

## What changes

1. I give one optimization for the **single** exceptional event of (109). Its optimizer produces an event valid for the entire family of exteriors without a net, a union bound over exteriors or an exchange of supremum and probability. The exterior sampling likelihood must enter this optimization. A reduction to a local signed price at a fresh link then works for both (108) and (109). It uses the true noisy incoming posterior. All observations, including the uncharged suffixes, remain.
2. At the same fixed exponential rate the new price can be tested by integrating the signed function on **one copy of SU(2)** at each charged block. This removes the future-dependent squared contrast from the hypothesis. Equations (124)–(126) below specify exactly which weighted integral remains. I do not bound it by a uniform constant at fixed rate.
3. I prove a boundary obstruction already for the **first original noisy layer**, without observing the auxiliary layer. On the matched ordinary law the exterior and readings pass a test with probability at least $1-e^{-\Omega(R^3)}$. At each fixed exterior the same test has probability at most $e^{-\Omega(R^3)}$ under the global marginal reading law. The test uses a difference of two nearby parallel curvatures. Its proof is a local Wilson integration by parts with a bounded Fourier test. It requires no independence or mixing of distant plaquettes. This defeats a transfer of the global cap to each held law, even for the actual signed score after common deletion. It does not refute (109).
4. At a prescribed uncut history the earlier $R^{-5}$ rate improves to $\beta^\alpha R^{-5}$ for an explicit $\alpha>0$ in terms of root 2911. For the joint unconditioned test the larger elementary rate remains of order $\beta/R^5$.
5. For two clean fields differing in a small enough box I give a relative gauge construction and a derivative estimate from gauge covariance. They avoid moving a mirror through the entire exchange collar. I also give a metric comparison for the tail step in Theorem B, and a Wilson configuration for which truncating to the proposed ball loses the entire distance. The class and running at physical depth remain open.

## 1. Source audit and exact experiment

I used [III at 70fceda8](https://github.com/edwinboston1-svg/III/commit/70fceda8413fee177605e918e044fd03e701b9bb), including the [ledger](https://github.com/edwinboston1-svg/III/blob/70fceda8413fee177605e918e044fd03e701b9bb/LEAN/aperanton/Aperanton.lean), the [recursion page](https://github.com/edwinboston1-svg/III/blob/70fceda8413fee177605e918e044fd03e701b9bb/DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md) §§6, 11.3, 11.8–10, and the [handoff](https://github.com/edwinboston1-svg/III/blob/70fceda8413fee177605e918e044fd03e701b9bb/STDLIB/build/aperanton/exothen2/unify/hand_20261210b/handoff_1227/c917.md) §§3–5. Root 471 defines twoLoopBetaSchedule, 1690 gives joint_moment, 2911 gives exists_filling_of_box and 2912 gives recursion_closes. The imports there end at 2917. The later import of 2918 is treated in §10. The proof inputs called WQ916 §§1–7, Projected Wilson Comparisons (43)–(60), Fixed Thresholds (65)–(79), and Mirror and Signed Scores (80)–(113) are paper statements. For the separate 6C4C54 (19) I use the one-origin specification recorded in those papers. I do not identify it with the joint test. The use of a capped tangent in §3 builds on WQ916 (14)–(17). The local calculation in §6 uses the Wilson equation method of Signed Wilson Shells §6, with a difference that allows a finite lazy walk proof and an exponential probability estimate.

All constants in a fixed-rate claim, including the two positive $c_h$, rate $\lambda$, deletion exponent and exponential base, precede the tuple length $n$, ordered head list and $0<\delta\le r_*$. The onset and ordinary exceptional prefactor can depend on those data. Placements are uniform at $a_m d_\infty(z_i,z_j)\ge\delta/3$. One event per placement works for all sign vectors and all uses within it. A fixed finite intersection over head choices at the same places is also possible. Put
$$
 a_m=\ell/(2^m M_1),\quad R=\lfloor\delta/(16a_m)\rfloor,\quad
 N=2^{1+K(m)+m}M_1,\quad K(m)\ge m .
$$
On the schedule with convergent remainder,
$\beta=c_1\log R+(51/121)c_1\log\log R+O_\delta(1)$.
Eventually $\beta\ge1$, $4\mid N$, $\beta\le N$ and $N>8R+8$. In the two head tests use probability Haar on positive links and
$$
 D_p=|1-U_p|^2=2-\operatorname{ReTr}U_p,\qquad dP\propto e^{-\beta\sum_pD_p}\,dU .
$$
Count one face per base and increasing pair. Thus 1690 gives $P\exp[(\beta/48)\sum_{p\in A}D_p]\le\exp(C_*|A|/6)$ for distinct faces and $C_*=8+6\log 50$. Write $h=(1,k,l)=112,123$ and
$$
 \begin{aligned}
 E_h(x)&=8\operatorname{Im}U_{01}(x)\cdot
 \operatorname{Im}\big(U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)\big),\\
 \psi_h&=E_h-P E_h(0),\quad Y_j=z_j+\{0,\ldots,\lfloor R/2\rfloor\}^4,\quad d=|Y_j|,\quad
 u_j=\epsilon_j32R/c_{h_j},\\
 X&=d\sum_j u_j\psi_{h_j}(z_j),\qquad S=\sum_j u_j\sum_{x\in Y_j}\psi_{h_j}(x).
 \end{aligned}
$$
In particular $|E_h|\le16$. The ordinary centering stays fixed. The joint start is $P^o=P$ with $b=\log P e^S$. The local start is $P^o=Q_{*,W}$ with all bases outside the closed ball of radius $2R+1$ held and $b=\log\sup_{W'}Q_{*,W'} e^S$. For the **analysis only** let $Y$ be the exact layer of radius $2R+1$ and $P^y$ the interior law given it. Its density uses just the inside and crossing faces, independent of $W$. The local $b$ is unchanged even when analyzing $P^y$. In particular $b-\log P^y e^S$ need not be positive.

For a prefix $h$ of the original readings use
$$
 L_h=\prod_{(e,a,\eta)\in h}(1+\eta U_{e,a}/2)/2,\quad
 \nu_{t,h}(f)=\frac{P^o[L_h e^{tS}f]}{P^o[L_h e^{tS}]},\quad
 Z_t(h)=\frac{P^o[L_h e^{tS}]}{P^o L_h},\quad m(h)=\nu_{0,h}X. \tag{114}
$$
Here $0\le t\le1$ changes the full simultaneous source. For a continuation $v$ its tilted probability is $P^o[L_hL_v e^{tS}]/P^o[L_h e^{tS}]$, its likelihood ratio to ordinary is $Z_t(hv)/Z_t(h)$. A restart keeps the actual denominator at the start and the actual initial mean. Its earlier score must be paid separately.

Read from base radius $2R$ down to $R+1$, completing every layer. There are $s_f=\lceil\beta^2R^{12}\rceil$ readings per quaternion coordinate. Use the same order for all signs. In each layer first take $s=\lceil\beta^2R^8\rceil$ per coordinate in contiguous blocks on its separating interface, cycling coordinates, forest first, pendant long rectangles, short squares, then remaining nonforest links. Complete all other readings before moving on. The interface consists of layer links in faces meeting the strict inside by link base. With $h_0=2b_j-1$, $b_j=2R+1-j$, its count per box is $28h_0^3+12h_0^2$. The high tangential grids, low links and low-high inward normals give $12,16,12$ respectively in these two powers. Subtracting $4h_0^3+h_0^4-(h_0-1)^4$ forest links leaves $20h_0^3+18h_0^2-4h_0+1$. The sum is $600R^4+168R^3-72R^2-5R$. No earlier data touch the new nonroot vertices, even given $Y$. Gauge integration makes the forest data independent of invariant predictions, so its score is zero. Retain those bits as evidence.

Use the forest and pendant order of Fixed Thresholds §4. I allow all long closures to be charged at $s$ to make the first layer contiguous. Omitting their whole score costs $o(1)$ uniformly before imposing the cut. Indeed each has a private collinear side of length $\lceil10^5(1+12\beta)\log R\rceil$ missed by all earlier closures in the noisy tree parametrization. Given the rest, those raw links share no action face. Their one-link densities are exponential linear with parameter norm $\le12\beta$. Integration by parts in a unit invariant direction bounds Fisher information by $12\beta$. Translation up to $(1+12\beta)^{-1/2}$ thus has overlap at least $1/2$ by integrating the derivative. For an averaged translation on a mean-zero function of squared norm one, loss $D$ in squared norm is the mean squared deviation of translates from their average. Integrating the triangle square against the overlap bounds the squared change under each short translation by $8D$. Chaining at most $5\sqrt{1+12\beta}$ and averaging the final translate against Haar gives $2\le200(1+12\beta)D$. The end densities have supremum $\le C(1+12\beta)^{3/2}$ by a cap about their maxima. Cauchy on the ends therefore gives product density error $\le C(1+12\beta)^{3/2}e^{-(L-2)/(200(1+12\beta))}$ for length $L$. This is a relative likelihood estimate for any word, since likelihoods are nonnegative. The insertions miss the side. A polynomial count times $\|X\|_\infty+1$ still leaves $o(1)$. No such estimate is invoked on a short square.

For each charged block $i$ use either $a_i=s$ or
$k_0=\min(s,\lceil(1+\beta)^2R^4\log^7(2+R)\rceil)$ initial rounds, with $s$ throughout the first layer in the local test. The unshortened case covers (59) directly. In the joint shortened case long blocks may simply be left out as in (79). Set $\omega_i=(R-j+1)/R$ and
$$
 U_0=m(\varnothing)+b-\log Z_1(\varnothing),\qquad
 U_i-U_{i-1}=\Delta_i=\omega_i[\Delta m-\Delta\log Z_1]. \tag{115}
$$
The difference runs from the **actual parent** to its $a_i$ endpoint. Write $U$ for the terminal value. Between charged pieces keep the score constant while updating (114). If every bit is charged, summing gives the average of $m+b-\log Z_1$ over the $R$ completed layers. Under either schedule the number of block increments is $O(nR^4)$ and a polynomial absolute ceiling $C_c n^2R^9$ suffices. The $k_0$ test charges $O(nR^8\log^9R)$ bits plus $O(R^{11}\log^2R)$ when the first local layer is kept. The experiment still has $\Theta(n\beta^2R^{16})$ bits.

## 2. Audit of the signed reduction

### 2.1 Coefficients and optimization

At a bit, $p_t=1/2+\nu_{t,h}g/4$ for the queried coordinate $g$, $p=p_0$, $q=p_1$ and $B$ is its plus indicator. Bayes' rule gives
$$
 A=\frac{\operatorname{Cov}_{0,h}(X,g)}{4p(1-p)},\quad
 I=\int_0^1\frac{\operatorname{Cov}_{t,h}(S,g)}{4p_t(1-p_t)}\,dt
   =\operatorname{logit}q-\operatorname{logit}p .
$$
The centered site increment is $A(B-p)$. The realized log ratio has mean $-D_{\rm KL}(p\Vert q)$ and contrast $I$. Thus the charged increment is $\omega[D_{\rm KL}(p\Vert q)+(A-I)(B-p)]$. At a block with word laws $p_i,q_i$ its conditional mean is $\omega_iD_{\rm KL}(p_i\Vert q_i)$. The drift is positive in the signed score. This uses the probability of the full word after mixing over its hidden link.

Let $E_0$ be ordinary record expectation. For $L=e^{\kappa R}$, $0\le a\le\lambda$, maximize $E_0 H(aU-\log H)$ subject to $0\le H\le L$ and $E_0H=1$. The entropy chain rule uses the ordinary predictive probabilities of **every** bit. The maximizer is $H_a=\min(L,e^{aU-c_a})$ with $c_a$ determined by normalization, by the tangent inequality for the concave objective. Its free mass is $m_a=E_0[H_a1_{H_a<L}]>0$. Denote its normalized strictly free law by $\bar P_a$. The envelope derivative is $E_0H_a U$. The normalization shift is $\|U\|_\infty$-Lipschitz by monotonicity. At almost every $a$ capped derivatives vanish including at equality where differentiable, and $c_a'=\bar E_a U$. Hence the second derivative is $m_a\operatorname{Var}_{\bar P_a}U$. All operations here take place on a finite tree. For the joint start the value at $\lambda$ is precisely
$$
 \Phi_L=\lambda\sum_i\omega_i E_0 D_{\rm KL}(p_i\Vert q_i)+
 \int_0^\lambda(\lambda-a)m_a\!
   \sum_{r\ {\rm all\ bits}}\bar E_a[\pi_r(1-\pi_r)C_r^2]\,da . \tag{116}
$$
Here $\pi_r$ is the free-law conditional plus probability. $C_r$ equals the immediate contrast $1_{\rm charged}\omega(A-I)$ **plus** the free-law child contrast of the entire later score. Take a zero contribution on a forced branch. Here $a$ tilts the terminal record score, whereas $t$ in (114) tilts the physical source. Here $a$ tilts the terminal record score, whereas $t$ in (114) tilts the physical source. This is the martingale orthogonality identity for conditional means of the terminal score. The child contrast cannot be discarded. At another deterministic start add $\lambda U_0$. No factor $1/2$ multiplies this integral. For a cut law include its own centering and initial term. This verifies (108) and its (59) interpretation at their respective selections of bits.

### 2.2 Conditioning on the auxiliary layer for the proof

Let $\mu$ be the ordinary law of $Y$ and $D_W=dQ_{*,W}^Y/d\mu$. The only exterior dependence is through the law of this layer. $D_W$ is strictly positive, continuous in the finite exterior collar and $y$, and
$$
    |\log D_W|\le C\beta R^3,\qquad
    \int D_W(y)\,P_{\rm out}(dW)=1. \tag{117}
$$
Compare the changed crossing faces at cost $4\beta$ each twice, once for the denominator, then mix. $P_{\rm out}$ is the ordinary exterior marginal. Conditional on $Y=y$ the channel law is the one from $P^y$. Write $U^y$ for (115) evaluated in this analysis law. It is **not** the score used by the physical observer.

Uniformly on regular first-layer readings,
$$
 \sup_{W,y}|U^W-U^y|\le C_c. \tag{118}
$$
The comparison is on a common word, even for an arbitrarily unlikely $y$. To prove it, use the product reference of direct likelihoods on the first interface, normalized separately against Haar. For $a$ full rounds per coordinate take regularity to mean distance at most $1/256$ of twice the empirical sign means from the sphere. Irregularity costs $\le 8e^{-ca}$ per block uniformly at any hidden link. With empirical vector $w$ the per-round negative log likelihood has gradient $(v_i-w_i)/(4-v_i^2)$ and Hessian between $1/9$ and $1$ on the ball. At a nearest unit point the gradient norm is $\le1/768$. The spherical minimizer lies within $6/256$ by strong convexity, with radial gradient smaller than $1/32$. Taylor's formula therefore bounds the rise between $|v-v_*|^2/32$ and $|v-v_*|^2$. Integration in Haar polar coordinates gives a bounded exponential moment of $c a|v-v_*|^2$ even with a prior of log Lipschitz constant $12\beta$, for $a\gg(1+\beta)^2$.

For the product reference $\pi$, independent-copy symmetrization on each link and successive conditioning give $\log\pi e^{t(g-\pi g)}\le t^2 v(g)$ with $v(g)=C\sum_e{\rm Lip}_e(g)^2/a$. Indeed for one link the symmetric difference has even moments $\le C j!(C{\rm Lip}^2/a)^j$ by that radial estimate, and $(2j)!\ge(j!)^2$. The interface posterior has density proportional to $e^V$ with separate chord constants $\le12\beta$ from the six faces, also after other variables are integrated. Conditional on the interface the inside prediction $M$ and log partition $f$ are independent of the outside. All later bits in the prefix are included inside. Their separate constants are $\le C_c\beta R^5$ and $24\beta$, respectively. Entropy of this reweighting is $\le4v(V)$ by convexity between 1 and 2. The mean change is $\le4\sqrt{v(V)v(M)}$ by the entropy inequality. For the log of the mean exponential of $f$, comparison to $\pi f$ costs $\le2(v(V)+v(f))$ by Cauchy and Jensen on numerator and denominator.

At the first early endpoint $a=s$, the mean price is $C_c\beta^2 R^8/s=O_c(1)$ and the log price $O(R^{-5})$. This pays the whole first score because its weight is one and it telescopes **with** the initial term. At all subsequent scored endpoints and parents $a=s_f$, the respective prices are $O_c(R^{-4})$ and $O(R^{-9})$. There are $O(R^4)$ pairs. The same $b$ is used throughout and the long omission was already paid. This proves (118). The conditioning on $Y$ is removed by this estimate before interpreting the result. No such assertion follows for every irregular word or for a first layer shortened link by link.

There is also an implication from the local test to the joint one at **unchanged** $\lambda$. Use the contiguous $s$ version first. Compare at the joint first early endpoint using the product reference over all first interfaces. Given them, the insides factor, with each separate site constant bounded by the cost of one box. The price is $C_c n$. Later, since each early score telescopes within its layer, compare only $2R$ more endpoints at cost $O_c(nR^{-4})$ each. Conditional on the exteriors of the disjoint outer balls their field and record laws factor and $\log P e^S\le\sum b_i$ by integration. Consequently the joint score is at most the sum of the local scores plus $C_c n$ on regular data. Intersect the local events and integrate the product bound conditionally on the exteriors. This gives a fixed base raised to $n$ and the union of the allowed ordinary losses. Separation is eventually greater than $4R+4$. This argument never factors the unconditional noisy posterior. A blockwise comparison of the shortened sum could have incurred an extra factor $n$ in the exponent. Return to $s$ before using this argument.

## 3. A single optimization for every exterior

Use the increasing convex function
$$
 T_L(z)=
 \begin{cases} e^z&z\le\log L,\\ L(1+z-\log L)&z>\log L,\end{cases}
 \qquad T_L'(z)=\min(L,e^z).
$$
It obeys $T_L(z+c)\le e^cT_L(z)$ for $c\ge0$. In the joint case let $Z=\lambda U$ and $\mathcal T_L=E_0T_L(Z)$. Then
$$
         1+\Phi_L\le\mathcal T_L\le e^{\Phi_L}+O(\mathrm{poly}(R)/L)\qquad\text{(joint)} . \tag{119}
$$
Indeed $T_L(z)=\sup_{0\le h\le L}h(1+z-\log h)$. At the normalizing shift $c=c_\lambda$, $E_0T_L(Z-c)=1+\Phi_L-c$ and $c\le\Phi_L$. If $c\ge0$ use $e^c(1+\Phi_L-c)\le e^{\Phi_L}$. If $c<0$, use $|c|\le\|Z\|_\infty$ from normalization, $E_0Z\ge0$, $E_0\log H_\lambda\le0$ and $P_0(H_\lambda=L)\le1/L$. Thus
$c=E_0 Z-E_0\log H_\lambda-E_0(Z-c-\log L)_+\ge-2\|Z\|_\infty/L$.
Monotonicity gives the upper estimate.

Take care with the $n$ dependence. A bound $\mathcal T_L\le D^n$ only gives $\Phi_L\le D^n-1$ directly. For $L'=e^{\kappa' R}$ with $\kappa'<\kappa$, use the pointwise supremum for $T_{L'}(Z-n\log D)$ instead. Since $L'D^n\le L$ eventually and $T_{L'}(z-\log B)=B^{-1}T_{B L'}(z)$, this gives $\Phi_{L'}\le n\log D$. This is the required **linear** bound. One can avoid any cap change by specifying the test with shift $n\log D$ from the outset and requiring normalized price $\le1$.

In the local case use $E_0$ for the global joint marginal of $Y$ and the noisy word $h$. For any probability mixture $\rho$ of held exteriors define $D_\rho(y)=\int D_W(y)d\rho(W)$. The following quantity tests the common event for one sign,
$$
 \mathcal T_L^{\rm loc}=\max_\rho E_0 T_L\big(\log D_\rho(Y)+\lambda U^Y(h)\big). \tag{120}
$$
A bound by a constant implies (109) at deletion exponent $\kappa$, up to the regularity and cut comparisons. Conversely (109) at $\gamma$ bounds (120) for every $0<\kappa<\gamma$. Thus this is an equivalence with strict deletion slack and **no loss in the moment parameter**.

To prove it, the exterior collar is compact and (117) gives lower and upper density bounds for each fixed problem. The maximum exists by continuity under weak convergence of probability measures on that compact set. One can see compactness by diagonal extraction on a countable dense subset of continuous tests and the probability representation of positive functionals. Put $A=e^{\lambda U^Y}$ and $D_*=D_{\rho_*}$ at a maximizer. As a function of $v>0$, $T_L(\log v)$ equals $v$ through $L$ and $L(1+\log(v/L))$ thereafter. Its derivative is $\min(1,L/v)$. Differentiating along the segment to any point mass gives
$$
 E_0[D_W A\min(1,L/(D_*A))]
 \le E_0\min(D_*A,L)\le\mathcal T_L^{\rm loc}\quad\text{for every }W . \tag{121}
$$
Thus the **same** event $\{D_*A<L\}$ works for all $W$, with global ordinary complement at most $\mathcal T_L^{\rm loc}/L$. Intersect over the two signs and with regularity, then use (118). The density derivative and the actual $A$ are indispensable. Maximizing the density before integrating would impose a different condition.

Conversely, on a common regular good event use $T_L(\log v)\le v$, (118) and the given uniform integral. Off it, (117) and the polynomial score bound give a cost $\le C\mathrm{poly}(R)e^{(\kappa-\gamma)R}+o(1)$. This is uniform in $\rho$. The same optimization even works directly for the physical $U^W$ by using the mixture $\int D_W e^{\lambda U^W}d\rho$ inside the logarithm, with its own derivative towards $D_W e^{\lambda U^W}$. The separated form (120) is useful for conditioning in time. In particular the variable $\log D_\rho(Y)$ is **initial** in the analysis law. It cannot be inserted as a predictable observation into the original bit tree.

For the joint test put $D_\rho=1$ and omit $Y$. The analogous event requires no optimization over $\rho$. In both cases deletion is measured under a single ordinary law. A terminal $H$ capped relative to the held law for each exterior separately gives neither (121) nor its common event.

## 4. From the integrated contrast to one signed price on SU(2)

For either test (115), work under $E_0$ conditionally on the analysis layer if present. The analysis has the tower property at the actual parents. Use $z=\log D_\rho+\lambda U_{i-1}$ at a charged parent and set
$$
 B_L(z,v)=T_L(z+v)-T_L(z)-T'_L(z)v
     =v^2\int_0^1(1-t)e^{z+tv}1_{z+tv<\log L}\,dt . \tag{122}
$$
The integral identity follows by integrating the absolutely continuous derivative. For a joint normalized shift, subtract that shift from $z$ at the start and throughout. The index $t$ here is only a scalar segment parameter.

At a fresh block take the ordinary and fully tilted current link marginals $\mu_i,\mu_{i,1}$ at the incoming word, with the stipulated start. Define
$$
 f(g)=\omega_i[\nu_{0,h,g}X-m(h)],\quad
 l(g)=\log\nu_{0,h,g}e^S-\log Z_1(h)=\log(d\mu_{i,1}/d\mu_i)(g),\quad
 F=f-\omega_i l .
$$
The trial $g\in S^3$ is a disintegration, never a new query. If $\pi$ is the ordinary posterior of this link after the $a_i$ charged rounds,
$$
 \Delta_i=\pi F-\omega_i J,\qquad
 J=\log\pi e^l-\pi l\ge0. \tag{123}
$$
This is Bayes' formula including the direct word likelihood and its two normalizers. The derivative of $F$ in a unit rotation is
$\omega_i[\operatorname{Cov}_{0,h,g}(X,T_g)-\int_0^1\operatorname{Cov}_{t,h,g}(S,T_g)\,dt]$,
where $T_g$ is the Wilson log derivative from the six faces, $|T_g|\le12\beta$. Differentiate normalized integrals at the same trial. At nonfresh links direct derivative factors must be included if variable in the remaining integral. Here they are absent. For a cut use §7. This retains both times, both indices and both cross terms if squared.

Here is the new sufficient and necessary price up to strict slack in deletion. Put $z_0=\log D_\rho+\lambda U_0$. At each **true parent** set
$$
 \begin{aligned}
 \mathcal P_L
 &=E_0 T_L(z_0)+\sum_i E_0\mathcal R_{i,L}(z),\\
 \mathcal R_{i,L}(z)
 &=\lambda T'_L(z)\omega_i D_{\rm KL}(\mu_i\Vert\mu_{i,1})
       +\int B_L(z,\lambda F(g))\,d\mu_i(g).
 \end{aligned}\tag{124}
$$
All terms are nonnegative. Both divergences and contrasts concern the current **projected** link. The prior contains all actual incoming evidence. In particular the integral does not substitute a bare link law into future histories. Let $\mathcal T_L(\rho)$ denote the corresponding word price in (119) or (120) before any maximization. Then
$$
 \mathcal T_L(\rho)\le\mathcal P_L(\rho). \tag{125}
$$
Indeed replace the divergence by the word divergence and $\lambda F$ inside $B_L$ by $\lambda\Delta_i$ averaged over words. This gives $\mathcal T_L(\rho)$ **exactly**, by telescoping conditional expectations of $T_L$. Monotonicity, (123) and conditional Jensen show the inequality separately at each parent. The zero change at an uncharged observation is legitimate here because the next $z$ is unchanged and the next posterior is updated. In (116) those same observations can have nonzero conditional continuation contrasts.

For a fixed $\lambda>0$ the remaining requirement can therefore be written
$$
 \boxed{\displaystyle
 \mathcal P_{e^{\kappa R}}\le D^n\ \text{ jointly},\qquad
 \sup_\rho\mathcal P_{e^{\kappa R}}(\rho)\le D_0\ \text{ at one origin}.} \tag{126}
$$
The second, with unshortened contiguous first layer, suffices also for the first at smaller deletion exponent via §2.2 and the comparisons below. The two tests use their respective starts. No radius-by-radius factor $D$ may be spent. For example, after paying the start, the whole sum in the local condition has a constant allowance, hence an arithmetic average $O(R^{-4})$ over a positive-density class of closures. This includes the distribution of parents and $T'_L(z)$, with no division by small free masses.

### 4.1 Converse for the one-link price

I prove that passing the word test for all signs at $\gamma$ implies (126) at any $\kappa<\gamma$. The proof is useful because a direct sup bound on the microscopic derivative would fail at $k_0$. Choose $\kappa<\kappa_1<\kappa_2<\gamma$ and write $L_j=e^{\kappa_j R}$.

First, with ordinary exceptional cost $O(\mathrm{poly}(R)e^{-\kappa_2 R})$, at all charged parents
$$
                 \|f_i\|_\infty+\|F_i\|_\infty\le C_{n,c,\lambda,\gamma} R. \tag{127}
$$
For clarity one can choose a rate strictly between $\kappa_2$ and $\gamma$ in the following stopping argument. The terminal word score has a successful restricted moment by assumption and (118) in the local case. The conditional probability of a bad terminal event stays below $R^{-15}$ outside loss $R^{15}P_0({\rm bad})$ by stopping its conditional-probability martingale. The conditional successful exponential stays below $e^{A R}$ outside loss $D^n e^{-AR}$ with $A$ as large as needed. The score is a submartingale, so Jensen on the successful part and its polynomial range on the rest bound it above by $C R$ at each scored endpoint and parent, including the initial one. The product of the charged word likelihood ratios raised to $\omega_i$ is a nonnegative supermartingale by concavity. In the local analysis multiply it initially by $P^Y e^S/e^b$, whose ordinary expectation is at most one by disintegration. Its log stays below $AR$ off loss $e^{-AR}$. Adding that log to the score gives the site martingale. Both it and its negative are bounded above by $CR$ by simultaneous sign reversal under the same ordinary law. This resolves the possibly negative initial slack given $Y$.

Here are details for passing from sampled predictions to trial values. At a fresh parent the two link densities are mixtures of normalized $\exp(v\cdot g)$ with $|v|\le12\beta$, hence have log Lipschitz constant $12\beta$, lie in $[e^{-24\beta},e^{24\beta}]$ and $|l|\le48\beta$. Write $B=1+\beta$, $J_R=\log(2+R)$. The functions $f,l,F$, centered or not, extend analytically in the complexification of each angular chart $x\mapsto\exp(x)g$ to a polydisc of radii $8c/B$ with bound $C_{n,c_h}R^5$. In fact the exponent of each conditional weight changes by $O(c)$, so each positive integral divided by its central value stays within $1/4$ of one for small $c$ and admits a logarithm. Insertions cost their actual range. With $\rho_0=c/B$ let $A_u(g)$ be the gradient supremum in the angular ball of radius $\rho_0/4$. Then
$$
 \|A_u\|_\infty\le C B J_R^2(\|u\|_\infty+R^{-40}),\quad
 \mu_i A_u^2\le C B^2 J_R^5(\operatorname{Var}_{\mu_i}u+R^{-60}). \tag{128}
$$
To verify, Taylor truncate on the rescaled cube at degree $D=\lceil C_0 J_R\rceil$ per variable. Cauchy bounds of order $8^{-|\alpha|}$ times the polynomial ceiling give value and scaled derivative errors below $R^{-50}$ for large fixed $C_0$. On one line the Chebyshev coefficients are bounded by twice the supremum and the basis derivatives at zero by degree, giving the first estimate. On the cube the sum of coefficient squares is at most eight times the squared product Chebyshev norm. In the inner half cube each partial derivative of a basis element is bounded by $2D$. Cauchy over $(D+1)^3$ terms gives $O(D^5)$ after squaring. Apply to $u-\mu_i u$ and integrate in $g$. Each chart translation preserves Haar and changes the weight by at most $e^{12\sqrt3\beta\rho_0}$. The chart and inverse have uniformly bounded derivative there. This gives the second estimate.

If $\|f_i\|_\infty=T>1$, a cap of radius $c'/(B J_R^2)$ has one sign and magnitude $\ge3T/4$. Its inner quarter has conditional probability $\ge c'e^{-24\beta}(B J_R^2)^{-3}$. With conditional probability at least half there the empirical means place the spherical likelihood maximizer in the half cap, by Hoeffding and the convexity computation in §2.2 with the actual error. The posterior tail estimate there gives $|\pi f_i|\ge T/2$. The resulting word probability is bounded below by an inverse polynomial in $R$. At the first violating parent this would break the two endpoint bounds on the site martingale with at least that probability. This proves (127), after absorbing polynomial losses. No supremum over all possible histories has been inferred.


### 4.2 Paying the Jensen gap without estimating a terminal second moment

Let $z$ be the parent log argument including $\log D_\rho$. The ordinary probability of $z>(\kappa+\kappa_1)R/2$ is at most $\mathcal T_{L_1}(\rho)e^{-(\kappa+\kappa_1)R/2}$. This follows by the submartingale property of $T_{L_1}(z)$ and Markov. The same holds for each parent. Since $T_L$ and all differences here cost at most $L$ times a polynomial, deleting these parents and the failures in (127) **from the estimate of the error only** costs $o(1)$ after summing. Uniformity in $\rho$ is a bound on expectations. The actual event will still be (121).

At any other parent write $u=\lambda F(g)$, $v=\pi u$, and $a=a_i$. The gap to be estimated is the conditional mean of
$$
 T_L(z+u)-T_L(z+v)+T_L(z+v)-T_L(z+v-\lambda\omega_i J).
$$
The last difference costs at most $C B^2/a$ times $\pi T_{L_1}(z+u)$ on a regular word. Indeed $J\le C B^2/a$ by the centered moment estimate for $l$ in §2.2, and $T'_L\le T_{L_1}$. Irregular words cost $O(\mathrm{poly}(R)L e^{-ca})$. For the first difference subtract its posterior mean-zero linear part. Its remainder is at most
$\tfrac12(u-v)^2\max(T_L'(z+u),T_L'(z+v))$.
On a regular word restrict $g$ within angular distance $C\sqrt{R/a}$ of the likelihood maximum. The omitted conditional mass is $\le e^{-A R}$ for any prescribed fixed $A$ by increasing $C$. By (127)–(128),
$$
 |u-v|\le C B J_R^2 R\sqrt{R/a}+o(1)=o(1)
$$
there, including the mean contribution from the discarded tail. Take $A$ larger than $\kappa_2+\kappa+1$. The derivative maximum is thus at most twice $T'_L(z+u)$. For $u\ge1$,
$T'_L(z+u)\le C B_{L_1}(z,u)$, because $z$ lies at least two below $\log L_1$ eventually. Below the larger cap use $e^u-1-u\ge(1-2/e)e^u$, and above it the tangent remainder increases. The contribution on $u\ge1$ is bounded by
$C B^2 J_R^4 R^3/a$ times the raw parent price at $L_1$, using the raw version of (124) at that cap. This comparison alone would be circular if iterated at ever larger caps. The following refinement avoids that problem.

For $u\ge1$ on the restricted set the noisy increment $v-\lambda\omega_i J$ is within $o(1)$ of $u$, and is at least $1/2$. Thus $T'_L(z+u)\le C B_{L_1}(z,v-\lambda\omega_i J)$ directly, by the same argument with $1/2$ in place of one. This charges the **word** price. For $u<1$ the derivative costs at most $C e^z$. Two independent posterior samples, restricted now to $C'\sqrt{J_R/a}$ about the maximum for an unweighted variance calculation, give
$$
 E_i\operatorname{Var}_\pi u
 \le C B^2 J_R^6\operatorname{Var}_{\mu_i}u/a+O(R^{-40}).
$$
Indeed (128) controls the gradient over the joining arc at either sample, and the unconditional sample marginal at this parent is $\mu_i$. Choose $C'$ for posterior tail $R^{-100}$, use the polynomial range on the rest, and include the irregular-word bound. In particular
$\operatorname{Var}_{\mu_i}u\le 2 E_i v^2+O(R^{-40})$ by total variance. For $w=v-\lambda\omega_i J$ with $|w|\le C R$ one has
$$
 e^z w^2\le C(1+R) B_{L_1}(z,w).
$$
For $w<0$ use $e^w-1-w\gtrsim w^2/(1+|w|)$. For positive $w$ use the quadratic lower bound up to the cap and at least linear growth thereafter since $z\le\log L_1-2$. Also $e^z=T_{L_1}(z)$ and $E_i v^2\le 2 E_i w^2+C B^4/a^2+O(R^{-60})$. This bounds the small-output contribution by the word remainder times $C B^2 J_R^6(1+R)/a$ plus $C T_{L_1}(z)(B^6J_R^6/a^3+R^{-40})$. Finally the last difference involving $J$ can be paid directly by $C B^2/a$ times the **noisy** child price, since $T_L(z+v)\le e^{\lambda\omega_i J} T_L(z+w)$ on regular words.

The two coefficients multiplying summed word remainders tend to zero. Every expected parent and child price at $L_1$ is bounded by the terminal price at $L_1$. Since $O(nR^4)B^2/k_0=O(n/J_R^7)$, all other costs sum to $o(1)$ after the allowed onset. Therefore under the passing premise
$$
 0\le\mathcal P_L(\rho)-\mathcal T_L(\rho)=o(1)
 \quad\text{uniformly in the indicated mixtures and signs}. \tag{129}
$$
This proof uses no future test to change the physical transition. It controls a sum of conditional errors, with a separate stopping estimate for the trial ranges. The zero-order initial term in (124) can itself be expensive at one origin.

### 4.3 Relation to shortening, and what remains unpaid

Equations (119)–(129) work directly at $s$. They also work at $k_0$ in the selections above. For clarity, the comparison between them uses the earlier (95) only under a passing premise. The main arithmetic can be checked as follows. On a common path the removed suffix is
$\pi_s F-\pi_{k_0}F+\omega_i(J_{k_0}-J_s)$.
The $J$ errors sum to $O(n/J_R^7)$ on regular endpoints. For a passing selection the site martingale stays in $[-CR,CR]$ as in (127). Stopping before range failures and using $\cos(M/T)$ at $T=C'R$ large bounds its conditional variance sum by $O(R^3)$ except with any strictly smaller deletion exponent. In detail, conditional Taylor on $[-1,1]$ gives a loss of at least the variance divided by $4T^2$, so multiplying by the exponential of the accumulated variance divided by $4T^2$ yields a supermartingale with cosine at least $1/2$ while stopped. The link variances of $f$ follow by the two-sample argument above. For $l$ the individual log word ratio is bounded by $48\beta$, hence its square is bounded by $C B^2(\sqrt{q_i/p_i}-1)^2$. The word-to-link squared error is $O(B^2/a_i)$ by §2.2. The sum of $\omega_i$ times the conditional squared Hellinger distances is $O(R)$ by the positive supermartingale with factors $(q_i/p_i)^{\omega_i/2}\exp[\omega_i E_i(\sqrt{q_i/p_i}-1)^2/2]$ and the lower bound on the log likelihood product from the site and signed score bounds. For the latter use the joint start or sample $W$ initially, where the log slack is nonnegative. Hence $\sum\operatorname{Var}_{\mu_i} F_i\le C R^3$ on the retained paths.

On a regular pilot restrict to the cap of radius $\rho_0/16$, extend by the local chord Lipschitz constant and clip to the original range. At $\theta=R J_R$ the omitted-tail cost is bounded by $C\exp(C\theta R-c k_0/B^2)$. By (128) the uniform log price of one centered suffix is $O(\theta^2 B^2 J_R^4 R^2/k_0)=O(1/J_R)$, allowing averaging of the exponential excess. Its parent log price is at most $C\theta^2 B^2 J_R^5(\operatorname{Var}_{\mu_i} F_i+R^{-60})/k_0+O(e^{-R^2})$ since the posterior puts at least half its mass within the cap and (128) integrates the gradient supremum. Stop before overrunning the variance budget. Summation costs $O(R)$ and Markov at that $\theta$ gives an $O(1/J_R)$ error with arbitrarily prescribed exponential loss beyond the range stops. For the local difference the first layer is identical. The full first-interface estimate of §2.2 changes the later differences by at most a constant uniformly in $W$. This proves the asserted same-rate transfer with strict deletion slack. The earlier passage from the early score to the fully charged average also has its own passing premise and deletion slack in Projected Wilson Comparisons (47). No successful estimate follows from a comparison to itself.

In particular the remaining joint price is a sum of a current link entropy and a **nonlinear, signed** local response at its true accumulated argument. An unconditional estimate for a force norm, a projection under a separately tilted word, or a conditional second moment without control at the charged arguments does not bound (124). The next two sections quantify the scope of this statement.

## 5. A better rate at arbitrary uncut histories

The following uses the actual interior free of readings and exact pins. It is independent of a clean retained background. For each head with the ordinary posterior at any annular history, or after any one current trial link has been assigned, I get
$$
 |\nu_{0,h}\psi_h(z)|\le C\beta^{-\alpha},\qquad
 \alpha=-\log[(C_0+\epsilon)/(1+C_0)]/\log(8^4)>0,\quad \epsilon=2^{-36}. \tag{130}
$$
Here $C_0\ge1$ is the filling constant of 2911, enlarged if necessary. The subscript for the head and for the word in this formula represent different indices. The scale ratio eight replaces sixteen in the earlier pressure proof.

Indeed put $S_L$ equal to boxEnergy on the half-side $L$ box centered at the site and $m_L$ its minimum with non-InnerLink values held. Every face incident on an inner link is in the box. Let $l=2L$ and $r_l=(3l+1)(l-1)^3$. With $z(b)=\int e^{-b|1-g|^2}dg$, the conditional integral on the inner links satisfies
$$
 e^{-b m_L} z(6b)^{r_l}\le Z_L(b)\le z(b)^{r_l}.
$$
Use identity boundary gauges. Eliminate the incoming 0-link at each strictly internal vertex, by Haar translations in increasing time, leaving $4l(l-1)^3-(l-1)^4$ variables. Each transverse free link is a pivot of the preceding $0\mu$ face, low slices first. The remaining 0-links to the top wall use the 01 face one step back in direction 1 in increasing order there. The transverse links on the wall are fixed. These faces are distinct and the other three factors are known when the pivot is reached. Unit translations and inversion preserve Haar. Drop the other nonnegative charges. For the lower bound perturb the remaining minimizing links independently by the central density $e^{-6bD}/z(6b)$. The mean perturbation is a real $s\in[0,1]$ by conjugation invariance and antipodal pairing. Each face with $j$ distinct perturbed links increases in mean charge by at most $2(1-s^j)\le2j(1-s)$. The sum of $j$ is $6r_l$. Jensen cancels the mean action increase with the logarithm of the trial density. Also $b^{3/2}z(b)$ increases by substituting $v=b(1-\operatorname{Re}_{\mathbb H}g)$ in Haar's semicircle density.

For $T_L=(1-\epsilon)S_L-m_L$ it follows that $\log E e^{\beta T_L}\le C_\epsilon L^4$ conditionally, by using the two pressure bounds at $\epsilon\beta,\beta$. Put $X'=S_{L/8}$, $Y'=S_L-X'$. Root 2911 gives $m_L\le Y'+C_0\min(Y',(Y')^{4/5})$. For $u=q=(C_0+\epsilon)/(1+C_0),\,B'=0$ or $u=f=2\epsilon/(1+\epsilon),\,B'=C_0^5\epsilon^{-4}$ one has
$$
 (1-\epsilon)X'\le u(1-\epsilon)S_L+(1-u)(T_L+B').
$$
This is $(1-u)m_L\le(1-\epsilon)Y'+(1-u)B'$, using $C_0 y^{4/5}\le\epsilon y+C_0^5\epsilon^{-4}$. No enlargement to $2L$ is required. Starting at half-side 4 take $J=\lfloor\log_{8^4}\beta\rfloor$ steps of $q$, then $J$ of $f$, expanding by eight each time. The positive weights on the $T_L$ sum to at most one, and those on $B'$ sum to at most $q^J$. With $H=8^4$, $qH>1$, $f H^2<1$, Hölder and the conditional estimate at each scale give
$$
 \log E e^{(1-\epsilon)\beta S_4}
 \le C_\epsilon(q^J H^J+\beta q^J+\beta q^J f^J H^{2J})
 \le C_\epsilon\beta^{1-\alpha}.
$$
The deterministic endpoint bound uses $D_p\le4$. The largest radius is $\le4\sqrt\beta$, well inside the smallest shell. The same applies to the ordinary centering. Jensen and $|E_h|\le8D_{01}+4D_{kl}+4D_{kl}^{\rm shifted}$ give (130). No tilted version at the core was used.

The uncut log partitions at two arbitrary annular histories or starts differ by at most $C n\beta R^3$. Compare exterior values at the radius-$R$ balls, counting at most $6[(2R+3)^4-(2R-1)^4]$ crossing faces per ball with log costs $4\beta$ twice. All evidence misses the inside. Integrate the same positive $e^{tS}$ and mix the kernels. This includes the exterior supremum. Hence the fully charged weighted sum, or its continuation starting at any bit with the actual initial terms, has absolute value at most $C_c n(R^5\beta^{-\alpha}+\beta R^3)$ by summation by parts.

For $s$ and $k_0$ the following **unrestricted uncut** bound holds also at any exterior start and after any given prefix, with the past score excluded and the indicated start included,
$$
 E_{\rm in}\exp\{\beta^\alpha R^{-5}|U_{\rm future}|\}\le e^{C_c n}. \tag{131}
$$
Here $E_{\rm in}$ samples the future under that actual ordinary conditional law. To verify, first take contiguous early blocks. In an unfinished layer the remaining interval of the early sum has the same deterministic range bound as above. For a wholly fresh layer use the early endpoint and product reference of §2.2 with $a=s$. The respective variance proxies for its interface tilt and site function are $C n R^{-5}$ and $C_c nR^5$. Conditional Jensen for the later posterior mean and Cauchy on the early reweighting give a centered site-difference log moment at $\theta$ bounded by $C_c n(R^{-5}+\theta^2R^5)$ on regular early words. To see the centering explicitly, use the product inequality on $V+\theta M$ and Jensen below on $V$, then add $4|\theta|\sqrt{v(V)v(M)}$. On an irregular entrance replace this difference by zero for the auxiliary moment. Iterate over layers. At $|\theta|\le4\beta^\alpha R^{-5}$ the total is $o(n)$. The late log changes cost $C n\beta R^4$ by the surface bound.

For further shortening, keep a partially observed block at its actual difference, paid once by the deterministic range for each of its endpoints. Fresh later blocks within that layer as well as the other layers allow the suffix formula of §4.3. The crude chord constant for $F$ is $C_c n(1+\beta)R^5$ by comparing ordinary weights or differentiating (114). Conditional Jensen and §2.2 bound the centered suffix log moment by $C_c\theta^2 n^2(1+\beta)^2 R^{10}/k_0$ per block at a regular pilot. Again set to zero on irregular entries for this auxiliary estimate. The summed price is $O_c(n^3\beta^{2\alpha}/\log^7(2+R))=o(n)$. The $J$ terms cost $O(n/\log^7(2+R))$ on regular words. On the exceptional pilot or endpoint failures the crude scaled score costs at most $\exp(C_c n^2\beta^\alpha R^4)$, dominated by $O(nR^4)e^{-c k_0}$. Use Hölder with exponents $2,4,4$ on the baseline and the two errors. For the long omissions an incoming prefix within one long word separates off at most that one partial word. Later private sides still have the proved comparison. This proves (131).

For the unconditioned joint score the same proof with $\lambda_R=\beta/(768d\max|u_i|)$ works by bounding the full endpoints at $2\lambda_R$ by 1690. Indeed $P e^{(\beta/384)\sum|\psi_{h_i}(z_i)|}\le e^{C_*n}$ by the three-face bound, at most $3n$ faces and a second payment for centering. Conditional Jensen and averaging suffice. The remaining prices above still vanish after changing $\beta^\alpha$ to a fixed multiple of $\beta$. This verifies (110). On the real schedule these two elementary rates are $\Theta_\delta((\log R)^\alpha/R^5)$ and $\Theta_\delta((\log R)/R^5)$. The former is a gain for arbitrary restarts only. Neither is a fixed positive rate.

## 6. A quantitative obstruction on the first noisy layer itself

Here $P_{\rm rec}$ is the global ordinary distribution of the actual word and $P_W$ its distribution under $Q_{*,W}$, with no exact layer in the word. Let $P_{\rm out}$ be as in (117).

**Theorem.** There are constants $c>0$ and tests $A_W$ of just the first original layer's completed bits such that, eventually,
$$
 \sup_W P_{\rm rec}(A_W)\le e^{-c R^3},\qquad
 \int P_W(A_W^c)\,dP_{\rm out}(W)\le e^{-cR^3}. \tag{132}
$$
This distinguishes the matched perimeter from an independently chosen exterior even after integrating out the entire intermediate layer. Using an open link across that missing layer would not establish (132).

### 6.1 The local finite-range calculation

On the high time face put $x$ at time $2R$ relative to the origin, well away from the edges. At $x$ and at $x'=x+2\hat0$ use the local three-vectors
$$
 Z_x=\sqrt{2\beta}\ \operatorname{Im}\big[U_{12}(x)-
           U_3(x)U_{12}(x+\hat3)U_3(x)^{-1}\big].
$$
Use $Z_{x'}$ with the identical convention. The first uses links based in layer $2R$. The other uses only $W$, at $2R+2$. Set $A_x=\operatorname{sinc}|Z_x|$ with value one at zero. This bounded invariant function is the sphere average of $e^{i u\cdot Z_x}$ over unit $u$ in three dimensions. It needs no shared frame across the two planes.

I give a local conditional proof of the estimates needed below. On oriented lattice cochains with increasing labels use ordinary cubical coboundary $d$ and its counting adjoint. Then $dd^*+d^*d=\Delta$ acts by the positive nearest-neighbor Laplacian on every component, by expansion and commutation of differences. Let $P_{\rm rw}=1-\Delta/16$ and
$$
 H_T=\frac1{16}\sum_{j=0}^{T-1}P_{\rm rw}^j,\qquad
 h_x=(\delta_x-\delta_{x+\hat3})e_{12}.
$$
Thus $\Delta H_T=1-P_{\rm rw}^T$. The kernel of $P_{\rm rw}$ stays put with probability $1/2$ and moves to each neighbor with probability $1/16$. In particular
$\|P_{\rm rw}^T h_x\|_1\le C/\sqrt T$.
For example at each step take with probability $1/8$ a fair choice between staying and moving in positive direction 3. The remainder is a probability measure. Conditional on which steps have this choice, the translate difference of the binomial law has norm twice its maximum by unimodality, at most $C/\sqrt{k+1}$ for $k$ such steps by the central binomial estimate. The binomial lower tail for $k$ gives the result.

All calculations for fixed $T$ fit within a padded cube of half-side $T+12$ about $x$. Freeze links outside the cube by base. Use an interior coordinate tree based at $x$ for transports $g_v$, and write $F_p=\operatorname{Im}(g_v U_p g_v^{-1})$ where $v$ is the base. Let $Y_p=\sqrt{2\beta}F_p$. Use paths inside the padded cube, for instance ordered coordinates first to last. Define two nonnegative local random variables
$$
 E_T=\sum_{p\ {\rm in\ pad}}\beta D_p,\qquad
 B_T=\sum_p w_p\beta D_p,\qquad
 w_p=\sqrt T\big(|P_{\rm rw}^T h_x|+|P_{\rm rw}^T h_{x'}|\big)_p .
$$
Enlarge the pad of faces by two if needed, still with the supports of all variations strictly inside. The weights are deterministic with sum $\le C$ independent of $T$. Write $E_b$ for conditional expectation with the pad exterior fixed. Call the pad regular if $E_b E_T\le K_T$ and $E_b B_T\le K$, with $K$ independent of $T$. The following errors on such pads are uniform for $|u|,|v|\le1$,
$$
 \left|E_b e^{i(u\cdot Z_x+v\cdot Z_{x'})}
  -\exp\big(-\tfrac12\langle d^*H_T h,d^*h\rangle\big)\right|
 \le C\sqrt{K/T}+C_T(1+K_T)/\sqrt\beta,\qquad
 h=u h_x+v h_{x'} . \tag{133}
$$
Pairing includes color.

**Proof.** Tree-gauged links in the finite pad are within $C_T(\sum D_p)^{1/2}$ of one. Each tree loop fills by commuting the coordinate steps and cancelling inverses in the rectangular pad. The same estimate applies to transport changes. Every error from replacing a framed face by the signed curl of the imaginary tree-gauged links is $\le C_T\sum D_p$ by telescoping the four letters. In particular $|dF|\le C_T\sum D_p$, and replacing $u\cdot Z_x+v\cdot Z_{x'}$ by $\langle h,Y\rangle$ has conditional mean absolute error $\le C_T K_T/\sqrt\beta$. These estimates are global on the finite pad, using $|1-q|^2=2(1-\operatorname{Re}_{\mathbb H}q)$ and $|\operatorname{Im}q|\le |1-q|$.

For link $e$ at $v_0$ vary it by left multiplication with generator $g_{v_0}^{-1}a g_{v_0}$ for a unit imaginary color $a$. This is divergence free for its Haar variable. If its own edge occurs on the tree route to its base, it must be the last inverse edge, and the variational field equals right multiplication with generator independent of this edge. Otherwise it is a fixed left generator. Denote this derivative by $\partial_{e,a}$. Differentiating the real trace of each incident face gives
$$
 -\partial_{e,a}\log{\rm weight}=2\beta\,a\cdot J_e,\qquad
 |J_e-(d^*F)_e|\le C_T\sum D_p .
$$
Indeed positive incidence contributes the imaginary part of the face cycled to the insertion and negative incidence its negative, transported into the frame at the base of the link. Replacing that short transport in tree gauge by identity costs its chord times twice the size of the imaginary face. Also
$\partial_{e,a}F_p=[p:e]a+O_T((\sum D_p)^{1/2})$
with the signed incidence $[p:e]$. Differentiating a moving frame adds a commutator with the imaginary face, of at most twice its norm per path occurrence. These are pointwise bounds before averaging.

Decompose $\langle h,Y\rangle$ using $h=P_{\rm rw}^T h+dd^*H_T h+d^*dH_T h$. The first part has conditional first absolute moment $\le C\sqrt{K/T}$ by weighted Cauchy. The last term and the replacement of $d^*F$ by $J$ in the middle cost $C_T K_T/\sqrt\beta$. For $\chi(t)=E_b e^{it\langle h,Y\rangle}$, integration by parts on that middle term gives
$$
 |\chi'(t)+t\,\langle d^*H_T h,d^*h\rangle\chi(t)|
    \le C\sqrt{K/T}+C_T(1+K_T)/\sqrt\beta\quad(0\le t\le1).
$$
The $\sqrt{2\beta}$ in each slot cancels the $2\beta$ in the force. The scalar coefficient is nonnegative since $P_{\rm rw}$ has spectrum in $[0,1]$ and commutes with $d^*$. Integrating from $\chi(0)=1$ and making the preceding frame comparison proves (133). The test involves only finitely many derivatives at fixed $T$. No limiting Gibbs state or continuum Gaussian approximation was assumed.

### 6.2 Strict signal and exponential testing

For $\xi$ on the frequency torus put $t_j=2-2\cos\xi_j$ and use normalized Fourier measure. The self and cross coefficients of (133) converge as $T\to\infty$ to
$$
 k_d=\int \cos(d\xi_0)\frac{t_3(t_1+t_2)}{t_0+t_1+t_2+t_3}\,d\xi,\qquad d=0,2 .
$$
The symbol of $d^*$ on the 12 component has squared length $t_1+t_2$. The bounded multiplier gives convergence by dominated convergence, uniformly for the displayed color vectors. Also $k_0\le 2$ here, where $k_0$ in this subsection denotes the Fourier variance only. For $A=t_1+t_2+t_3>0$ the average of $\cos(2\xi_0)/(A+2-2\cos\xi_0)$ is strictly positive. Expand geometrically in $2\cos\xi_0/(A+2)$, whose powers have nonnegative Fourier coefficients. The second power alone gives $1/(A+2)^3$. Thus $k_2\ge 8/14^3=1/343$. Averaging the two unit colors independently, with dot product uniform on $[-1,1]$, yields
$$
 m=e^{-k_0/2},\qquad
 \Delta=e^{-k_0}\left(\frac{\sinh k_2}{k_2}-1\right)
 \ge \frac{1}{54\cdot343^2}>0 . \tag{134}
$$
Here $e^2<9$. Equations (133)–(134) imply $|E_b A_x-m|\le\varepsilon$ and $E_b[(A_x-m)(A_{x'}-m)]\ge\Delta-\varepsilon$ on regular pads, for arbitrary fixed $\varepsilon>0$ by choosing $K$ first, then $T$ sufficiently large, $K_T$ next and $\beta$ sufficiently large last. Only unit colors and zero colors are needed.

Here is why almost all pads are regular with the exponential precision needed. Pack $M\asymp_T R^3$ disjoint padded cubes centered on $x$'s with three tangential coordinates in $[-R,R]$, on a grid of spacing $4(T+20)$. Include a collar so no action face touches two free pads. Conditional on their common complement the interiors are independent, including their corresponding noises. Use exactly the faces whose links and tree paths occur in the estimates, strictly in the pad or meeting only its own fixed collar. No face is duplicated between pads. For the unweighted totals 1690 bounds the log moment at $1/48$ by $C_T M$. For weights $0\le w\le C$, increase $C$ to bound also the sum in one pad and to be at least one. The weighted log moment at $1/(48C)$ is $\le C_* M/6$. Indeed write $w/C=\int_0^1 1_{w/C>t}\,dt$ and use Hölder on the finitely many different level sets **on the log moment**, then apply 1690. Jensen passes both bounds to the sums of conditional expectations given the common complement. Thus for any fixed $\varepsilon$ the chance more than $\varepsilon M$ pads fail either threshold is $O(e^{-c M})$, by choosing $K$ depending only on $\varepsilon$ and $K_T$ depending also on $T$. This order prevents the factor $\sqrt{K/T}$ in (133) from growing with the volume of the pad.

Use the projected twice-empirical sign means on the first layer to form $\widehat A_x$ with the same definition as $A_x$. Each estimated link has conditional expected chord error $O(s_f^{-1/2})$, even at an arbitrary hidden field, by the sample variance and radial projection with a fixed tie rule. The sphere average formula and telescoping imply expected observable error $O(\sqrt{\beta/s_f})$. No inference of an exact pin has been made. Define
$$
 A_W=\left\{\sum_x(\widehat A_x-m)(A_{x'}(W)-m)\ge M\Delta/2\right\}. \tag{135}
$$
Take $\varepsilon<\Delta/100$. Under the matched joint law the conditional mean of the sum is at least $3M\Delta/4$ on the stated good complement for large $R$, since each discarded summand has magnitude $\le4$. Under $P_{\rm rec}$ for **any fixed** $W$, use the common complement in the global field generating the word. The factors $A_{x'}(W)-m$ are deterministic and bounded by two. The conditional mean is at most $M\Delta/4$ on the same kind of good complement. Each summand lies in $[-4,4]$. Conditional independence and Hoeffding now give (132), with a conditional tail $\le e^{-M\Delta^2/512}$ in addition to the bad-pad bound. This proof uses a fixed-size test after the constants are chosen. The circumference of the torus grows fast enough for every pad. It uses the high face of the actual link-base annulus, not an intermediate exact readout.

### 6.3 Consequences for signed scores and for common deletion

Write $r_W(h)=dP_W/dP_{\rm rec}$ for the density on words alone. Then $|\log r_W|\le C\beta R^3$ by (117) and conditional expectation. Under the matched law,
$$
 \Pr\{\log r_W<cR^3/2\}\le e^{-cR^3}+e^{-cR^3/2}. \tag{136}
$$
Indeed intersect with (135) and change measure at fixed $W$. Hence outside an $e^{-\Omega(R^3)}$ set of exteriors, the $P_W$ probability of the exception in (136) is $e^{-\Omega(R^3)}$, with smaller constants. This remains true under **any** terminal density bounded by $e^{\kappa R}$ relative to that held base, including the optimizing one. The same set of words where $\log r_W\ge cR^3/2$ has probability $\le e^{\kappa R-cR^3/2}$ under any such density relative to $P_{\rm rec}$ at fixed $W$. A fortiori the two capped domains cannot be interchanged. This includes the domain with no auxiliary layer. The history formation cost in relative entropy is at least $c'R^3$ on average, while the logarithm of the global cap is only $\kappa R$. In terms of bare $\beta$ the boundary exponent has scale $\Theta_\delta(e^{3\beta/c_1}\beta^{-153/121})$.

More precisely, take **any** common ordinary event $G$ of loss $\le C e^{-\gamma R}$, allowed to use $Y$ and the word. At each of the actual heads and either sign use its own $U^W$ and exterior normalizer. Since the matched exterior mixture restores $P$,
$$
 E_{\rm match} U^W
 = E_{\rm out}[b-\log Q_{*,W}e^S]
    +\sum_i\omega_i E_{\rm match}D_{\rm KL}(p_i^W\Vert q_i^W)\ge0 .
$$
In particular the site start vanishes only **after** mixing. The likelihood and score ranges are polynomial, so deleting $G^c$ and the exceptional paths in (136) changes their means by $o(1)$. Jensen on what remains gives for every fixed $\theta>0$ and every fixed $\lambda>0$,
$$
 \sup_W E_{W}[1_G\exp\{\lambda U^W+\theta\log r_W\}]
 \ \ge\ \exp(\theta c R^3/2-o(1)). \tag{137}
$$
One may instead keep $G$ and integrate over $W$ on the left. Here $E_W$ samples the joint auxiliary variable and true word from the held start, and $r_W$ is still the word density. The bound also holds with the actual completed score. Intersecting $G$ with the common cut event of §7 and using its sampling comparison gives the cut version. For densities computed from cut word laws the log change is $o(1)$ there. If desired for a typical exterior with a capped held optimizer, the common deleted mass averaged over $W$ after reweighting is at most $C e^{(\kappa-\gamma)R}$ when $\kappa<\gamma$.

Thus any strategy which pays an extra positive fixed power of the exterior sampling ratio on the matched paths fails on the actual source, including on common good records. The true test uses **no such extra power**. Equation (121) allows the optimizing mixture to keep these large likelihoods in their proper place. Neither (136) nor (137) implies that the signed response itself is large. The proof of (132) is under the ordinary matched law required in (109). I did not apply the ordinary 1690 estimate to the endpoint physical tilt.

## 7. Fixed cut and moving-boundary audit

Use $k=\lfloor R/8\rfloor$, $v=6k^4$, all closed translates of $\{0,\ldots,k\}^4$ in base annuli $R+1,\ldots,2R-1$, and the sum $D_C$ of the six positive charges based on each smaller $k^4$ cube. The lower threshold is $T=48(C_*/6+4)v/\beta$ and the imposed upper threshold $2T$. Write $J$ for the product of upper passing indicators. By 1690 each lower failure has probability $\le e^{-4v}$. At the same inside evidence, changing an exterior of a cube costs
$a_c=48\beta[(k+3)^4-(k-1)^4]=o(v)$
in normalized log density. This counts six faces per possible crossing base, $4\beta$ per face and both normalizers. The source misses the cube. Conditional probabilities of each lower failure therefore compare by the same factor after mixing. Stop the ordinary conditional expected number of lower failures on exceeding $e^{-v-a_c}$ over the whole chronology. The loss is at most $n(4R+1)^4e^{-3v+a_c}$. Else at each visited prefix the sum of posterior lower failure probabilities is $\le e^{-v}$ for all signs, interpolation times and allowed exterior changes. The auxiliary layer can be fixed in this comparison without entering the physical prediction. Use the union of the joint and necessary local exceptions. This is an ordinary good-record assertion.

At a start restricted by $J$ the change of $\log Z_t(h)$ is $\log\nu_{t,h}J-\log\nu_{0,h}J$. Subtract the corresponding incoming change for a normalized ratio. The site prediction changes by at most $\operatorname{osc}(X)e^{-v}$. The local supremum changes by at most the uniform change of the individual log integrals. The word sampling ratio is $\nu_{0,h}J/P^o J$, with the additional exact layer fixed in the numerator when used for event selection. These estimates pay all visited endpoints and polynomial score ceilings on the exceptional paths for capped prices. For a restricted exponential first intersect the events. A fixed cube cut is never redefined by looking ahead. In particular (121) transfers directly by the physical restricted tests even if the chosen version of the cut changes the exterior marginal. The analysis through (124) can be made on the uncut side and transferred with this error. The cut conditional on $Y$ remains independent of $W$.

For the derivative let at most $m_0=O(1)$ trial links on the shells be held at $z$. The remaining uncut normalized density changes between trial choices by at most $e^{48m_0\beta}$ from Wilson faces. Strip direct trial likelihoods for this quotient only. A charge changes by at most $24m_0$. If $T>1+24(m_0+2)$ a possible upper boundary within one forces failure of the original lower bound for all choices of the trial and of the next pair. For the active charge use two free outgoing links $x,y$ at a common interior vertex. Conditional on the rest it is
$$
 c-2(x\cdot O y+a\cdot x+b'\cdot y)
$$
with $O$ orthogonal by the unique shared face. The conditional pair density $p(x,y)$ against Haar is bounded by $C(1+\beta+s_f)^3$. Its log has second derivative bounded in magnitude by $C(1+\beta+s_f)$ on unit product geodesics from the Wilson incidences and the bit denominators $\ge1/4$. Integrate a radius $c'(1+\beta+s_f)^{-1/2}$ ball about its maximum in dimension six. Put $d_y=|Oy+a|$, $e_y=(Oy+a)/d_y$, $u=(c-2b'\cdot y-h_*)/(2d_y)$. The exact surface density tested against $f$ at level $h_*$ is
$$
 \int dy\,\frac{\sqrt{1-u^2}\,1_{|u|<1}}{\pi d_y}
 \int_{S^2} (pf)(u e_y+\sqrt{1-u^2}\,\theta,y)\,d\theta, \tag{138}
$$
understood as zero off the polar interval. Indeed the projection density is $2\sqrt{1-u^2}/\pi$ and the slope magnitude $2d_y$. The integral of $1/d_y$ is uniformly bounded, since for $1/2\le |a|\le2$ the squared length equals $(1-|a|)^2+|a||Oy+a/|a||^2$ and inverse chord is integrable on $S^3$. Else $d_y\ge1/2$. The exceptional zero has Haar measure zero. The remaining variables which can reach $2T$ have mass at most $e^{48m_0\beta-v}$ by the preceding implication and density comparison. Thus the surface price is at most $C\|f\|_\infty(1+\beta+s_f)^3 e^{48m_0\beta-v}$ **pointwise**.

For distinct translates use a protruding base slab of the second smaller cube. Two parallel links normal to that slab one tangential unit apart are absent from the first charge and share one face of the second. They can be chosen away from the pins. In the first slice their joint law has a density and the second charge has a nonzero affine coefficient almost everywhere, by varying the second link. This rules out ties at the designated boundary. In a unit trial variation telescope the indicators. The affected polar coordinate has interval length at most $C|\Delta z|/d_y$, because $|\partial D_C|\le12$. Interior slices give the signed displacement and polar endpoints give zero from the projection density. The preceding integrability supplies domination at each fixed schedule. With $M=\nu_z(fJ)/\nu_z J$ and $T_z$ the unnormalized log derivative of the remaining weight,
$$
 \partial M=\frac{\nu_z[J(\partial f+(f-M)T_z)]}{\nu_z J}
 -\sum_C\frac{\nu_z[(f-M)\delta(D_C-2T)(\partial D_C)J_{\ne C}]}{\nu_z J}.
$$
For $\partial\log\nu_z J$ use the centered force in the bulk and test one in the negative flux, then take the difference at $t$ and zero for the log partition correction. Restore direct factors for the predictive trial density. The total correction is polynomial times $e^{48m_0\beta-v}/(1-e^{48m_0\beta-v})$ on the common event. This verifies the sign and the power in (78). No interval-probability-to-density inference or conditioning on a cut in the analyticity proof is needed.

## 8. Mirror, seam and local comparison at each step

Write $H=F-\kappa S_{\min}$ for the potential error of the recursion page, separate from the score, trial function and physical source. All claims here about integrated levels are conditional on the indicated analytic inputs.

### 8.1 The diagonal fold and travel

The original path rule is invariant under translations and coordinate permutations applied simultaneously to the integrating variables and path labels. All $8\cdot24$ transverse choices and orderings are counted, longitudinal bit zero. Haar and the radial denominator are invariant under the induced changes. This works at every step by composition if the repair or other kernels used at those steps have the symmetry. It does not follow from a support guarantee alone. A coordinate inversion cannot be substituted for the permutation. Replaying the two Fourier rows of the earlier paper gives at ratio one the real cosine discrepancy $222514887/20187109531>11/1000$ in the coefficient of the squared amplitude, per coarse cell after division by $\beta$. This checks the rational linear calculation. The uniform nonlinear comparison in that paper pertains to the first integrated step only.

For $Y$ supported by bases in a side-$l$ box, clean at chord $s$, center on the cover. Put $A=l+w+4$, sweep $x_0-x_1=t$ from $-2A$ to $2A$ with the folded map equal to identity for $x_0-x_1\le t$ and $(x_1+t,x_0-t,x_2,x_3)$ otherwise. The only degenerate square up to translation is the 01 square on the crease, which backtracks. For the next sweep step, join the two images by the empty connector on the fixed side and $(+\hat0,-\hat1)$ elsewhere. After gauge alignment, on the moving side commute the edge through two steps. A 0-edge starting at the crease instead compares $(+\hat1,+\hat0,-\hat1)$ to $+\hat0$. A 1-edge starting one above it cancels the excess connector. Thus each edge changes by chord at most $2s$. The replay gives 12 zero, six one and six two-face edge comparisons, and 35 ordinary and one degenerate square. The entire construction fits on sides $\ge100A$.

The per-step support is contained in two cubes enlarged by three in each direction. Even $16(l+8)^4$ edge changes suffice. Each has angular length at most $\pi s$ and successive movements keep each face at chord $\le9s$. There are **$4A$ steps**, including the trip through the gap. Under the slope hypothesis $\|\partial H\|\le\kappa\eta$, exchange error $E$ for $H$ at the final two copies and symmetry of both terms,
$$
 |H(Y)-H(1)|\le 32\pi\kappa\eta s(l+8)^4(l+w+4)+E/2 . \tag{139}
$$
This follows by comparing the initial identity and final double, then adding the exchange error and dividing by two. For two fields add two such bounds and both cutoff prices. If those prices involve $F$ only, compare to $S_{\min}$ on the cutoff fields, not at old rough exteriors. If one uses exchange on $H$, an exchange or separate estimate for $S_{\min}$ is needed. A step with $E\le C\kappa^p(l+8)^8e^{-cw}$ and budget $\kappa\varepsilon/8$ for (139) is covered for example by
$$
 cw\ge (p-1)\log\kappa+8\log(l+8)+\log(8C/\varepsilon),\quad
 512\pi\eta s(l+8)^4(l+w+4)\le\varepsilon .
$$
The required radius is also subject to the available clean collar. The exponential exchange estimate in an ordinary metric is itself an input here. Discounted paths through rough regions must be accounted for before using it.

### 8.2 Relative gauge lemma with no trip across a flat layer

Suppose two configurations $U,V$ agree off the inner links of an embedded vertex box $[0,l]^4$, $l\ge1$, with the boundary tangential links included in the agreement. Suppose both have chords $\le s$ there and
$$
                         400 l^2s\le1 . \tag{140}
$$
There is a gauge of one, equal to identity on the boundary and outside, after which the two fields are joined by a path changing only inner links, each at angular speed $\le16ls$ and all box plaquettes staying $\le3s$.

**Proof.** In each field gauge by its vertical transports $G_U(t,x),G_V(t,x)$ from the bottom, with convention $g(v)U_{v,w}g(w)^{-1}$. In these frames the vertical links are one and corresponding transverse links differ by at most $2ls$ by successive vertical faces and the common bottom. Denote the first transverse links by $A_t$ and the second by $B_t$. Let $h_x=G_U(l,x)G_V(l,x)^{-1}$. It equals one on the transverse boundary, since there the entire vertical line is common. At the top,
$h_x B_l(x,y)h_y^{-1}=A_l(x,y)$.
Consequently $|h_x-B_l h_y B_l^{-1}|\le2ls$. Walking at most $l$ steps to a side shows $|1-h_x|\le2l^2s$. This also controls the seam that would arise from abruptly resetting the axial gauge.

Regauge the second axial field by $h_x^{t/l}$ using the short logarithm. On the top it now has the first gauge, and on the bottom and sides the two gauge transformations also agree. At height $t$, $|B_t-B_l|\le ls$, so $|h_x-B_t h_y B_t^{-1}|\le4ls$. The fractional power for exponent in $[0,1]$ is chord Lipschitz at most two on this cap. In polar coordinates its radial derivative is at most one and its spherical angular factor is $\sin(a\theta)/\sin\theta\le1$ for $0\le\theta\le\pi/2$. The short arc stays in the cap and arc is at most $\pi/2$ times chord. Thus the new transverse difference is at most $2ls+8ls=10ls$. The vertical difference is at most $\pi ls$ by the top length divided by $l$. Undo the first gauge simultaneously. Only the relative gauge acts on the second original field, equal to one on the entire boundary.

Move corresponding links simultaneously along their short geodesics. Angular speeds are $\le5\pi ls\le16ls$. In ambient quaternion space the second derivative of each plaquette product has norm bounded by the square of the sum of its four speeds, by the ordinary product rule including both orders of mixed terms. Deviation from the linear interpolation of its endpoints is bounded by this supremum divided by eight, by the elementary one-dimensional Green kernel for zero boundary data. Hence the chord is $\le s+(4\cdot16ls)^2/8\le3s$ by (140). No face outside the box is changed. This proves the lemma.

At the slope hypothesis of §11.3 throughout this path, with its required clean neighborhood intact, this gives
$$
       |H(U)-H(V)|\le64\kappa\eta\,l^5 s . \tag{141}
$$
There are $4l(l-1)^3$ inner links. Even if cutoffs grow with $w$, only the side of the **difference** box enters (141). For globally clean cutoff versions they must actually agree outside the inner links, e.g. by using the same extension from their common shell. An arbitrary pair of independently selected cutoffs is insufficient.

### 8.3 Obtaining a slope from a localized Hessian difference

There is a gain of a factor $s$ if one has the following precise Hessian hypothesis on globally $3s$-clean fields. For $H$ gauge invariant and twice differentiable suppose its derivative blocks in the invariant frame obey
$$
 \|D_f\nabla_e H\|\le\kappa\eta_2 e^{-a\,{\rm dist}(e,f)} \tag{142}
$$
for $a>0$ independent of level. Here $\nabla_e$ pairs with left multiplication by an imaginary generator, distance uses bases, and $D_f$ differentiates its components in the fixed Lie algebra. A product Riemannian Hessian version works too, as follows below. If the only bounds are $\kappa\eta$ and $C\kappa e^{-a d}$ separately, take their geometric mean in (142) with exponent $a/2$.

At the base of $e$ put a unit color perpendicular to $\nabla_e H$. Transport it to other vertices along shortest ordered coordinate paths within a sup ball of radius $L$ and set it to zero outside. Under this infinitesimal gauge rotation the gradient at $e$ rotates by commutator with the chosen color, with norm $2|\nabla_e H|$. The link velocity at $f=(v,w)$ is $a_v-\operatorname{Ad}_{U_f}a_w$. At distance $j<L$ its norm is $\le C(j+1)s$. Indeed the neighbor paths plus the edge differ by commuting a single step past at most $4(j+1)$ letters, with adjacent inverse cancellation, hence the transporter chord is at most $12(j+1)s$ and conjugation costs at most twice that. Across the outer boundary the speed is $\le2$. Take $L$ smaller than a quarter of the minimum side. The shell counts are $O((j+1)^3)$. By the chain rule in (142),
$$
 \|\nabla_e H\|\le C_a\kappa\eta_2 [s+(L+1)^3e^{-a(L-1)}].
$$
For the Riemannian Hessian on the round product the connection correction is at most $\|\nabla_e H\|$ times the velocity on $e$, by the half-bracket formula for the bi-invariant metric. Here it is zero since the ordered direct path to the neighbor of the center is that very edge. This proves the same bound. Choose $L=O_a(1+\log(1/s))$ large enough to make the boundary term $\le s$. Thus the right side of (141) becomes
$$
                        C'_a\kappa\eta_2 l^5 s^2 . \tag{143}
$$
This use of gauge covariance avoids an inference of a small first derivative merely from pointwise proximity to a reference configuration. The globally clean hypothesis can be weakened to (142) for just these blocks along the path. There is no use of it at arbitrary rough fields without such a premise.

For a comparison inside two cutoffs as just described, it suffices to have $C'_a\eta_2 l^5 s^2\le\varepsilon/4$ and a combined exterior replacement error $\le\kappa\varepsilon/4$. The remaining reference-energy inequality for $S_{\min}$ and the clean cover are separate. A bound purely on $E_{G^+}(U')$ does not imply the stronger bound with $E_G(U')$ unless the enlargement is paid.

**Size checks.** For the earlier sufficient local radius $L_*=24(\lceil100\log(1/r)\rceil+2)+6\cdot10^{15}$ in coarse cells, the fine side $l=4(L_*+20)$ covers the support with a margin. At $r=10^{-48}$, $400l^2r<2.31\cdot10^{-13}$. A conservative uniform bound $2.4\cdot10^{-13}$ holds for smaller $r$ by replacing the ceiling by its argument plus one and differentiating $r(A+B\log(1/r))^2$. Thus (140) is compatible for $s=r$ or $2r$ and even some larger fixed factors. One must insert the actual **path endpoint cleanliness**. The entry threshold $10^{-13}$ of the rough patch move does not satisfy (140) on that box. Neither does the handoff's $3.8\cdot10^{-14}$ on that side. Its smaller extent threshold around $1.9\cdot10^{-49}$ fits numerically when both endpoints meet it. Shrinking a mark or assuming that the needed free box is present is not justified. If $l=O((\log\kappa)^d)$, $s=C(\log\kappa)^{-p}$, (140) holds eventually for $p>2d$, but (143) with $\varepsilon$ proportional to $s^2$ still needs $\eta_2 l^5$ small. For larger boxes or larger chords this argument leaves (139) and its travel cost in place.

## 9. Exchange with a free buffer, and the cost of truncation

### 9.1 Which tail suffices

The [handoff §4](https://github.com/edwinboston1-svg/III/blob/70fceda8413fee177605e918e044fd03e701b9bb/STDLIB/build/aperanton/exothen2/unify/hand_20261210b/handoff_1227/c917.md) mentions replacement linear equations. At this commit the recursion page §11.8 still displays the two older choices. With $c_F=c_1=16c$ they require $L\ge2S$ and $L\le8S/5$ even before paying the logarithms. I do not attribute that inconsistency to unseen replacements. Below $S$ is a **length** and $c_1$ is a local mixing constant, unrelated to the source and schedule.

Take at most $M\le\kappa^{C_0}$ cells including the candidate halo. Use the earlier (113) framework with conditional consistency under drawing and holding. For the first held state the metric $\phi$ discounts steps inside balls of radius $D=S+L/2+1$ about old bad cells. $\phi^1$ uses radius $S+d_f$ with $1\le d_f\le S$. Keep (B1), (B2) of the recursion page. In particular, new bad centers appear within $S/2$ of draws. The joint bound $\hat q^i$ for prescribed new centers at strict separation $>3S$ is needed for centers farther than $S$ from the old bad set under arbitrary draws, and for all such centers when all draws are farther than $S/2$ from the old bad set. Here $\hat q$ beats each inverse power. For a normal target with agreement to $S$ use $\hat p\le\kappa^C e^{-c_1 S}$ in TV.

I give an explicit sufficient geometric hypothesis for the tail. Use blocks of linear size $B=2^m$ at the fine level. Suppose the fine potential has the mixed difference (b') with decay $c$, floor $\kappa'^2$ and power $\kappa'^{C^*}$. All further conditional factors must have finite range shorter than the paid buffer or their own mixed difference estimate. In particular if using the entire stack of $m$ layers, keep intermediate variables in the cells so the normalized kernels are local. This requires product coordinates and the locality of any mark or representative factors in those coordinates. Assume that for every fine field used when the protected block $Q$ is varied and a distant free region is held arbitrarily, each fine discounted ball projects with **one coarse step of padding** into at least one of the following regions.

* A discounted old ball for $\phi^1$.
* The $d_f$ neighborhood of $Q$ or of the whole far set (which includes the old discrepancies).
* A $d_f$ neighborhood of a new bad center farther than $S$ from the old bad set on the first side.

The hypothesis is about covering **rough fine links of the fields actually used in the change**, including intermediate values of a telescoping path. It would follow, for example, if every rough fine cell projects within fixed distance $r_0$ of the listed centers, $Q$ or the far set, with $d_f\ge r_0+3+\lceil D^*\log\kappa'/B\rceil$. For a new center within $S$ of an old one use the first alternative. A least-field criterion at a held state requires a proof of this implication. I do not assume that a small conditional probability is such a deterministic implication.

Let the initial $\phi^1$ distance between $Q$ and the far set be at least $g$. Suppose the intervening cells are held identically, and $i$ is the maximum strictly $3S$-separated count of the indicated new centers. Then every fine path from $Q$ to the far discrepancy has paid length at least
$$
                 B(g-4d_f-4-8Si)_+. \tag{144}
$$
To see this, enlarge the new sets to balls of radius $3S+d_f$ about a maximal separated list and give them temporary zero cost. Allow also free travel within the padded $Q$ and far neighborhoods, considered as source and sink sets. The old distance can drop by at most $2d_f+(6S+2d_f)i$ from these changes. Indeed truncate at the last visit to the source and the first following visit to the sink, and shortcut each connected new ball from first to last visit at its original diameter or less. Equivalently, add one zero-cost ball at a time and bound the drop by its diameter. This applies also to intersecting balls. For a fine path, project the intervening paid segments. A segment of $p$ steps has projected endpoint distance $\le p/B+1$ in sup norm by rounding, also on the periodic lift. The possible extra step is absorbed by the padding at an adjacent free ball, or at the source or sink by increasing their neighborhoods by one. A segment of zero length is free. Thus the resulting cost is at most total paid length divided by $B$, with the conservative endpoint allowance in (144). This argument does not count crossings of coarse grid lines as if they were full blocks.

Compare changes at fixed $Q$ by telescoping its at most $C_m|Q|$ fine cells. At each replacement, the two assignments compared have the same path of changes on $Q$ and can disagree only far away. Local factors involving $Q$ cancel in the difference where the gap exceeds their range. By (144), summation and normalization the TV bound can be taken as
$$
 \kappa^{C_F}|Q|
  \exp\{-c_F\min(g-4d_f-4-8Si,w_F)\},
 \qquad c_F=Bc/2,\quad w_F=2\kappa'^2/B . \tag{145}
$$
Take $C_F$ large enough for $2C_m\kappa'^{C^*}\le\kappa^{C_F}$. Indeed log ratio oscillation $\le a$ gives TV $\le\min(1,e^a-1)\le2a$. For small gaps use the trivial TV bound, increasing the endpoint allowance if the finite range requires it. The comparison holds for any two assignments of the remaining far variables, so integrating any coupling of those variables preserves it. This explicitly covers two initially different held exteriors. The derivation requires a common positive specification or a justified log oscillation on common support.

### 9.2 Arithmetic of the recursion

For clarity a compatible choice for (145) is
$$
 \begin{gathered}
 L\ge64(S+1),\quad d_f\le S,\quad c_F\ge32c,\quad c_1\ge1024c,\\
 c_F L/8\ge A\log\kappa,\quad c_1 S\ge B_0\log\kappa+4cL,\quad
 c_F w_F\ge c w_1 + A\log\kappa+3cL,\\
 A=C_F+3C_0+1,\quad B_0=C+2C_0+1 .
 \end{gathered} \tag{146}
$$
One can round $S$ up to an even integer above
$d_f+2[B_0\log\kappa+4c(130+8A\log\kappa/c_F)]/c_1$
and $L$ up to even above $64(S+1)+8A\log\kappa/c_F$. The first two logarithmic inequalities follow by substitution. The floor remains a separate check.

Here is the single-cell induction with these choices. Cluster old centers at distances $\le2S+L$. The pocket of a cluster is its free $S/2$ neighborhood. It has $\phi$ diameter zero. Different pockets have $\phi^1$ separation at least $L-2d_f-1$. Use weight $\Psi=8M e^{c(L+2D)}$ in pockets and one on normal cells. Take $R_*$ the supremum of target TV divided by the target weight and multiplied by $e^{c\min(d,w_1)}$, with $d=\phi(a,\mathfrak D)$ to the disagreement set including off-region cells. This is finite. At $d\le G=L/2+2D$ use $e^{cG}$. Otherwise protect the entire free pocket $Q$ for a pocket target, or the free part of its $S$-ball for a normal target. Order the other free **single cells** by increasing $\phi^1$ distance $g_k$ from the pocket or the normal target, stopping before the distance of $\mathfrak D$.

At the first disagreement in sequential maximal couplings, the probability measure of the common prefix is dominated by the first-side prefix law. Bound the chance of disagreement on that draw by the defining TV bound for $R_*$. Conditional on it, pay the subsequent target TV. Add the terminal comparison if all draws agree. The new distance on the draw is at least $d-g_k-2D$. Every earlier cell was at old $\phi$ distance $\le g_k$, so the new discount balls lie within $g_k+S/2+D$. Truncate at the last visit to them. Loss on dividing by the target exponential is at most $e^{c(g_k+2D)}$ and always at most $e^{cw_1}$.

Up to $g_k=L/2$ a normal target pays coefficient $\le M\hat p\Psi e^{cG}\le8/\kappa$ by (146). Its protected ball is still free where originally free, and no new bad center can reach the inner half. For a pocket target, these draws and their predecessors are old normal cells, so the expected new weight is at most $1+\Psi M\hat q\le2$ by (B1). The coefficient is $\le2Me^{cG}/\Psi\le1/4$. For a far draw apply (145) to **all of $Q$** at gap $g_k-S-1$. The extra unequal draw adds at most one separated center. The common prefix count $i_v$ satisfies
$E e^{8c_FS i_v}\le\sum_{j\ge0}(M\hat q e^{8c_FS})^j\le2$
for logarithmic lengths at fixed grouping. The distance remaining before $8S i_v$ is subtracted is at least $g_k/2$ by (146). The terminal distance is at least $d>G$ and pays the same estimate. Normalizing as above, the two far coefficients sum to at most
$$
 2M^2\kappa^{C_F}\Psi e^{2cD}e^{-(c_F/2-c)L/2}
     +M^2\kappa^{C_F}\Psi e^{cw_1-c_F w_F}\le24/\kappa .
$$
Use $3L/2+4D\le4L$, $c(L+4D)-(c_F/2-c)L/2\le-c_F L/8$, $L+2D\le3L$. The terminal sum has the same bound without $R_*$. Hence $R_*\le R_*/2+e^{cG}$ eventually and the physical one-cell conclusion is conditional TV $\le2\Psi e^{cG}e^{-c\min(d,w_1)}$. The proof requires the hypotheses to be stable under the indicated holdings and single-cell comparisons.

### 9.3 A truncation obstruction to applying this conclusion

The geometric difficulty at §11.9 persists even given this conditional statement. Truncation to $\mathbb B=B(a,2\kappa^2)$ replaces the true discrepancy set by its union with $\mathbb B^c$. At arbitrary rough fields there is no uniform logarithmic bound on the resulting loss of distance.

For example put $K=\lceil\kappa^2\rceil$, side $>40K$ and $a=0$. Set the direction-2 links at $j\hat0$, $0\le j\le3K$, equal to $-1$ in SU(2), with the rest one. The 12 faces based there have exactly one negative link and chord two. All rough places lie within a fixed halo of the segment. Let the second coarse field differ by one direction-2 link at $8K\hat0$. For logarithmic discount radius at least two, the fine-to-coarse target metric on the given level discounts a path from $a$ to outside $\mathbb B$ entirely. The distance to the **actual** changed link in the first field is at least $5K-O(1+\log\kappa)$, including periodic paths. Thus a bound with floor $\kappa^2$ loses a factor $e^{c\kappa^2}$ in its exponential if one simply includes all off-region cells as disagreements. This is an admissible test of the all-field (b') geometry, including its positive-density neighborhoods. It is not a violation of the true TV estimate. For example Wilson itself has finite range. The example targets the proposed proof step. It cannot be dismissed by an ordinary roughness estimate in a theorem quantified over all fields. A sufficient extra hypothesis for that localization is that the boundary of the chosen polynomial-size region have discounted distance at least the required truncated distance minus $O(\log\kappa)$. Otherwise a separate treatment of large rough components or an estimate directly comparing the two outside laws is needed.

### 9.4 The physical depth ledger

Write $J=\log_2 R+O(1)$ and use the page's numbering, with $\kappa_J=\beta$. Each side is eventually $\gtrsim_\delta R$ at every step. For each level $j$ inspect the actual free radius, clean endpoints and sharpness, and insert its $l_j,w_j,s_j,\eta_j,\varepsilon_j$ in (139) or (140)–(143). If these estimates are used as local absorption conditions, check them separately, with their exchange and cutoff errors, against $\kappa_j\varepsilon_j/2$. If they are summed as errors of a normalized log weight, the required payment instead includes the sum of the right sides, with the appropriate propagating weights. For instance at unit weights a fixed positive tolerance per level costs order $J$, even after dividing each error by its own coupling. With $w_j\asymp\log\kappa_j$, fixed $l_j,s_j$ and $\kappa_j\asymp\beta$ the travel term of the unmodified estimate has sum of normalized allowances of order $J\log\beta$ for fixed $\eta$. Under (143) and (140) the corresponding sum is $C'_a\sum_j\eta_{2,j}l_j^5 s_j^2$. These are costs in the bounds, not lower bounds on the actual error.

For the floor use $w_1=\kappa_j^2$, $\kappa'=\kappa_{j+m}\ge\kappa_j+b$ with fixed $b>0$. Then $c_Fw_F-cw_1\ge2cb\kappa_j$, sufficient for (146) at uniform logarithmic lengths. The output log prefactor is $\log(16M)+c(3L/2+4D)$. For fixed comparison $\log\kappa'\le A'\log\kappa$ and $d_f\le C+ D^*\log\kappa'/2^m$, the coefficients inherited in the new radius and power are $O(A'2^{-m})$ times the old radius and power for fixed other constants. This follows by substituting the choices below (146), $c_F=2^{m-1}c$ and $C_F\le A'C^*+O_m(1)$ if taken minimally. To reproduce constants this multiplier must be below one and the other constants bounded at the chosen grouping. These checks alone cannot remove the truncation example.

Running also imposes a necessary budget. Along the chain ending at $J$, for $q=\lfloor J/m\rfloor$,
$$
 \kappa_{J-qm}+qb\le\beta,\qquad
 b\le m c_1\log 2\quad\text{asymptotically for nonnegative couplings}. \tag{147}
$$
Here $c_1$ again denotes the bare schedule slope. At equality the residual upper budget at the coarse end is only $(51/121)c_1\log\log R+O_\delta(1)$. A lower running increment gives an **upper** bound on the earlier coupling. It gives no lower cold bound there. Every residue chain and its initial shorter grouping need starting estimates. If $\kappa_{\min}\gtrsim\log R$ is independently available, $J\kappa_{\max}^C e^{-\sigma\kappa_{\min}}$ tends to zero for fixed $\sigma>0$ and $\kappa_{\max}=O(\beta)$. Without comparability, monotone separated groups above a common large floor $K_*$ still have tail sum $\le C_{\sigma,b,m}K_*^C e^{-\sigma K_*}$ by a geometric series. This does not decay with $R$ at a fixed floor. Neither calculation gives the required ordinary $e^{-\gamma R}$ deletion.

The noise estimate uses exponent $k_e=2a_j |A_e|$ for the original row $\exp(2a_j A_e\cdot V_e)$, hence the factor $(2\sqrt2)^{N'}e^{-k_{\min}\varepsilon/4}$ by the one-row ratio $z(k_e/4)/z(k_e/2)$ and conditional independence where the places are decided by finer levels. Use $k_{\min}\ge2b_{\min}\kappa_j t_{\min}$ only given the sharpness and mean bounds. To pay $g_j/2$ for $g_j=e^{-\sigma\kappa_j}$ it suffices that $\sigma\le b_{\min}t_{\min}\varepsilon/4$ and $\sigma\kappa_j\ge N'\log(2\sqrt2)+\log2$. This is a free-chain estimate. The smaller mark $r'$ and ask $r$ have distinct jobs. In particular for the handoff numbers $N'\le7.6\cdot10^{59}16^{n_0}$ and $\varepsilon\simeq10^{-127.1}r^2$, paying the prefactor with half the exponent costs $k_{\min}\ge8N'\log(2\sqrt2)/\varepsilon$, of order $10^{188}16^{n_0}/r^2$ at the quoted upper count. For growing parameters the actual count must be reinserted.

Root 2912 applies with $N_0\ge1$, the no-read cover and uniform resampling premises, $q\le2g$, $\nu+\phi\le g$, $10N_0^2g\le1$. Its sum is bounded by $g+10N_0^2g^2\le2g$ including both quadratic charges. Use $g=g_j$ at the receiving step and check domination of the finer value. On the other side of the recursion the earlier one-step work estimate still requires
$$
 Q_j\!\left(F_{\rm fail}\cap
 \{\max_{U'}[\kappa_j(T_b(U)-T_b(U'))+\Lambda_j(U')-\Lambda_j(U)]
              <\kappa_j d_*/2\}\right)\le g_j^2 . \tag{148}
$$
Here $T_b=\sum D_p+b\sum 2(|A|-A\cdot V)$, $\Lambda_j=\log W_j+\kappa_j\sum D_p$, $b$ is the row ratio, and the maximum is over the specified moves of the earlier (81). Keep radial factors in $Q_j$. Treating their finite-support ratios as $O_r(\log(2+\kappa_j))$ requires a fixed support and both denominator estimates. In a repair mixture the permissible moves must also pay the mark probabilities and changed reading support. The reference error here is relative to the Wilson action, so (143) relative to a least chain energy does not automatically give (148). A separate comparison between the two references, or a new descent for the latter, is needed.

The replays check 768 signed paths, 96 face stencils and nine integer dual rows, $0.435$ for the corrected linear coefficients and $1/2500$ for the Euler residual. The previous nonlinear bound $10^9 M^2$ and the near-unit sharpness error $5\cdot64\cdot10^{-6}M$ give the chord coefficient $.870+.032+.036+.010=.948<.96$ only in the indicated small patch with $|b-1|\le10^{-6}$. The retained chord bound there is $2r$, with $r\le10^{-48}$, radius $L_*+4$ and retained halo ten. No reading of the physical annulus supplies these premises at every integrated level. The physical tilt near a source corner in particular violates a common clean fine-field assumption as in the earlier (87). The ladder and annular tests are distinct inputs.

## 10. New source check and an improved price for the predictive drift

The [later ledger at 0cfb29cd](https://github.com/edwinboston1-svg/III/blob/0cfb29cda0ea9cff050f9112eb629115454efe8f/LEAN/aperanton/Aperanton.lean) includes [2918](https://github.com/edwinboston1-svg/III/blob/0cfb29cda0ea9cff050f9112eb629115454efe8f/LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean). Its physical-radius scalar cube variance comparison concerns a different predictor. The [new seam paper §6.2](https://github.com/edwinboston1-svg/III/blob/0cfb29cda0ea9cff050f9112eb629115454efe8f/DOCS/WILSON_SIGNED_CUBE_AND_THE_GROWING_SEAM_20261227_01A2B685.md) gives a useful surface argument. Its bounded core change-of-density estimate would cost order $R^5$ here, so I instead condition on **both sides of a hollow belt**.

### 10.1 Surface oscillation for the two actual heads

For fixed signs and sources and any $t,t'\in[0,1]$,
$$
 \operatorname{osc}_{o,h}\log[Z_t(h)/Z_{t'}(h)]
      \le C n\sqrt\beta\,R^3 . \tag{149}
$$
The oscillation is over all incoming annular evidence and exterior values with the same inside Wilson specification, including the empty word. It allows the stated fixed annular cuts of positive mass and trial values on the shells. No exact pins or additional factors in the belt or source interior are allowed. A held retained block field in the belt would require a new argument. The original bit observation law does not have one.

Fix the exterior of a ball of radius $\lfloor .96R\rfloor$. For one box let $Z_t^x$ denote the raw integral inside with this exterior $x$. In the hollow region $.59R\le |v-z|_\infty\le .92R$ all terms from the head source and all annular likelihoods are absent. Conditional on both sides, the normalized law there compares to the ordinary marginal by $\exp(C\beta R^3)$ from the two boundaries, uniformly over $x$ and both source parameters. Thus the sum of charges on the belt $.61R$ to $.90R$ is at most $C'R^4/\beta$ except with probability $\le e^{-cR^4}$ by 1690, increasing $C'$ since $\beta=o(R)$. This estimate does not charge any hidden core pressure.

For two independent fields with weights in $Z_t^x,Z_{t'}^{x'}$ use the seam construction as follows. Set $d_0=\lceil\beta^{1/4}\rceil$, normalize the product of four discrete tents $(1-|u_j|/d_0)_+$ to squared sum one, and denote it by $w$. Then $\sum|w(u+\hat j)-w(u)|^2\le C/d_0^2$ by the slope and the count. At belt sites use independent standard Gaussian quaternions $\eta_b$ as seeds and put
$$
 G_x=\sum_b w(x-b)\eta_b P(b,x),\qquad g_x=G_x/|G_x|.
$$
$P(b,x)$ is the shortest ordered coordinate transport. Each $G_x$ has covariance identity. For $\Delta=G_xU_{xy}-G_y$, the chord normalization bound and Gaussian regression give $E|g_xU_{xy}-g_y|^2\le4E(|\Delta|^2/|G_y|^2)\le C E|\Delta|^2$. Indeed the component linear in $G_y$ averages its squared matrix norm divided by four in the quotient, and the independent component costs $E|G_y|^{-2}=1/2$. For the links in the belt $.65R-6$ through $.85R+6$, summing the right side costs
$$
 C(R^4/d_0^2+d_0^2\sum D_p)\le C R^4/\sqrt\beta .
$$
For the transported part, at each fixed offset commute the extra step through at most $4(d_0+1)$ letters, cancelling an inverse if necessary. Cauchy costs one length factor, translating the list over base points costs another by face multiplicity. Sum with squared weights. All paths are in the larger belt for late levels. This supplies successful gauge values in both copies. Averaging over radii gives a common radius in $[.65R,.85R]$ with total squared link distances from one at bases within four layers at most $C R^3/\sqrt\beta$.

The two interior measures permit independent Haar gauges at the belt vertices because the sources are invariant and exterior evidence misses these vertices. Hitting the chosen gauges to chord $\beta^{-1/4}$ on this collar and its neighbors costs at most $C R^3\log\beta$ in negative log probability by the Haar cap formula. Integrate the measurable union of the collar events, then fix one successful radius by pigeonhole at additional price $O(\log R)$. This avoids changing variables by a field-dependent choice of gauge. Swap the two configurations inside the fixed radius by link base. The swap is Haar preserving. Both head supports are exchanged completely and the centering factors cancel. Each crossing face costs at most four times the sum of the squared link distances from one, with at most six incidences per link. Thus
$$
 Z_t^x Z_{t'}^{x'}\le e^{C\sqrt\beta R^3} Z_{t'}^x Z_t^{x'} .
$$
Reverse the two parameters for the other direction. For the separated balls condition on the **common exterior of their union**, multiply the conditional inequalities, then mix the positive ratios under the appropriate $t'$ laws. This gives (149) including the actual joint normalizer. It bounds each continuation likelihood ratio between $e^{-A}$ and $e^A$, $A=C n\sqrt\beta R^3$, under its own incoming law. The local start difference $b-\log Z_1(h)$ is bounded in magnitude by the same surface estimate.

### 10.2 A predictable bound even under the capped optimizer

At any incoming word let $K$ be the sum of $\omega_i D_{\rm KL}(p_i\Vert q_i)$ over future charged bits, using their true ordinary and source probabilities. All bits have probabilities in $[1/4,3/4]$ under both laws. Let $r_i$ be the actual likelihood ratio on a single realized bit and $\mathfrak h_i^2=E_i(\sqrt{r_i}-1)^2$. For Bernoulli probabilities,
$$
 D_{\rm KL}(p_i\Vert q_i)\le \frac{(p_i-q_i)^2}{q_i(1-q_i)}
   \le \tfrac{16}{3}(p_i-q_i)^2\le \tfrac{32}{3}\mathfrak h_i^2.
$$
Use $\log x\le x-1$ then Cauchy on the two square-root coordinates (even $(p_i-q_i)^2\le\mathfrak h_i^2$ suffices). Multiplying $r_i^{1/2}\exp(\mathfrak h_i^2/2)$ on **all** future bits gives a supermartingale starting at one because $E_i\sqrt{r_i}=1-\mathfrak h_i^2/2$. Combining with (149) yields
$$
 E_{\rm in}e^{3K/64}\le e^{A/2},\qquad
 E_H K\le \tfrac{64}{3}(A/2+\kappa R) \quad(0\le H\le e^{\kappa R},\ E_{\rm in}H=1). \tag{150}
$$
The last step is the entropy inequality. It applies to the capped optimizer and with the same upper bound to its **subprobability** on free cells when the integrand is nonnegative. It does not give the same bound after dividing by an arbitrarily small free mass. For actual block divergences at the parent use the following related argument. For a fresh link $|l|\le48\beta$, a parent cost of directly converting a whole word Hellinger square to KL could grow like $\beta$. For the **ordinary mean** simply use the chain rule, so $E_0\sum_i\omega_i D_{\rm KL}(p_i^{\rm word}\Vert q_i^{\rm word})\le A$. The raw projected link entropy exceeds the word entropy by $E_i J$ by (123), at most $C(1+\beta)^2/a_i+O(\beta e^{-c a_i})$ for the uncut fresh parents. Its summed ordinary excess is $O(n/\log^7(2+R))$. These are unweighted-by-$T'_L$ estimates.

A further bound retaining the actual selection is obtained by taking the supermartingale product $r_i^{1-\omega_i}$ on all future bits with zero weights on uncharged bits. Its log is $\le u$ outside probability $e^{-u}$ by concavity. Subtract from the log of the whole product in (149). The negative charged log contribution is then at most $A+u$. The opposite direction follows by using $r_i^{\omega_i}$. This is conditional at each restart. It does not permit a separate deletion at every prescribed rare parent.

On the real schedule $A=O_\delta(n R^3\sqrt{\log R})$. This improves the previously available surface cost and controls an ordinary predictable quantity after optimizer reweighting. It is still much larger than $O(n)$ at fixed rate. In particular (150) is not a bound on $E_0\sum T'_L(z)\omega_i D_{\rm KL}(\mu_i\Vert\mu_{i,1})$ or on the signed remainder in (124). Dropping the signed pairing in that remainder is unjustified.

## 11. Status and verification

The joint sufficient and necessary test up to strict deletion slack is (126) with its precise raw link price (124). The optimizer bridge uses (119) and the cap scaling following it. The one-origin version uses (120)–(121) with one ordinary event across all exteriors, and implies the joint bound by the separate first-layer comparison. A uniform $D_0$ in this latter test, or the corresponding joint $D^n$ for just the joint objective, remains unproved. The measured boundary obstruction (132)–(137) applies to transfers between the two sampling bases and to charging the indicated extra likelihood. It leaves the signed target open.

The clean work inequality (148), applicability of the cover under the actual repairs, running, class (N) and the exterior-uniform exchange hypotheses including the truncation issue are independent unpaid inputs. These comparisons do not discharge the other channels or the complete LevelBounds declarations.

The checks archive contains an isolated Lean 4.35.0 module and replay. Its eleven lemmas concern the common-event consequence of the directional inequalities for finite sums, tangent rescaling, binary signed variance, the word normalization correction, finite price telescoping, a likelihood-set inequality, spectral arithmetic, the pressure split, the relative seam constant, projected buffer arithmetic and the running ceiling. It does not formalize the analytic, geometric, measure-theoretic or physical results. Direct and reimported axiom reports and one altered control per declaration are supplied. Computer checks also cover selected coefficients, finite seam geometry, counts and the original nine integer stencils. These are separate from registered roots. No full III build, ledger change, physical fixed-rate theorem or continuum gap is claimed.
