# III/master · The finite dyadic test, projected Wilson information and the cost of a sharp swap

**27 December 2026 UTC. Additive paper audit for Half-Bit and master.** Source pin `05d1ff3ffa968e1b2222ac087c5f667e91318665`. S denotes source inspection, P a proof here, C a result conditional on an estimate, O an open obligation. There is no new Lean verification in this note.

## 1. Decision

* **P.** The pasted signed criterion is correct for the two fixed head types with the common cutoff quantifiers below. A better rate is available. Recovering a linear exponential from the signed estimate uses an extra Hölder step. The reverse implication needs an additional estimate of exterior likelihoods.
* **P.** For the original deep cores, every sign and every strength including $32R/c_h$, I get a uniform log-partition oscillation bound of order $R^3\beta^{2/3}$ per core on the specified schedule. The proof in §4 compares actual interacting conditional laws at different exteriors. It improves the direct $O(\beta R^3)$ surface cost. It still diverges as an upper price.
* **P.** There is a matched obstruction to using the mean action cost of the sharp swap in §4 to prove these moments. Its relative entropy loss is at least $c n R^3$ in the actual normalized laws, also after the proposed collar restrictions. For at least one sign the resulting capped surrogate fails already at $k=1$. The loss is a difference between the surrogate and the desired variable. No lower bound on the true positive part is inferred.
* **P/C.** Section 6 gives an alternative to the uniform prefix bounds of [604324 §6](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md#L273). For the fractional signed route the additional likelihood test is exactly a tail bound on a weighted sum of squared differences of **posterior link means** in a specified observation experiment. No worst outer partition is required. Section 7 gives a separate direct linear test with an explicit per-link polynomial degree. Neither missing moment estimate is supplied by these reductions.

**Evidence boundary.** I read the supplied `Pasted text.txt`, SHA-256 `D170DC86DF826D91A956ACEBB8B96B72B8EC4464C38E35909A3C68DF9E837827`, lines 6–18 and 28–29. I have the relay, without the referenced Wilson PDF or its page-20 cutoff. I give independent proofs and specify my own cutoff. No inference here uses the finite-group half-bit result, the seam spectrum, or a claim of access to the other paper.

## 2. S · Exact variables and order of quantifiers

I read F112/F123 in the request as the wired electric–magnetic representatives called E112/E123 in the relay. The actual identifiers use `emCovDerivHead j k l` and its mix. The following specifies the observable completely.

Take product probability Haar on the positive links of the periodic $N^4$ box. $P$ denotes expectation as well as probability under the density proportional to
$$
 \exp\!\left(+\beta\sum_p\operatorname{Re\,tr} U_p\right),
 \qquad D_p=2-\operatorname{Re\,tr}U_p=\|1-U_p\|_{\mathbb R^4}^2 .
$$
There are six faces per site, fundamental SU(2), unnormalized trace, unit quaternions. With $h=(1,k,l)=112,123$, oriented plaquettes $U_{\mu\nu}(x)$ and a positive temporal link $U_0(x)$, put
$$
 E_h(x)=8\,\operatorname{Im} U_{01}(x)\cdot
 [\operatorname{Im}(U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1})-\operatorname{Im}U_{kl}(x)],
 \qquad \psi_h(x)=E_h(x)-P E_h(0).
$$
Indeed the negative trace of the product of two inverse-orientation differences gives the factor 8. At late levels the switched row has $a_m^5a_m^{-5}=1$. Thus $|E_h|\le16$, $|\psi_h|\le32$, with **original** centering in every law.

Fix the carrier, tower choices and a single two-loop schedule with $K(m)\ge m$. Use
$$
 a_m=\ell/(2^m M),\quad N=2^{1+K(m)+m}M,\qquad R=\lfloor\delta/(16a_m)\rfloor,\qquad
 d=(\lfloor R/2\rfloor+1)^4 .
$$
For each fixed $0<\delta\le r_*$, eventually $4\mid N$, $N>8R+8$, $1\le\beta=\beta_m\le N$ and $\beta=c_1\log R+O_\delta(1+\log\log R)$, $c_1>0$. This uses the schedule formula and vanishing remainder. The cold premise remains separate.

Fix $c_{112},c_{123},r_*>0$ and all moment bases, rates and thresholds **before** any $n\ge1$, ordered list $h_1,\ldots,h_n$ with mixtures and repetitions, and $\delta$. Allow an exceptional coefficient $C_{n,h,\delta}$ and one onset depending on that data. At every later level and every placement with $a_m d_\infty(z_i,z_j)\ge\delta/3$ for $i\ne j$, the same hypothesis covers every sign vector and every tested order. Events may depend on placement and level. One final event must work for all signs. Dependence on the fixed tuple in an onset cannot be used to enlarge a moment base. There is no onset chosen after an order, sign, exterior, or placement.

For $\varepsilon_i=\pm1$ put
$$
 u_i=\varepsilon_i\,32R/c_{h_i},\qquad
 C_i=\sum_{x\in z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4}\psi_{h_i}(x),\qquad
 S=\sum_i u_i C_i,\quad X=d\sum_i u_i\psi_{h_i}(z_i),\quad dP_t=e^{tS}dP/P e^{tS}.
$$
Let $\mathcal F_j$ be the exterior of the union of the link-base balls of radii $R+j$, $0\le j<R$. The normalized single-ball kernel $Q_{ij,W}$ patches all inner links with the given exterior $W$. No face meets different balls since center separation is at least $16R/3$. Conditional on the joint exterior the ordinary interiors factor. The tilted inner laws have their **own** denominators $Q_{ij,W}e^{t u_i C_i}$. Joint and marginal denominators are different objects. Define
$$
 \begin{aligned}
 A_i&=R^{-1}\sum_{j<R}Q_{ij,W}\psi_{h_i}(z_i),&
 H&=d\sum_i u_i A_i,\\
 f_j&=P[e^S\mid\mathcal F_j]/P e^S
     =\big(\prod_i Q_{ij,W}e^{u_i C_i}\big)/(P e^S),&
 D&=-R^{-1}\sum_{j<R}\log f_j,\qquad B_u=H+D .
 \end{aligned}                                                               \tag{1}
$$
In the product formula the single global denominator divides the whole product once. The exterior log density has second derivative in $t$ equal to the sum of inner variances with factors $u_i^2$ **less** the joint variance of $S$ under $P_t$. Thus (1) uses the negative of the averaged log density. Its geometric mean has expectation at most one by arithmetic-geometric mean. No renormalization is made. In particular $P e^{-D}\le1$ for each sign.

### Actual restriction

Choose $k_c=\lceil R^{1/4}\rceil$ or $\lfloor R/8\rfloor$, $s=6k_c^4$, $q=(4R+1)^4e^{-2s}$. In each base annulus $R+1$ through $2R-1$ use every translate of $\{0,\ldots,k_c\}^4$ it contains and the six faces per base on the translated $\{0,\ldots,k_c-1\}^4$. $G^-$ requires charge sum at most $K_Ds/\beta$ on each, with $K_D=48((8+6\log50)/6+4)$. $G^+$ doubles the threshold. For $P^+=P(\cdot\mid G^+)$ replace the inner kernels by their normalized restrictions to their own $G_i^+$ on patched configurations. These give $H^+,D^+,B_u^+$ by (1), still using $\psi$. The law called $P^+$ here is an ordinary restriction, distinct from the positive sign and from $P_1$. The tilted cut law is $e^{tS}dP^+/P^+e^{tS}$.

[4892D5 §§3,8](SKYDIVE_WILSON_EXTERIOR_RETENTION_AND_RING_TESTS_20261227_4892D5.md#L363) gives $P((G^-)^c)\le nq$, global $P_t((G^+)^c)\le nq$, and inner loss at most $q$ for every $W\in G^-$ in each normalized kernel tilted by $t u_i$, all $j$, all real $t$. The global claim follows by freezing all other links of one test cube, dropping the $O(k_c^3)$ faces touched by fixed layer data and comparing its remaining kernel to the ordinary marginal. For a partially frozen cube in an inner ball, fully frozen faces consume at most the first threshold. The free rectangle has $O(k_c^3)$ crossing faces. Thus the charge exponential of §4 and normalized density comparison cost at most $\exp(-4s+O(\beta k_c^3))\le e^{-2s}$ per cube. No core term enters a free test cube. Union gives the stated bounds. Use the positive Haar kernels for statements at every fixed exterior with positive retained mass. Other versions only give almost sure assertions.

Consequently, on $G^-$, with $V_0=d\sum_i|u_i|$ and $\ell(x)=-\log(1-x)$,
$$
 |B_u^+-B_u|\le \Delta=32q V_0+n\ell(q)+\ell(nq)=o(1).                     \tag{2}
$$
Each site uses half-range 16. Each log comparison uses the ratio of two retention probabilities in $[1-q,1]$ or $[1-nq,1]$. Take the onset with $nq\le1/2$ and $\Delta\le1$. On $G^-$ all required restricted kernels are defined. For events there $P=P(G^+) P^+$ as measures. Do not condition the whole proof on $G^-$.

## 3. P · Auditing the finite dyadic criterion

Write $[x]_+=\max(x,0)$ and
$$
 T_u=1_{G^-}\min(R,[B_u^+]_+),\qquad
 P^+ T_u^{2k}\le A^n B^k(k!)^2
 \quad(k=1,2,4,\ldots,\ k\le R),\qquad A,B\ge1 .                            \tag{3}
$$
Define $T_u$ by zero off the evaluation event. The integer $k$ has no connection to $k_c$. The last order in (3) is twice the largest such dyadic. All quantities are at the same cutoff. This is an estimate against $P^+$, not against a higher full tilt.

**Sharper forward bound.** Put $b=\sqrt B$, $a=\log2/(2b)$. For $2b\le y\le R$ choose the largest dyadic $k\le y/(2b)$. Markov and $k!\le k^k$ give
$$
 P^+(T_u\ge y)\le A^n(bk/y)^{2k}\le A^n e^{-2ay}.
$$
Indeed $z=bk/y\in(1/4,1/2]$ and $2z\log(1/z)\ge\log2$ by concavity and the two endpoints. For $0<y\le b$ use probability one and for $b\le y\le2b$ use $k=1$ with $(b/y)^2\le2e^{-2ay}$. This gives $2A^n e^{-2ay}$ everywhere through $R$. In particular the smaller prefactor $A^n$ applies at the endpoint eventually.

Keep $G=G^-\cap\bigcap_u\{T_u<R\}$. Equality at the cap must be deleted. Then
$$
 P(G^c)\le nq+(2A)^n e^{-2aR},\qquad
 P[1_G e^{\lambda B_u}]
 \le e^{\lambda\Delta}\left(1+2A^n\frac{\lambda}{2a-\lambda}\right)
 \quad(0<\lambda<2a).                                                       \tag{4}
$$
Integrate the tail under $P^+$ first, then use (2) and $P(G^+)\le1$. The coefficient in (4) is bounded by a fixed base to the power $n$. The relay's $a/2$ works, and $\lambda=a$ works as well. This improvement is a guaranteed rate, without a claim of optimality.

If the last bound is $D_0^n$, take $\theta=\lambda/(1+\lambda)$. Hölder with $P e^{-D}\le1$ gives $P[1_G e^{\theta H}]\le D_0^{n/(1+\lambda)}$. Now maximize over signs and bound the maximum of exponentials by their sum. Since $d|u_i|\ge2R^5/c_{h_i}$,
$$
 P\!\left[1_G\exp\!\left(\sum_i(2\theta/c_{h_i})R^5|A_i|\right)\right]
 \le (2 D_0^{1/(1+\lambda)})^n .                                            \tag{5}
$$
This is the two-head linear clause, as in 6C4C54 (17). The full strengths inside $D$ stayed fixed.

**Converse to the signed statement.** Suppose a common $G_0$ satisfies $P(G_0^c)\le C_{n,h,\delta}e^{-\gamma R}$ and $P[1_{G_0} e^{\lambda B_u}]\le D_0^n$. On $G_0\cap G^-$ use $x^{2k}\le(2k)!\lambda^{-2k}e^{\lambda x}$ for $x\ge0$, (2), and $P(G^+)\ge1/2$. The remaining contribution is at most
$$
 2C_{n,h,\delta}e^{-\gamma R}R^{2k}
 \le 2C_{n,h,\delta}e^{-\gamma R/2}(2k)!(2/\gamma)^{2k}.
$$
One onset absorbs the coefficient for **all** $k$. Use $(2k)!\le4^k(k!)^2$. This proves (3) with fixed changed bases, even for all integer $k\ge1$. It does not justify the converse from (5) alone. The cap is essential to this particular implication. Bounds for each fixed $k$ after its own onset do not allow the forward choice $k\asymp R$.

**Convenient equivalence.** For any nonnegative $Y$ below, the phrase “has the tail bound” means that for some fixed $M\ge1,c>0$ in §2's order,
$$
 \Pr\{Y\ge y\}\le M^n e^{-cy}\qquad(0<y\le R).                              \tag{6}
$$
All signs are tested. The same Markov and integral arguments make this equivalent up to constants to (3) for $\min(Y,R)$. An additive exceptional term $C_{n,h,\delta}e^{-\gamma R}$ is absorbed by enlarging the onset and reducing $c$. Fixed rescalings and finite sums preserve the property by union bounds, testing no higher than $R$. Thus (3) is equivalent to (6) for $[B_u]_+$ under ordinary $P$ by (2) and the exceptional bounds. These are unconditional probability tests, with no assertion on untruncated tails beyond $R$.

## 4. P · A uniform interacting bound for the actual two tilted partitions

**Theorem.** For $R$ large, $4\mid N$, $N>8R+8$, $1\le\beta\le R$, a single core as in §2 and an integer $r$ from $R$ to $2R+1$, put $z_{r,u}(W)=Q_{r,W}e^{uC}$ with the normalized ball kernel. For all exterior pairs, all real $u$, and an absolute constant $C_0$,
$$
 |\log z_{r,u}(W)-\log z_{r,u}(W')|
 \le C_0 R^3\beta^{2/3}.                                                   \tag{7}
$$
The same result holds for normalized restrictions to the slot's $G_i^+$ whenever the two conditioning masses are positive. In particular this includes the patch comparisons needed at $W\in G^-$. The proof uses no coupling between distinct core tilts. It also works for a positive continuous gauge-invariant interior weight supported within $\lfloor R/2\rfloor+1$.

### A source-free collar estimate

Work in lifted coordinates. Let $\Lambda$ consist of links with base distance in $[3R/5,5R/6]$. Keep all other links fixed. The source and the cut read none of $\Lambda$, so its conditional law is the ordinary Wilson specification. For the set $\mathcal P$ of faces fully supported on $\Lambda$ let $Q_\Lambda=\sum_{p\in\mathcal P}D_p$. At most $C R^3$ faces straddle the ends of the collar, by the one-base-step width. Changing all frozen links changes each crossing term by at most $4\beta$, and normalization at most doubles the log price. Comparing to each background and mixing the comparison law over the original torus marginal gives relative density at most $\exp(C\beta R^3)$ on free links.

`LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` 61, 75–79, 109, 146–160, 440–444, `joint_moment`, supplies under the original isotropic torus law
$$
 P\exp[(\beta/48)Q_\Lambda]\le\exp[(8+6\log50)|\mathcal P|/6].
$$
Its side and coupling hypotheses hold here. Since $|\mathcal P|=O(R^4)$, Jensen gives for every such background and hence after mixing,
$$
 E Q_\Lambda\le C(R^4/\beta+R^3).                                         \tag{8}
$$
This argument applies independently to each ball or full-torus replica below, for either sign and every tilt strength. It uses the original charge bound only before the conditional comparison.

### Exact exchange identity

Take two interiors at $W,W'$. In the initial product law $\nu$ the first is ordinary, the second tilted by $e^{uC}$, each separately normalized. In the target law $\rho$ exchange the tilt assignments. Use either the uncut kernels throughout or the indicated restricted ones throughout. Exterior links are never swapped. Choose a cut radius $b$ uniformly among integers in $[2R/3,3R/4]$, and a grid of side $h$ with independent uniform integer offsets modulo $h$ in all four coordinates. Take $2\le h\le R/100$ and large enough $R$. Use the complete cubes of $h^4$ vertices inside the collar. Every cube meeting a crossing face of this cut is complete there, including its swept paths. The collar width leaves room for one-step padding.

In each such cube root a tree at the low corner. The path from the root increases coordinate 0 first, then 1, then 2, then 3. The union of these paths is a tree since every nonroot vertex has a unique predecessor. Gauge-transform by root-to-vertex products in each replica to make its own tree links 1, using the identity off the cubes. Keep the original tree link values as separate coordinates. Conditional on them every other link has just undergone fixed left and right multiplications in the Haar reference measure. Exchange all transformed non-tree links with bases of distance $\le b$ between replicas, then undo the gauges using the retained tree coordinates. Call this involution $\mathcal T$. It preserves product reference Haar. Gauge support is strictly internal to both free sets, including the incoming edges of the affected vertices.

Core observables exchange exactly since all their links are exchanged or both transformed values are 1, and they are gauge invariant. Every $G_i^\pm$ is untouched. The sum of the two actions changes only through plaquettes with links on opposite sides of the base cut. Let
$$
 L_{\mathcal T}=\beta\big(Q_{\rm after}-Q_{\rm before}\big)
$$
where $Q$ here sums charge in both replicas. This is **old log weight minus new log weight** after the source cancels. The exact identities at a fixed cut and grid are
$$
 E_\nu e^{-L_{\mathcal T}}=\frac{z_{r,u}(W)}{z_{r,u}(W')},\qquad
 D_{\rm KL}(\mathcal T_\#\nu\Vert\rho)
 = E_\nu L_{\mathcal T}+\log z_{r,u}(W)-\log z_{r,u}(W').                   \tag{9}
$$
They follow by changing variables in the target integral or taking its log density relative to the initial integral. Conditional partition normalizers of the two distinct base kernels cancel. The cut supports are preserved by the map. In particular the log ratio with $W'$ first is bounded **above** by the mean loss.

### Bounding the mean by a randomly placed axial tree

For one crossing plaquette either it meets a grid boundary, with probability at most $2/h$ over offsets, or all its vertices are in one cube. In the first case the two new charges total at most 8. There are $O(R^3)$ possible crossings per fixed cut. In the second case write $\widehat U_e$ for transformed link values. For a word $g_1\cdots g_j$ of unit quaternions,
$$
 \|1-g_1\cdots g_j\|^2\le j\sum_i\|1-g_i\|^2
$$
by telescoping and norm invariance. Inversion and conjugation preserve the norm to 1. Thus the two new charges together cost at most four times the sum of the old transformed link charges on that face across both replicas.

For a link $e=(x,\nu)$ internal to a cube, append it to the root path to $x$. Commute this last step back past the steps of indices $\mu>\nu$, from 3 downwards. Each interchange inserts one conjugated elementary face or inverse. The remaining path is the root path to $x+\hat\nu$. Thus
$$
 \|1-\widehat U_e\|^2\le 3h\sum_{p\in\mathrm{strip}(e)}D_p,\qquad
 |\mathrm{strip}(e)|\le3h.
$$
For a fixed direction and fixed coordinate residues of $x$ in the grid the strip is a fixed list of translations of $x$. As offsets vary, the residue vector at **each** $x$ is uniform. Consequently in the expected sum over all $x$ near possible cuts, a fixed physical face appears at most $3h$ times per link direction on average. To see this, first average over a common residue vector in the sum of the separate expectations. For each of its at most $3h$ displacements the equation for $x$ at a given face has at most one solution. Discard terms for links not contained in a cube. All retained faces are in $\mathcal P$. This uses linearity of expectation and does not assert independence of neighboring residues.

A fixed physical plaquette can cross for at most one integer $b$ since its bases have sup distances differing by at most one. Thus its crossing probability over $b$ is $O(1/R)$ independently of the grid. A link enters at most six such faces. Dropping the nonnegative old charges gives the pointwise grid and cut average
$$
 E_{b,\rm grid}(L_{\mathcal T})_+
 \le C\beta R^3/h+(C\beta h^2/R)(Q_\Lambda(U)+Q_\Lambda(V)).
$$
Now use (8). The resulting upper cost is
$$
 C R^3\left[\beta/h+h^2(1+\beta/R)\right].
$$
Take $h=\max(2,\lceil\beta^{1/3}\rceil)$, permitted eventually, and reverse $W,W'$ in (9) for the opposite orientation. This proves (7) for **every** exterior pair in the stated domain. Constants are independent of the rest of the volume and the source strength.

**Consequences.** At the smallest radius $M_u=\sup_\omega Q_{2R+1,\omega}e^{uC}$ is bounded by $\sup_W z_{R,u}(W)$ by the tower law. Thus $\log M_u-\inf_W\log z_{R,u}(W)\le C_0R^3\beta^{2/3}$. At each tuple radius $|\log f_j|\le C_0 n R^3\beta^{2/3}$ since the joint denominator averages the product of the row values, and likewise for $f_j^+$ on the retained domain. This gives the same bound on $|D|,|D^+|$ but leaves (3) unpaid. The old price in 4892D5 (8) is $O(n\beta R^3)$. Improving that price need not improve the clipped estimate when both exceed $R$.

## 5. P · A surface-order obstruction to the Jensen replacement on these very laws

The following lower bound concerns **the slack in (9)**. It is valid for the unmodified and restricted laws, throughout the two-loop regime and at every real core strength. It applies to the sharp base exchanges just defined, including the plain swap without gauge fixing. It leaves other transports and the exact log integral open.

### Local information at one crossing

Consider the conditional two-link density on $S^3\times S^3$ proportional to
$$
 \exp(2\beta x\cdot y+a\cdot x+b'\cdot y),\qquad
 |a|,|b'|\le10\beta,\qquad \beta\ge1 .
$$
For any product comparison law the relative entropy **from** this pair is at least its mutual information. I claim the latter is at least $1/262$ nats uniformly.

Write $Z(z)=\int e^{zq_0}\,dq$ on probability Haar and denote a field-$h$ law by $p_h$. For a transverse coordinate $s=q_1$ and axial coordinate $T=q_0$ at field $z\ge0$, let $v(z)=E s^2$. Rotating the $(T,s)$ plane, with derivative $s'=T,T'=-s$, and integrating derivatives of $s,sT,s^3$ times $e^{zT}$ gives
$$
 ET=zv,\qquad 1=4v+z E(Ts^2),\qquad z E s^4=3E(Ts^2).
$$
Thus $v\ge1/(4+z)$. Also $v=(1-ET^2)/3$ is decreasing since the $|T|$ density is tilted by $\cosh(z|T|)$ with increasing score $|T|\tanh(z|T|)$. The covariance of two increasing functions is nonnegative by taking an independent copy. Differentiating $v$ gives $E(Ts^2)\le z v^2$, so $Es^4\le3v^2$, including zero by continuity.

Let $W_*=\operatorname{span}(a,b')^\perp$ of dimension at least 2, and $J$ reflect $W_*$ while fixing its orthogonal complement. Simultaneous reflection preserves the pair law, so the marginal $M$ of $y$ is $J$-invariant. Given $x$, $y$ has law $p_h$, $h=b'+2\beta x$. For affinity $\mathcal A$ (integral of the square root of two densities multiplied), project the square root of $p_h$ onto the reflection-invariant subspace. Cauchy gives
$$
 \mathcal A(p_h,M)^2\le\frac{1+\mathcal A(p_h,J_\#p_h)}2,\qquad
 \mathcal A(p_h,J_\#p_h)=\frac{Z(|P_{W_*^\perp}h|)}{Z(|h|)}
 \le\exp\!\left(-\frac{2\beta^2\|P_{W_*}x\|^2}{4+12\beta}\right).
$$
The last step integrates $(\log Z)'=zv(z)$ up to $|h|\le12\beta$. Jensen gives $D_{\rm KL}(p_h\Vert M)\ge-2\log\mathcal A(p_h,M)\ge(1-\mathcal A(p_h,J_\#p_h))/2$.

To average the last bound, condition on $y$. Choose a unit vector in $W_*$ transverse to $a+2\beta y$ and let $s$ be that coordinate of $x$. For $t=2\beta^2s^2/(4+12\beta)$ one has $Et\ge1/128$ and $Et^2\le3(Et)^2$ conditionally. Then
$$
 E(1-e^{-t})\ge E\frac{t}{1+t}\ge\frac{(Et)^2}{Et+Et^2}\ge1/131 .
$$
The middle step is Cauchy. This proves the claimed information bound. The reflection is fixed before either integration. Only the conditional estimate of a coordinate uses a direction depending on $y$.

### Packing the cut and matching the actual global denominator

At a negative flat face in coordinate 3 of the base cut choose pairs of direction-0 tangential links at coordinates $-b$ and $-b-1$ with identical other coordinates in $[-\lfloor b/2\rfloor,\lfloor b/2\rfloor]^3$. Exclude coordinate-1 values at grid roots. Then neither link is a tree link because a direction-0 tree step requires every higher coordinate to equal the root coordinate. Select the most numerous joint residue class modulo 3 of the three free coordinates. Since $h\ge2$, there are at least $b/3$ available coordinate-1 values eventually, and at least $b$ choices on each other axis before selecting the residue. This yields at least $b^3/81$ pairs per slot. Distinct pairs share no face. Every pair occurs together on exactly one crossing plaquette, and all incident faces are in the source-free buffer. For the plain swap one can keep the same subcollection.

Condition on both replicas' tree data and all variables except these pairs in the first replica. Use $D_{\rm KL}(\nu\Vert\mathcal T^{-1}_\#\rho)$. In gauge-fixed coordinates the first conditional law factors into pairs of the form above. The two remaining sides of their common face give orthogonal quaternion changes of variables, and the other five staples of each pivot give field norm at most $10\beta$. In the pulled-back target the members of each pair belong to different replicas. No other face joins any selected variables there, so that conditional law factors across individual links. Source and restriction indicators are independent of the selected variables. Conditional additivity and the entropy chain rule therefore force
$$
 D_{\rm KL}(\mathcal T_\#\nu\Vert\rho)
 \ge c_* nR^3,\qquad c_*=(2/3)^3/(81\cdot262) .                            \tag{10}
$$
For (9) take $n=1$. The following version uses one pair of systems for the whole tuple.

Fix $j,W$ and write $P^0$ for either $P$ or $P^+$. In the restricted case take $W\in G^-$. Let $K$ be its normalized joint interior conditional at $W$. Write $K^S=e^S K/(K e^S)$ and $P^{0,S}=e^S P^0/(P^0 e^S)$. Take
$$
 \nu=K\otimes P^{0,S},\qquad \rho=K^S\otimes P^0 .
$$
The second replica is an entire torus. Swap simultaneously in the disjoint balls, keeping the first exterior fixed and all other links of the second replica. The same proof applies because no action term joins different swap regions. With $f_j^0=K e^S/P^0 e^S$ one gets exactly
$$
 -\log f_j^0=-\log E_\nu e^{-L_{\mathcal T}}
 =E_\nu L_{\mathcal T}-D_{\rm KL}(\mathcal T_\#\nu\Vert\rho).                \tag{11}
$$
There is no worst-boundary substitution or product of torus normalizers in (11). The lower bound holds separately for each deterministic grid and radius. It persists upon averaging their mean costs. Even mixing the transported laws before taking KL subtracts at most the entropy of the independent discrete map choice, by the chain rule with the choice retained and then forgotten. At fixed $h$ there are $O(Rh^4)$ choices per slot, hence loss $O(n\log R)$ in (10).

### Failure at the first capped moment

Use the restricted version of (11). Replace $D^+$ by the average of the mean costs and call the resulting signed score $\widetilde B_u$. For every $W\in G^-$, $\widetilde B_u\ge B_u^++c_*nR^3$ for deterministic choices or averages of their costs. Under $P^+$, $P^+ e^{-D^+}\le1$ by arithmetic-geometric mean. Hence except for probability at most $2^n e^{-c_*nR^3/2}$ all signs have $D^+\ge-c_*nR^3/2$. The cut score $H^+$ changes sign on reversing all signs since the reference law is fixed. On the intersection with $G^-$ one of any opposite pair has $H^+\ge0$. Its surrogate exceeds $R$ eventually. Thus even for a preselected opposite pair,
$$
 \max_{v\in\{u,-u\}} P^+\!\left[(1_{G^-}\min(R,[\widetilde B_v]_+))^2\right]
 \ge \frac{R^2}{2}\left(1-\frac{nq}{1-nq}-2^n e^{-c_*nR^3/2}\right).       \tag{12}
$$
Here the maximum of expectations uses the sum of the two capped squares. It does not assert a fixed winning sign at every field. Further deletions of ordinary probability $C e^{-\gamma R}$ subtract at most $C e^{-\gamma R}/(1-nq)$ inside the parentheses. This violates any fixed $A^n B$ for $k=1$ at fixed $n$. The genuine $B_u^+$ retains the entropy subtraction in (11). At zero source the true partition deficit is identically zero while this sharp-swap slack remains. That is a useful control on the interpretation of (12).

## 6. P and C · What can replace the prefix-torque budget

The following uses ordinary $P$ and the actual simultaneous $P_1$ of §2. Equation (2) already transfers the capped moment. It is important to work uncut here since the conditional expectation on a single layer then has the elementary one-step Markov property.

**First separation.** For all signs, (3) is equivalent up to fixed constants to (6) for both $|H|$ and $[D]_+$. Indeed $P e^{-D}\le1$, so $H=B_u-D$ has positive tail at $y$ bounded by the sum of the $[B_u]_+$ and $[-D]_+$ tails at $y/2$. The opposite sign covers $-H$. Then $D=B_u-H$ gives the other tail. The converse follows from addition. In particular controlling only the original linear annulus leaves a likelihood test. The thresholds in this equivalence need never exceed $R$.

### A reveal with bounded likelihood increments

On auxiliary probability space observe the joint layers of link bases at radii $2R,2R-1,\ldots,R+1$, in that order. At radius $R+j+1$ reveal all links in that joint layer in fixed order. To make the drift comparable to a square without an uncontrolled log jump, use an infinite sequence of independent noisy binary observations per layer, cycling through its finitely many real quaternion coordinates $x$. Given the field, each such observation has probability $1/2+x/4$ of 1, independently of other observation noises. Use exactly the same channel under both laws. After a layer the empirical means recover its coordinates almost surely under both laws, by the bounded independent law of large numbers. No new gauge fixing is required. The auxiliary observations themselves can depend on the coordinate frame. The recovered endpoint is invariant.

At any one observation write $p,q'$ for the two predictive probabilities of 1 given the same preceding record under $P,P_1$ respectively. Both lie in $[1/4,3/4]$ and
$$
 q'-p=\tfrac14\big(P_1[x\mid\text{past}]-P[x\mid\text{past}]\big).
$$
These conditional means use Wilson integrals with the preceding observation kernels included. For example the second law on an ordinary posterior is tilted by $e^S/P[e^S\mid\text{past}]$. No individual normalization may be substituted for this joint factor. Write $\Delta l$ for the log likelihood increment, either $\log(q'/p)$ or $\log((1-q')/(1-p))$, and $\Delta m$ for the ordinary martingale increment of $P[X\mid\text{record}]$. Give each observation in that layer weight $\omega=(j+1)/R$. Define
$$
 I_u=\sum_{\rm observations}\omega(p-q')^2,\qquad
 V_u=\sum_{\rm observations}\omega^2
 \left(\frac{\operatorname{Cov}_P(X,x\mid\text{past})}{4p(1-p)}\right)^2 .  \tag{13}
$$
The denominator follows by taking the difference of the two posterior means after the next bit. The covariance refers to the current ordinary posterior and retains all signs in $X$.

At the end of layer $R+j+1$ the density and ordinary score equal $f_j$ and $P[X\mid\mathcal F_j]$. Indeed conditioning on the full exterior yields functions only of that layer since the plaquette bases have width one, and conditioning back down to the observed layers preserves them. Earlier observation noise has no residual information given the actual layers. Thus
$$
 H=\sum\omega\Delta m,\qquad -D=\sum\omega\Delta l.
$$
An increment in block $j$ is present in exactly $j+1$ of the $R$ endpoints. In particular the outermost block has weight 1. The unobserved outer field has been integrated from the start.

**Finite-level limit detail.** Take limits of finite readings inside one block with earlier layers already known, then pass through the finitely many blocks. For fixed $N,\beta,S$ posterior expectations of bounded continuous functions converge since the readings recover the layer. One direct justification is to approximate each continuous endpoint function on the compact layer by evaluating it on empirical coordinate estimates projected to the unit spheres. Their bounded errors go to zero in mean square. Conditional expectation minimizes mean square error, so the actual posteriors converge as well, and a subsequence converges almost surely. The density at this fixed cutoff is bounded above and away from zero. The log passes to the same limit. Nonnegative exponential inequalities below pass by conditional Fatou and iteration over the finite blocks. The increasing sums in (13) are finite almost surely at each fixed cutoff. For $V_u$ this follows by orthogonality of the ordinary increments and $p(1-p)\ge3/16$, and for $I_u$ by the first exponential inequality below and bounded endpoint logs. This construction never takes $m\to\infty$ through the reading limit.

### Exact likelihood criterion and a sufficient site estimate

For one bit,
$$
 E_P[e^{\Delta l/2}\mid\text{past}]
 =\sqrt{pq'}+\sqrt{(1-p)(1-q')}\le e^{-(p-q')^2/4},\quad
 E_P[e^{-\Delta l}\mid\text{past}]
 =1+\frac{(p-q')^2}{q'(1-q')}\le e^{(16/3)(p-q')^2}.
$$
The first inequality uses the two squared differences of the square roots. Concavity of powers $\omega\le1$ and conditional iteration give, on the ordinary law with observation noise,
$$
 E\exp(-D/2+I_u/4)\le1,\qquad E\exp(D-(16/3)I_u)\le1.                   \tag{14}
$$
In particular
$$
 \Pr(I_u\ge y)\le\Pr(D\ge y/4)+e^{-y/8},\qquad
 \Pr(D\ge y)\le\Pr(I_u\ge3y/32)+e^{-y/2}.
$$
They hold for every $y>0$, so (6) for $I_u$ is necessary and sufficient for the extra likelihood test. This is a sum of **squared differences of posterior link means** with the original strengths and the original normalized radius weights. The auxiliary law is inside the probability on $I_u$. The final event for (3) concerns only the original Wilson configurations. No auxiliary favorable record is selected for each configuration.

For the site, a centered random variable of range width $s$ has log moment at $\alpha$ at most $\alpha^2s^2/8$ since its tilted variance is at most $s^2/4$. Conditional iteration yields
$$
 E\exp(\pm\alpha H-\alpha^2 V_u/8)\le1 .
$$
At $\alpha=1$, $\Pr(|H|\ge y)\le\Pr(V_u\ge y)+2e^{-7y/8}$. Thus (6) for $V_u$ suffices. Necessity of this last sufficient condition has not been shown. The exact linear test can instead be obtained from §7.

**Comparison with 604324.** The previous all-pins sufficient route sought first-layer squared ranges $O(R^{-11})$ for an unscaled site, $O(R^{-1})$ for the log likelihood, and a separate uniform outer price. Here a sufficient site test uses ordinary posterior covariances with $X$, already scaled by $d u_i$, and an exponential tail through $R$ of a weighted square sum. For one slot $d|u|\asymp R^5$, so pulling back the scaling gives squared budgets of order $y R^{-10}$ at tail height $y$, with radius weights squared. The likelihood requires an order-$y$ budget with single weights. These are different observation processes. There is no termwise comparison of their increments. The averaged route avoids a worst outside supremum altogether.

**What §4 pays.** The physical estimate (7) and (14) give the unconditional tail
$$
 \Pr(I_u>2C_0 nR^3\beta^{2/3}+4x)\le e^{-x}\qquad(x\ge0).
$$
The leading allowance still exceeds the entire useful range of (6). Thus knowing the correct predictable quantity is not a proof of the requisite directional decay. A conditional moment bound against every nonnegative tester of $\mathcal F_0$ would be much stronger than (3). $T_u$ itself is measurable there, including the restrictions, so such a bound already bounds $T_u^{2k}$ almost surely by level-set testing.

## 7. P and C · The three layers and a finite degree for the direct linear route

This section independently tests the direct statement on line 18 of the relay. I do not identify my degree with an unseen PDF definition. Fix positive weights $a_h$ before the tuple and write $Y=\sum_i\varepsilon_i a_{h_i}\psi_{h_i}(z_i)$, $|Y|\le C_a n$. Here $a_h$ is a head weight, unrelated to the lattice spacing $a_m$. Use the union of layers at base distances $R,R+1,R+2$. A sufficient and, up to constants, necessary family for the **existential two-head linear** estimate (5) is
$$
 R^5|\operatorname{Cov}_{P^+}(Y,F)|
 \le p_+\big(Cn+C'\log(1/p_+)\big),\qquad
 p_+=P^+ F\ge e^{-\kappa R}.                                                \tag{15}
$$
Use all signs and all invariant polynomial $0\le F\le1$ on those links, degree at most $36L_f$ in each link's real quaternion coordinates as specified below. A constant $C'$ can be absorbed by rescaling both free weights. If the weights are prescribed, keep the coefficient explicit. Constants and $0<\kappa<12$ precede the tuple. In the necessary direction choose $\kappa$ also below the transferred exception rate. This does not establish (15), or a criterion for an arbitrary fixed higher Weibull order.

**Necessity using half the separation.** Invoke the linear annulus bound at $\delta/2$ on the same level and placement, so $R'=\lfloor R/2\rfloor$. Every test at radii $R,R+1,R+2$ is exterior to all those smaller balls, since $2R'-1\le R-1$ and the other centers are separated. Hence
$$
 P[YF]=P\!\left[F\sum_i\varepsilon_i a_{h_i} A_i(R')\right].
$$
This uses the uncut tower property at each smaller radius. Test its good-event exponential by Jensen under $F\,dP/p$, $p=PF$, inserting zero in the exponent on the bad set. The bound is a fixed multiple of $n+\log(1/p)$ after multiplication by $R^5$, since $R/R'\le3$. The discarded term is at most $C_a n R^5 C_{n,h,\delta/2}e^{-\gamma R'}/p$. Take $\kappa<\gamma/2$ and use the allowed onset. In either direction replacing $P^+$ by $P$ costs $O_a(n^2q)$ in covariance and at most $nq$ in probability by the mixture identity. These errors times $R^5$ are negligible compared to the indicated mass floor, with a strict gap in exponents. Ordinary centering gives $PY=0$. This proof actually covers all bounded testers on the stated links in the necessary direction.

**Sufficiency via a single interacting sweep.** Start with an invariant indicator $F_0$ on the joint $R+1$ layers. In the ordinary torus, condition on everything off those layers. Update every layer link once in any deterministic order with its true one-link Wilson conditional, and evaluate $F_0$ on the final layer. Its conditional mean $F_1$ given the full starting field is in $[0,1]$. Each update preserves $P$ and leaves $Y$ unchanged, so $PF_1=PF_0$ and $P[YF_1]=P[YF_0]$. No mixing rate or independence of successive updates is required. Every incident face stays within the three layers of bases. No use of a cut heat bath is made.

In quaternion coordinates a one-link density against Haar is
$$
 k(v)=\exp(2\beta g\cdot v)/Z(2\beta|g|),\qquad |g|\le6
$$
where $g$ is a sum of six oriented staples. The $Z$ of §5 is even. Put $\rho=1+1/(24\beta)$, $\beta\ge1$, and take any integer $L_f$ with
$$
 4 e^{24\beta}\rho^{-L_f}/(\rho-1)\le R^{-12}.                              \tag{16}
$$
This permits $L_f=O_\delta(\log^2 R)$. Approximate $e^{12\beta s}$ at $s=g\cdot v/6$ and $1/Z(12\beta s)$ at $s=|g|/6$ on $[-1,1]$ by their Chebyshev truncations to $L_f$. For completeness, on $s=(w+w^{-1})/2$, $|w|=\rho$ or $\rho^{-1}$, the imaginary part of $12\beta s$ is at most $1/2$ in modulus. Throughout the intervening annulus $\operatorname{Re} Z(12\beta s)\ge\cos(1/2)Z(12\beta\operatorname{Re}s)\ge\cos(1/2)$. Both analytic functions are bounded by $2e^{12\beta}$ there (use $\operatorname{Re}s\le1+1/(24\beta)$). Integrating Laurent coefficients on these circles bounds the discarded tail on the unit circle by $4e^{12\beta}\rho^{-L_f}/(\rho-1)$. Pairing opposite powers gives polynomials in $s$ by the cosine recurrence. Both real functions are at least $e^{-12\beta}$, so (16) controls relative error. The reciprocal approximation is even and thus polynomial in $|g|^2$. These approximants are positive on the used domain.

Substitute both polynomials in every density in the joint integral for the sweep. The updated variables are integrated against Haar, including the bounded final indicator. Each factor before multiplication has degree at most $L_f$ in a given neighboring link since each staple is separately linear in its three links, and squaring $g$ doubles degree before taking powers up to $L_f/2$. An initial variable is a neighbor in at most 18 updates. This gives degree at most $36L_f$ per initial link. The scalar products and norms give gauge covariance of the transition factors, and integration of the final invariant indicator gives invariance. Equivalently one may gauge-average the resulting polynomial without increasing degree.

With $M_{\rm upd}=O(nR^3)$ updates divide the result by $(1+R^{-12})^{2M_{\rm upd}}$. This gives an invariant polynomial $F$ with
$$
 (1-O(nR^{-9}))F_1\le F\le F_1\le1.
$$
In particular the error in $P[YF]$ costs $O_a(n^2R^{-9})p$ with $p=PF_0$, **relative to the probe mass**. The multiplicative estimate avoids exponential degree at the event threshold. For $p\ge e^{-\kappa' R}$ with $0<\kappa'<\kappa$, (15) now applies eventually. Transfer from the cut law as above. This proves the ordinary indicator version with changed constants.

Finally test the two tails of $R^5P[Y\mid\mathcal F_0]$, which are invariant $R+1$ layer events. Above height $Cn+y$ their masses are bounded by $e^{-y/C'}$ or the floor $e^{-\kappa' R}$. Taking all signs, deleting at $y=C'\kappa'R$ and integrating gives a fixed positive exponential on the retained set with a base to the power $n$. The maximum over signs gives the sum of the weighted absolute projected sites. For transfer to the radius average, condition the signed first-layer score back to each $\mathcal F_j$. Delete where the average conditional exceptional probability exceeds $e^{-\kappa'R/2}$. Markov costs at most the exceptional coefficient times $e^{-\kappa'R/2}$. The omitted score costs at most $C_a n R^5 e^{-\kappa'R/2}$ there. Jensen on the retained score extended by zero gives (5) with changed constants. This argument uses the same level for the entire finite radius average. It supplies no likelihood control automatically.

## 8. P and C · Predictable bad boundaries and the actual future partition

### Audit of Edwin's finite-horizon proof

Use $s$ for the number of steps to avoid confusion with tuple length. Let $Y_i$ be real and $\mathcal B_i$ measurable, $G_i\in\mathcal B_{i-1}$, and $m_i(u)=E[e^{uY_i}\mid\mathcal B_{i-1}]$. Assume $m_i(1)\le e^{a_i}$ on $G_i$ and $m_i(1)\le e^{b_i}$ globally, with finite deterministic $a_i\le b_i$. For each $i$ fix $p_i>1$ and suppose $m_j(p_i)\le e^{c_j(p_i)}$ on $G_j$ for every $j<i$. Put $E_i=G_1\cap\cdots\cap G_{i-1}\cap G_i^c$, $A_*=\sum a_i$ and $\mathcal H_i=E[e^{\sum_{j\ge i}Y_j}\mid\mathcal B_{i-1}]$. Then
$$
 E e^{\sum_jY_j}
 \le e^{A_*}+
 \sum_i \exp\!\left(\sum_{j\ge i}b_j+
             \frac1{p_i}\sum_{j<i}c_j(p_i)\right)\Pr(E_i)^{1-1/p_i}.        \tag{17}
$$
The all-good term is bounded by peeling off the last increment with its past-measurable indicator, then iterating. On $E_i$ the exact contribution is $E[1_{E_i}e^{\sum_{j<i}Y_j}\mathcal H_i]$. The global bounds give $\mathcal H_i\le\exp(\sum_{j\ge i}b_j)$ by backward conditioning. Apply Hölder to the prefix on $E_i$, then enlarge the indicator **only in the higher moment** to the preceding good intersection. Peeling the prefix proves (17) using $m_j(p_i)\le e^{c_j(p_i)}$ only on $G_j$. Empty prefixes cause no difficulty. Conditional finiteness alone would not ensure a finite unconditional product, but these bounds do.

For $p,q'>1$, $1/p+1/q'<1$, three-factor Hölder gives the alternative contribution
$$
 \Pr(E_i)^{1-1/p-1/q'}\exp\!\left(p^{-1}\sum_{j<i}c_j(p)\right)
 \big(E[1_{E_i}\mathcal H_i^{q'}]\big)^{1/q'} .                             \tag{18}
$$
This is valid also at equality of the reciprocal sum with the probability factor omitted. Edwin's strengthening and localized version are correct. No independence, centering or common optimizer is needed. A different deterministic $p_i$ can be chosen for each summand if its prefix bounds are available. For Doob increments $Y_i=t(M_i-M_{i-1})$ one pays $p^2t^2L_i^2/8$ in log for a conditional range width $L_i$, by the variance proof of §6. The initial $tM_0$ must be included for a bound on the terminal exponential itself.

### The exact physical filtration

Use **finite** blocks $i=1,\ldots,R$ from §6, without noisy readings. Start at the trivial $\mathcal B_0$. At step $i$ set $j=R-i$ and reveal the joint layer at radius $R+j+1$ from each origin. Let $\mathcal B_i$ be the accumulated history. Work first under $P$. Put
$$
 h_i=P[X\mid\mathcal B_i],\qquad l_i=\log(P[e^S\mid\mathcal B_i]/P e^S),
 \qquad h_0=l_0=0,\qquad \omega_i=(R-i+1)/R .
$$
The zero subscript here is the empty history. At block $i$ the endpoints are precisely the $j$th ball score and log density of (1). The same statement under $P^+$ uses $h_0=P^+X$, $l_0=0$, and the cut kernels on supported histories. Indeed all annular charge boxes are contained within radius $2R-1$. Their outside data in any partially exposed cube have already been observed. Given the frontier layer, the unobserved exterior above $2R$ factors out of the normalized interior. Thus conditioning on these histories gives the same inner expectations as conditioning on the whole exterior under the corresponding law, almost surely.

Let $P^\circ$ stand for either choice and let $\Pi_i^\circ(w,dv)$ denote the law of the **unrevealed layer coordinates** needed for steps $i,\ldots,R$, given the prefix $w$. It is obtained by integrating the positive-link Haar Wilson density with all observed links fixed, multiplying by $1_{G^+}$ in the restricted case and dividing by that integral without the future tester. At the first stage this is the torus marginal. For $i>1$ it is the projection of the independent, conditional ball kernels at $R+j+1$, with the individual restrictions in the cut case. No product assumption about the initial joint layer is made.

For a positive test exponent $t$ distinct from the interpolation parameter of §2, take $Y_i=t\omega_i(\Delta h_i-\Delta l_i)$. The sum is $t(B_u^\circ-h_0)$. Conditional on $w$, the one-step moment at $p$ is exactly the integral of
$$
 \exp(pt\omega_i(h_i-h_{i-1}))\,\big(e^{l_{i-1}}/e^{l_i}\big)^{pt\omega_i}
$$
against the next-layer marginal of $\Pi_i^\circ$. In particular $p$ does not multiply the source inside $l_i$. The actual future partition is
$$
 \mathcal H_i(w)=
 e^{-t\omega_i(h_{i-1}-l_{i-1})}
 \int \exp\!\left(\frac tR\sum_{s=i}^R [h_s(w,v)-l_s(w,v)]\right)
            \Pi_i^\circ(w,dv).                                             \tag{19}
$$
This is summation by parts including the initial boundary term. The integral contains inverse powers of **all later projected densities**, with the original common torus normalization. It is not a single higher core tilt. For the alternative Doob template on a terminal field $F$, put $M_i=E^\circ[F\mid\mathcal B_i]$. Its future partition is instead
$$
 \mathcal H_i^{\rm Doob}(w)=e^{-tM_{i-1}(w)}
             \int e^{tF(w,v)}\,\Pi_i^\circ(w,dv).                           \tag{20}
$$
Both $B_u^\circ$ and the clipped $T_u$ under $P^+$ are terminal-measurable. For $B_u^\circ$ the deterministic mean includes the average reverse exterior KL, so bounding centered fluctuations alone misses a possible large drift. In particular $E^\circ B_u^\circ=E^\circ X+R^{-1}\sum_j D_{\rm KL}(P^\circ|_{\mathcal F_j}\Vert P^{\circ,S}|_{\mathcal F_j})$.

### Predictable events that can actually be paid

Before step $i$, for **each** test cube sum the deficits of just its tested faces whose four links have already been revealed. Let $\Gamma_i$ require each such partial sum to be at most $K_Ds/\beta$. Here $s=6k_c^4$ again. These events are predictable and nested decreasing. $\Gamma_1$ is certain. Every first failure is contained in $(G^-)^c$ by nonnegativity. One may add a zero increment after the last reveal to check the final sum. Consequently
$$
 \sum_i P(E_i)\le nq,\qquad
 \sum_i P^+(E_i)\le nq/(1-nq)
$$
for these first failures. Under the interpolated torus laws the same first bound holds because the source is disjoint from each cube. On $\Gamma_i$ the probability of later failing $G^+$ is at most $nq$ under the ordinary posterior and under the actual core-tilted posterior. To see this, freeze all unrevealed links off a tested cube. Its free bases are the intersection with the remaining inner ball, a rectangle in lifted coordinates, or the whole cube before observation. The frozen faces consume at most the first threshold by definition, the crossing charge is $O(k_c^3)$ and the remaining test has the estimate of §2. This proves the claimed bound at every such fixed history of the positive Haar kernels. It gives no bound on the later **score** in (19).

**What can be removed from (17).** For (3) we need only the signed exponential on a retained event. If the good one-step estimates have total log price $O(n)$ on predictable good paths and the probability of ever failing is $C_{n,h,\delta}e^{-\gamma R}$, use the all-good tower and delete the other paths. No higher prefix moment is needed for that conclusion. More generally the product of exponentials divided by their predictable one-step normalizers has expectation 1. Therefore a bound on the sum of the predictable log normalizers on a retained set suffices. The signed increments above then cost only the initial drift $tP^+X=O(tnqV_0)$ in the cut case.

If a full exponential of the **cap** is desired, the total contribution of failed paths is bounded by $e^{tR}$ times their probability. For the small cubes any fixed $t<12$ absorbs the polynomial in $q$. For large cubes every fixed $t$ works. More sharply for the charge events alone, $T_u$ is identically zero on each $E_i$. In (20) for this field, $M_{i-1}=0$ and $\mathcal H_i^{\rm Doob}=1$ there. This does not control $M_0=P^+T_u$ or the good steps. If additional failures are defined by predictable moment budgets unrelated to the cube test, the cap bound still works for $t$ below their decay rate.

**An interacting estimate for the localized tail.** For the likelihood part alone put $h_i=0$ in (19). Equation (7) gives $|l_i|\le C_0 nR^3\beta^{2/3}$, hence
$$
 \big(E^\circ[1_{E_i}\mathcal H_i^{q'}]\big)^{1/q'}
 \le P^\circ(E_i)^{1/q'}\exp(2t C_0 nR^3\beta^{2/3}).
$$
With $k_c=\lfloor R/8\rfloor$, the negative exponent from the charge probability is of order $R^4$ and dominates this cost at every fixed tuple, $p,q',t$. In fact the telescoped log-only prefix has absolute value at most $t C_0 nR^3\beta^{2/3}$, by nonnegative summation-by-parts coefficients summing to 1 for a nonempty prefix. Thus one can pay even the entire log-only failed contribution without (18) for these large cubes. The same crude method for the full signed variable adds a term of order $tV_0=O_{c,n}(tR^5)$ in the exponent, which the charge estimate alone cannot absorb. This is a failure of that price comparison. For the smaller cubes the log-only price is already too large. The full untruncated future estimate is open. The clipped and retained conclusions above require no such untruncated estimate.

## 9. P · Centering, clipping and the price of a held restriction

Let $\mathcal H$ be held data and $\eta=P(G^c\mid\mathcal H)<1$. Work on those fibers, with integrable $X$, $m=E[X\mid\mathcal H]$, $m_G=E[X\mid\mathcal H,G]$. These are conditional means within the **same base law**. Write $f_R(x)=\min(R,[x]_+)$. Then
$$
 m_G-m=-\frac{E[(X-m)1_{G^c}\mid\mathcal H]}{1-\eta},\qquad
 |m_G-m|\le\frac{\eta^{1-1/p}\|X-m\|_{p\mid\mathcal H}}{1-\eta}.             \tag{21}
$$
This is conditional Hölder for $1<p\le\infty$ with finite indicated norm. At $p=1$ use the direct numerator bound and at zero loss the shift is zero. For a variable of range width $w$ the mixture identity gives the additional bound $w\eta$.

Comparison at the fixed center $m$ costs at most $\eta(e^{\lambda R}-1)$ by the conditional mixture and the range. Changing center under the restricted law then costs at most $\lambda e^{\lambda R}|m_G-m|$ because clipping is 1-Lipschitz. Thus Edwin's proposed bound holds for $\lambda\ge0$. A useful alternative when an exponential estimate is already available is
$$
 E[e^{\lambda f_R(X-m_G)}\mid\mathcal H,G]
 \le \frac{e^{\lambda|m_G-m|}}{1-\eta}
       E[e^{\lambda f_R(X-m)}\mid\mathcal H].
$$
Both statements are almost sure for unspecified conditional versions. Neither implies a bound on $\eta$.

For one held Wilson row in §2, use $G=G_i^+$ and the corresponding ordinary $Q_{ij,W}$ on $G^-$. The conditional site shift is at most $32q$, hence aggregate score error at most $32qV_0$. With $X$ the full score at fixed tuple, its half-range is at most $16V_0$. Its torus mean shift at the ordinary cut is at most $32nqV_0$. For a **positive partition** $K e^S$ the exact change is instead
$$
 \log K^G e^S-\log K e^S=\log(1-\eta_S)-\log(1-\eta),\qquad
 \eta_S=K[e^S1_{G^c}]/K e^S .                                               \tag{22}
$$
Use this once for each normalized inner law and once for the torus, with the signs in (1). This is where actual tilted retention is required. Replacing $\eta_S$ by ordinary loss without proof could give an arbitrarily wrong estimate. Equation (2) keeps the original centering and uses (22) separately.

If a deterministic constant $d_i'$ is subtracted from the field at every point of the $i$th core and its site, $h$ shifts by $-d\sum_i u_i d_i'$ and each inner log shifts by $-du_i d_i'$. These cancel in the site-minus-inner-log combination. If the global source is changed consistently as well, its log shifts by $-d\sum_i u_i d_i'$ and that drift remains in $B_u$. Equivalently the normalized likelihood is invariant under a deterministic additive shift of its exponent while the site score moves. A held-dependent center constant on a row can be pulled out of that row integral only. It need not pull out of the torus normalizer. A cut torus also need not be translation invariant. In this audit no fresh row or global center is inserted.

On $G^-$, direct comparison of the two cap exponentials of $B_u^+,B_u$ costs at most $\lambda e^{\lambda R}\Delta$ by (2). The ordinary-to-restricted comparison at a fixed integrand costs at most $nq(e^{\lambda R}-1)$, and extending off $G^-$ costs the corresponding exceptional mass times the range. At fixed tuple these absolute costs vanish for $\lambda<12$ with the smaller cubes, or any fixed $\lambda$ with the large cubes. Since the useful rates in (4) are below 12 this leaves ample transfer slack. On any shared retained event the ratio due to the score error is already at most $e^{\lambda\Delta}$. No nonzero Wilson sign margin is deduced from these prices.

## 10. P · Other checks on the relay

**Sharper price for held integrable probes.** Suppose $U,B'$ are held, $U$ of half-range $M$, $B'$ integrable and retained fractions $w$ given those data are in $[a,1]$, $a=1-\epsilon>0$. Let $d=Ew$, $r=w/d$. In this paragraph $d$ denotes mass only. At a point with ratio $r$, the coefficient multiplying $B'$ in the covariance difference is $(r-1)U+EU-rE[rU]$. After midpoint centering its absolute value is at most $M(|r-1|+E|1-r r'|)$ with $r'$ an independent copy. For $r\ge1$ the parenthesis is at most $2(r-1)+2(1-ra/d)_+$, for $r\le1$ at most $2(1-r)+2(r/d-1)_+$. Both are bounded by $2\epsilon/a$. This proves the relayed cost $2M\epsilon E|B'|/a$. For sharpness take a rare atom with retention 1 and value $M$, the rest with retention $a$ and value $-M$, and the atom indicator as tester. Divide the covariance change by its ordinary probability and let that probability vanish. The held condition matters. It is available with $\epsilon=nq$ for core, first-layer and outer probes as in 604324 §8, not automatically for probes reading all charge boxes.

**Factorial distinction.** If $Z\ge0$ satisfies a common all-order bound $EZ^k\le A B^k(k!)^2$, expand $\cosh(t\sqrt Z)$ and use $e^x\le2\cosh x$ for $x\ge0$. Since $\binom{2k}k\ge4^k/(2k+1)$, $t\sqrt B<2$ suffices. For $Z=BXY$ with independent unit exponential variables the exact moments give divergence at equality by $\binom{2k}k\le4^k$. This is a sharp universal open range for all orders. For a linear exponential apply it to the square of the magnitude. It cannot simply replace the finite dyadic and capped argument in §3.

**Translated stencils.** In [604324 §§4–5](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md#L105) each selected pin occurs in only one crossing face. With $m_p$ pins, the exterior-only terms therefore have log oscillation at most $20\beta m_p$. Each of the two possible inner normalizers has log oscillation at most $4\beta m_p$. Comparing the synthetic mixture with ordinary pins at the same remaining exterior costs at most $28\beta m_p+L\log3$, or $20\beta m_p+L\log3$ with the same source. These prices include normalization by the two ranges. The transverse bound of §5 improves the earlier pivot variance to $v_*=1/[64(4+12\beta)^2]$ for $E^\partial/64$. For one copy the two synthetic means of the raw head differ by at least $128v_*$. Relative to the ordinary deterministic mean one directed deviation is at least $64v_*$ in expectation. Since absolute deviations are at most 32, at least $v_*/(1-v_*)$ of that mixture has absolute conditional deviation at least $32v_*$. With 12 pins this gives ordinary probability at least $(v_*/3)e^{-336\beta}$ for each fixed tilt away from the stencil. The favorable direction may vary by background. With 10 pins use 280 in the exponent. This verifies the relayed improvement and its resistance to $Ce^{-\gamma R}$ deletions on a logarithmic schedule. These probes still sit on the inner boundary. The separate sharp-swap obstruction in §5 keeps the actual central site and source locations.

## 11. Source and evidence ledger

All Lean paths below are relative to `LEAN/aperanton/Aperanton/` at the pin. These are source and dependency checks, not new kernel runs.

| Source and lines | What is and is not used |
|---|---|
| `LatticeGaugeModel4D.lean` 334–342, 469–472, 499–503, 566–576, 604–611, 654 | Fundamental carrier, face, gauge rule, action sign and Haar coordinates used by the exchange. |
| `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` 162–178, 456–464, 4696–4708, `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` 329–335, 369–381, 714–757, `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758 | `icnrCurvQuadCovDerivRem`, exponent 5, head and mixing, field switch and deterministic subtraction. |
| `SignedWilsonIntervals4D.lean` 125–128, `TwoLoopRescaledSchedule4D.lean` 144–153, 246–264, 439–456, `EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean` 1610–1615, 1655–1667, 1732–1741 | Schedule and supplied tower. `su2_complete_of_cold_schedule_on_scalar_loop_rows` uses an all-label hypothesis after the binary choices. |
| `UVCompositeOperatorLocalization4D.lean` 369–374, 501–508, 522–527, 925–944, 2424–2444, `MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean` 342–352, 367–375 | `ballLinkPred`, normalized kernels, `annulusCondCentred`, radius, `coreSum` and `coreOsc`. |
| `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` 124–137, 174–185, 235–251, 461–482, 704–716, 766–794, 807–840 | `JointExcessVarianceHyp` asks for all labels, pointwise all retained fields, all signs, every radius, all interpolation parameters in $[0,1]$, the oscillation exponential and exceptional control. `jointMomentClause_of_jointExcessVariance` also requires continuity, shift covariance, support, positive constants and the schedule growth hypothesis. Its direction is toward a moment. |
| `FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean` 312–358 | `AnnulusBoundOfTheTowerAtScheduleHyp` is existential with general Weibull orders. Equation (5) supplies only the two representative types at order one if the conditional input is paid. |
| `DyadicMomentsToExponentialTailsAndIntegrals4D.lean` 22–29, 45–47, 162–166, `JointAnnulusMomentFromConditionalOrdersUpToAnExplicitCutoff4D.lean` 154–176 | The former uses $X\le2n$, dyadic orders through $n$, $(Bp)^p$ and a weighted mass at most one. The latter uses a slope floor, the diagonal schedule, a sparse event and exterior patch stability. Neither is (3) for the present signed cut field. |
| `ReverseMartingaleShellMGF4D.lean` 486–499, 537–554, `TheMixedDifferenceOfAWeightPassesToTheNextLevelWithTheFactorOneAcrossARingOfBlocks4D.lean` 678–688, 1122–1139 | The shell weights agree with the nested linear decomposition. The full shell theorem has a covering and increment premise. `RingDensity.four` is a separate integrated mixed-ratio premise. No proof of it follows from the mean swap estimate. |

The charge declaration is cited in §4. The local notes 6C4C54, 4892D5 and 604324 were read with SHA-256 values beginning `4553ABDD2B77`, `076581638DFF` and `63380D6B47CD`, respectively, matching the relay's full values. I compared the cited module blobs with their working copies. In-memory controls tested the two one-bit inequalities on predictive probabilities 0.25 through 0.75 in hundredths, summation by parts on horizons 1 through 250, and the coordinate-1 count for all offsets of side lengths 2 through 50 and radii 24 through 125. These are checks on formulas. No Wilson system was simulated and no cutoff onset was certified computationally.

**Handoff.** For the direct linear route, attack (15) at the full event floor with (16). For the signed route one additionally needs (6) for $I_u$ under the joint posterior experiment, or a direct bound on the good-prefix costs in (19). Retain the relative entropy subtraction in (11) if using a sharp swap. The leading area cost cannot be used alone even at the first dyadic order. No proof here settles the actual signed estimate, all-label annulus, cold schedule, reconstruction or mass gap.
