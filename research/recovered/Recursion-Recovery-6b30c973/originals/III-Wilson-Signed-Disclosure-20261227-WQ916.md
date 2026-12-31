# A finite disclosure test for the signed Wilson heads

**WQ916 · 27 December 2026 · Independent paper handoff for Edwin and III/master**

**Decision.** For F112 and F123 the original joint signed test is equivalent, at the **same fixed exponential rate**, to a finite binary experiment with at most $C n\beta^2 R^{16}$ ordinary noisy scalar readings. If exact cell tests are permitted instead, the depth falls to $O(nR^4\log(\beta R))$ binary decisions. The full source stays in every partition function. The approximation price is bounded by a constant to power $n$, with one common ordinary exception. This includes the rate-one target as well as the fractional route. The proof below uses locality of the Wilson action, the three-dimensional boundary count and averaging of all $R$ radii. It does not invoke an annular overlap estimate.

In that finite experiment the remaining positive tail is determined exactly by two nonnegative sums on a tree of conditional probabilities. One measures directional relative entropy paid above a level. The other measures crossings of that level by the **signed difference** of the site innovation and the full log likelihood increment. Section 5 gives an independently sufficient test on the remaining conditional costs after the first crossing, together with unconditional finite-volume bounds and a necessary obstruction. Section 6 gives a physical counterexample to a proposed entropy shortcut. Section 7 gives an exact bounded-density criterion at the same rate. Section 8 audits HB734 separately.

The fixed-rate Wilson bound itself, the unrestricted numerical entropy constant and the equality of the two one-sided optimized limits remain open. All new proofs here are paper results for independent review. I used no agents, proof build, archived executable, live proof edit, commit or external message. Numerical log checks in §8 use fresh rational arithmetic.

## 1. Physical law and the order of quantifiers

I used the supplied audit *SKYDIVE_WILSON_E112_E123_TILTS_20261227_6C4C54.md*, §§2, 5–7, especially (2)–(4), (10), (14), (16)–(19), and checked against *III-Master-Relay.md* and HB734 §§8–9. The prior reference pin was 6c4c545e25164cce46b03d97f9df0d40daef19b7. No claim about current HEAD is needed. Logs are natural in §§1–7.

The finite periodic four-torus has positive links in $\mathrm{SU}(2)$ and product **probability** Haar reference. Use the unhalved trace and six positive plaquettes per site,
$$
 dP=Z^{-1}\exp\left(+\beta\sum_p\Re\operatorname{tr}U_p\right)\prod_e dg_e .
$$
For $h=(1,k,l)$ equal to $(1,1,2)$ or $(1,2,3)$ let
$$
 A=U_{01}(x),\quad B=U_{kl}(x),\quad
 C=U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1},\quad
 E_h(x)=8\operatorname{Im} A\cdot\operatorname{Im}(C-B).
$$
The imaginary parts are the three quaternion coordinates. In particular $|E_h|\le16$. Keep $\psi_h=E_h-P E_h(0)$ with the **original** ordinary centering everywhere. The names F112 and F123 refer to the respective tests.

Fix $c_h>0$, $r_*>0$, exponential rate $\lambda>0$, deletion rate $\gamma>0$ and base $D\ge1$ before tuple length, ordered list of heads or separation. For each fixed $n\ge1$, ordered list with repetitions and $0<\delta\le r_*$, allow one onset and an exceptional prefactor depending on that list and $\delta$. On the same schedule $K(m)\ge m$, put $R=\lfloor\delta/(16a_m)\rfloor$. Use $4\mid N$, $0<\beta\le N$, $N>8R+8$ and eventually $\beta\ge1$, $\beta=\Theta_\delta(\ln R)$ on the stated schedule. The reduction needs only $\beta\ge1$ eventually, and the high-frequency example uses $\beta=O_\delta(\ln R)$. All placements obey $a_m d_\infty(z_i,z_j)\ge\delta/3$ for every pair of distinct indices. Eventually the distance is at least $4R+3$. All signs are simultaneous.
$$
 \begin{aligned}
 \mathcal Y_i &= z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4,\qquad d=|\mathcal Y_i|,\\
 u_i &= \epsilon_i32R/c_{h_i},\qquad H_i=\sum_{x\in \mathcal Y_i}\psi_{h_i}(x),\\
 S &=\sum_i u_iH_i,\qquad X=d\sum_i u_i\psi_{h_i}(z_i),\\
 P_t &= e^{tS}P/(P e^{tS}),\qquad P X=P S=0 .
 \end{aligned}
$$
Here $P f$ means expectation. Both $X$ and $S$ are supported strictly inside the smallest balls eventually. The link bases read by a site lie in its translate of $\{0,1\}^4$. Throughout a proof for one sign suppress its subscript. Each sign has its own full $P_1$.

Let $\mathcal F_r$ be the exterior by link bases of the union of closed balls of radius $R+r$ for $0\le r<R$. These fields **decrease** with $r$. The ordinary conditional on a ball is the normalized patched Wilson kernel $Q_{ir,W}$. Its tilted version has density $e^{tu_iH_i}/Q_{ir,W}e^{tu_iH_i}$ relative to that kernel. No plaquette touches two interiors, so the joint conditional factors. In particular
$$
 M_r=P[X\mid\mathcal F_r]=d\sum_i u_i Q_{ir,W}\psi_{h_i}(z_i),\qquad
 F_r=\ln\frac{P[e^S\mid\mathcal F_r]}{P e^S}
     =\sum_i\ln Q_{ir,W}e^{u_iH_i}-\ln P e^S .
$$
The target is $B=R^{-1}\sum_r(M_r-F_r)$. This sign follows also by twice differentiating $F_r(t)=\ln P[e^{tS}\mid\mathcal F_r]-\ln P e^{tS}$. Its second derivative is the sum of the tilted local variances of $u_iH_i$ **minus** the full variance of $S$ under $P_t$, including every signed cross covariance. The first derivative at zero subtracts the core means from the linear site term in the audit's (3). Integration with $1-t$ gives exactly $B$. Changing $\lambda$ below does not change any tilt.

The joint target at rate $\lambda$ is one measurable event $G$ per placement and level, independent of signs, radius and interpolation, with
$$
 P(G^c)\le C_{n,h,\delta}e^{-\gamma R},\qquad
                  P[\mathbf1_G e^{\lambda B_\epsilon}]\le D^n
                    \quad\text{for all }\epsilon .
 \tag{1}
$$
It is the audit's (4) at $\lambda=1$. One fixed positive rate gives its (17). Indeed $P\exp(\overline F)\le1$ by Jensen, so with $\theta=\lambda/(1+\lambda)$ Hölder gives
$$
 P\left[\mathbf1_G\exp\left(\sum_i 2\theta R^5
 |\overline{Q_{ir}\psi_{h_i}(z_i)}|/c_{h_i}\right)\right]
 \le(2D^{1/(1+\lambda)})^n .
 \tag{2}
$$
Use the same event before summing over signs and $d|u_i|\ge2R^5/c_{h_i}$. This is a sufficient route in the two-head sector. It does not assert the stronger separate single-origin outer supremum test (19) of the audit.

## 2. The actual nested record

A plaquette reads bases at mutual sup distance at most one. For each radius, all purely exterior factors cancel in the normalized kernel. Thus $M_r,F_r$ are sums of functions of the individual first exterior layers, plus the deterministic global constant in $F_r$. We can replace the full exterior for these two conditional expectations by the record of layers from radius $2R$ **inward** through $R+r+1$, by the tower property. This holds for the likelihood itself before taking a logarithm.

Number the layers $j=1,\ldots,R$ with base radius $2R+1-j$ in every box. Let $\mathcal L_j$ be the exact record through layer $j$, and $\mathcal L_0$ trivial. The corresponding radius index is $r=R-j$. The number of links in one layer per box is at most $L_0 R^3$ with $L_0=2304$, since at radius $b$ it is $4[(2b+1)^4-(2b-1)^4]$. All layers together have at most $L_0 nR^4$ links. No factor involving the volume of the remote torus is lost.

### The finite channel

At each occurrence of a link quaternion $v$ in a layer take
$$
             m_b=\lceil\beta^2 R^{12}\rceil
 \tag{3}
$$
fresh independent signs per coordinate, with probability $1/2+v_a/4$ of plus, for $a=0,1,2,3$. This count is per coordinate, not a cutoff index. Use every such link exactly once in the schedule. The conditional channel given the field is the same under $P$ and $P_t$. Choose a fixed order within each layer. A predictable reordering completing exactly these readings works too, with any independent query coins included in the history. Use no sign-specific ordering for the common event. The total is at most $8L_0 n\beta^2 R^{16}$ bits for $\beta,R\ge1$. At fixed $\delta$ this is $O_{n,\delta}(a_m^{-16}\ln^2(1/a_m))$.

Write $\mathbb P$ for the joint ordinary law of field and bits, $\mathbb P_1$ for the joint full endpoint tilt. With $\mathcal D_j$ the completed noisy prefix, define
$$
 \widehat M_j=\mathbb E[X\mid\mathcal D_j],\qquad
 \widehat F_j=\ln\mathbb E[e^S\mid\mathcal D_j]-\ln P e^S,\qquad
 \widehat B=\frac1R\sum_{j=1}^R(\widehat M_j-\widehat F_j).
 \tag{4}
$$
These are conditional on the same joint ordinary law. In particular $\widehat F_j$ uses the logarithm **after** conditional averaging of the full likelihood. Coarse observations can couple boxes even though the exact interior kernels factor.

**Finite record theorem.** For every fixed $\lambda>0$ the field test (1) holds if and only if the analogous test on $\widehat B$ holds with a common event of the terminal noisy record. The exponential rate $\lambda$ is unchanged. Constants of the form $e^{C(\lambda,c)n}$ and a factor two in the exceptional prefactor suffice in each direction, with the additional negligible ordinary probability specified below. This is a theorem for the specified interacting measure. It does not posit a mixing or annular overlap estimate.

## 3. Proof of the finite record theorem

### Single-link likelihood and concentration

Call a block regular if the vector $w$ of twice the empirical coordinate means lies within Euclidean distance $1/256$ of some unit vector. If each coordinate is within $1/512$ of its true coordinate the block is regular. Hoeffding for signs scaled to $[-2,2]$ and a union bound give a common irregular probability at most
$$
        \eta=8 L_0 n R^4\exp[-m_b/(8\cdot512^2)] .
 \tag{5}
$$
This holds under every field law using the same independent channel, hence also under every full signed tilt. It is eventually below $e^{-\gamma R}$ for any fixed $\gamma$ with $n$ fixed.

Given a regular block, the single-link likelihood against probability Haar defines a reference probability $\pi_e$. Its negative log likelihood divided by $m_b$, ignoring constants, is
$$
 l(v)=-m_b^{-1}\sum_{a,l}\ln(1+Y_{al}v_a/2).
$$
On the closed unit ball its Hessian lies between $I/9$ and $I$, and $\partial_a l=(v_a-w_a)/(4-v_a^2)$. At a unit $z$ within $1/256$ of $w$ the gradient norm is at most $1/(3\cdot256)$. At a sphere minimizer $v_*$, strong convexity and $l(v_*)\le l(z)$ imply $|v_*-z|\le6/256$. Its gradient is radial of norm at most $(6+1/3)/256<1/32$. Taylor's theorem and $v_*\cdot(v-v_*)=-|v-v_*|^2/2$ give
$$
       |v-v_*|^2/32\le l(v)-l(v_*)\le |v-v_*|^2.
$$
It follows that $\pi_e e^{m_b|v-v_*|^2/64}\le C_0$ with a universal numerical constant. For instance take
$$
 C_0=e\,\frac{\int_0^\infty t^2 e^{-t^2/64}\,dt}{\sqrt3/6}.
$$
In chordal distance $r$ the Haar radial density is proportional to $r^2\sqrt{1-r^2/4}$ on $[0,2]$. For the denominator use $r\le m_b^{-1/2}$ and for the numerator extend the upper integral.

If $g$ is chordally $L$-Lipschitz, its difference on two iid copies has symmetric law with $\mathbb E\exp(m_b(g-g')^2/(256L^2))\le C_0$. Use the triangle inequality and Cauchy. Jensen against the second copy and the even power series, using $(2k)!\ge(k!)^2$, give
$$
 \ln \pi_e e^{t(g-\pi_e g)}\le C_1 t^2 L^2/m_b,\qquad C_1=256 C_0 .
$$
Zero Lipschitz constants are trivial. For the product $\pi$ of the single-link references in any regular completed prefix, reveal independent link variables one **link** at a time and iterate this bound on conditional means. With separate chordal Lipschitz constants $L_e(g)$ this yields
$$
 \ln\pi e^{t(g-\pi g)}\le t^2 v(g),\qquad
             v(g)=C_1 m_b^{-1}\sum_e L_e(g)^2 .
 \tag{6}
$$

### The interacting posterior and signed error

For a regular completed noisy prefix, the true posterior $\nu$ of the exact links in it is $e^W\pi/\pi e^W$, where $W$ is the log ordinary Wilson marginal density of those links relative to product Haar. The prior can be highly interacting. Six faces touch one link and the unhalved trace has chordal Lipschitz constant two there. Integrating the other variables preserves the log ratio bound. Thus $L_e(W)\le12\beta$. The following useful elementary inequalities hold:
$$
 \begin{aligned}
 D(\nu\|\pi)&\le4v(W),\\
 |\nu g-\pi g|&\le4\sqrt{v(W)v(g)},\\
 |\ln \nu e^g-\pi g|&\le 2(v(W)+v(g)).
 \end{aligned}
 \tag{7}
$$
For the first use convexity of the log normalizer between 1 and 2, then (6). The second follows by the entropy inequality at both signs optimized in $t$. For the third apply Cauchy to the numerator, Jensen to the denominator and use the second bound for the lower side.

Put $H_c=384\cdot32/\min_h c_h$. A first-layer link in box $i$ changes $M_{R-j}$ with Lipschitz constant at most $H_c\beta R^5$. To see this interpolate the two boundary actions linearly and differentiate the ordinary normalized expectation. The derivative is a covariance, bounded by $32d|u_i|\cdot12\beta$ times the chordal distance. No source reads that link. For $F_{R-j}$ the log derivative is the difference of the two tilted and ordinary action means, bounded by $24\beta$ times the distance. These bounds apply with all other layer values fixed. Write $M^{(j)},F^{(j)}$ for these exact quantities as functions of layer $j$, including any deterministic constants.

With $C_2=C_1 L_0$, set
$$
 V_W=144 C_2 n R^{-8},\quad V_M=H_c^2 C_2 n R,\qquad V_F=576 C_2 n R^{-9}.
$$
Then $v(W)\le V_W$ for any completed prefix, and $v(M^{(j)})\le V_M,\ v(F^{(j)})\le V_F$. Crucially each distinct layer contributes only once to the exact average, so for the terminal product reference
$$
             v(B)\le V_B=2(V_M+V_F)/R .
 \tag{8}
$$
The $1/R$ gain in this variance proxy is the reason for the power 12 in (3). Taking the worst single layer first would lose this gain.

By the tower law $\widehat M_j=\nu_j M^{(j)}$ and $\widehat F_j=\ln\nu_j e^{F^{(j)}}$, with $\nu_j$ the true posterior at the completed prefix. The marginal on layer $j$ of the terminal **product reference** is exactly its reference at that prefix. We need no such consistency for the interacting posterior. Equation (7) proves for every fully regular record
$$
  |\widehat B-\pi B|\le b_R=4\sqrt{V_W V_M}+2(V_W+V_F)=O_c(nR^{-7/2}).
$$
For all real $t$, applying (6) and Cauchy to the terminal posterior now gives
$$
 \boxed{\quad \ln\mathbb E[e^{t(B-\widehat B)}\mid\mathcal D_R]
              \le |t|b_R+2V_W+2t^2 V_B=:J(t).\quad}
 \tag{9}
$$
This is uniform in signs and regular terminal records. It compares actual signed variables and has no factor $e^{O(R^5)}$. All normalizers in (4) are intact. For fixed $t$, $J(t)\le C(t,c)n$.

### Common deletion in both directions

Suppose (1) holds. On the regular terminal records with $\mathbb P(G\mid\mathcal D_R)\ge1/2$, Cauchy and (9) at $-\lambda$ give
$$
 \mathbb E[\mathbf1_G e^{\lambda B}\mid\mathcal D_R]
       \ge \tfrac14 e^{\lambda\widehat B-J(-\lambda)}.
$$
This record event is common to all signs. Its loss is at most $\eta+2P(G^c)$ and its moment bound is $4e^{J(-\lambda)}D^n$.

Conversely let $H$ be the good terminal record event intersected with regularity. By (9) at $\lambda$, $\mathbb E\mathbf1_H e^{\lambda B}\le e^{J(\lambda)}\mathbb E\mathbf1_H e^{\lambda\widehat B}$. Take the common field event $G=\{\mathbb P(H\mid\text{field})\ge1/2\}$. Its loss is at most twice the record loss including $\eta$, and its moment costs another factor two. This proves the finite record theorem. The powers of two are harmless for $n\ge1$. The test uses ordinary deletion only. It never conditions the source partition on a good bit record or on a good core.


### A smaller deterministic experiment when noisy queries are unnecessary

For purely analytic use one can reduce the branching depth much further. Give each link a cell of a fixed partition of the unit sphere of chordal diameter at most $\eta_0=(\beta R^6)^{-1}$. For instance subdivide $[-1,1]^4$ into equal coordinate intervals of length at most $\eta_0/2$ and intersect the resulting cubes with the sphere, using a fixed tie rule. Remove null cells on a common null set. Each of the four interval indices uses at most $\lceil\log_2\lceil4/\eta_0\rceil\rceil$ bits. Read cells in the same outside-in order. This costs at most
$$
 4 L_0 nR^4 \left\lceil\log_2\left\lceil4\beta R^6\right\rceil\right\rceil
 \quad\text{bits}
 \tag{9a}
$$
or $O_{n,\delta}(a_m^{-4}\ln(1/a_m))$ on the cold schedule. The measurement is a deterministic function of the actual exterior. It is a different channel from the fresh noisy signs.

Use product Haar restricted and normalized separately on each observed cell for $\pi$. Every completed record of positive mass works. The proof of (6) now uses the range bound $\eta_0 L_e(g)$ per link and the centered exponential estimate for a variable in an interval, giving $v(g)=\eta_0^2\sum_e L_e(g)^2/8$. All the estimates (7)–(9) follow with $C_2=L_0/8$, and $\eta=0$ in the deletion comparison. In particular (1) is equivalent at its original rate also on this smaller finite tree. No pointwise $O(1)$ bound on the variation of $B$ over a cell was used. At this mesh the naive sum of single-link oscillations would cost order $nR^2$. The product reference and the average over disjoint layers avoid that loss.

For the deterministic binary tree use the two predictive branch probabilities in place of the noisy formulas and take the site contrast to be the conditional site mean in the plus child minus that in the minus child. Skip deterministic steps. The laws are equivalent at each finite cutoff, so all surviving branch probabilities are positive under both laws. The identities (10)–(19) and (28) below hold with these substitutions. The uniform logit derivative and the upper quadratic bound on binary KL using probabilities in $[1/4,3/4]$ are reserved for the noisy experiment. No physical noisy channel is being claimed to perform exact cell tests in logarithmically many readings.

## 4. Adaptive information, with the signs and radius weights retained

HB734 (26) spends information by subtracting the posterior uncertainty after each disclosure from its prior uncertainty. Its coefficient used independence on every surviving rectangle. The Wilson posterior is not a rectangle law. The applicable replacement is the chain rule for the evolving **relative** log density plus the ordinary projected site martingale. It has an extra positive drift and a signed innovation.

Let the bit history be $\mathcal H_i$ after $i$ readings, starting trivial. Denote a plus by $Y_i=1$ and a minus by zero in this section. The layer containing reading $i$ is $j$. Use
$$
 \omega_i=\frac{R-j+1}{R},\quad
 p_i=\mathbb P(Y_i=1\mid\mathcal H_{i-1}),\quad
 q_i=\mathbb P_1(Y_i=1\mid\mathcal H_{i-1}).
$$
The weight on layer $2R$ is one and on layer $R+1$ it is $1/R$. In index $r$ the weight is $(r+1)/R$. These are the fractions of completed prefixes containing that reading, distinct from the equal $1/R$ endpoint weights. Do not reverse the order.

For the next queried real quaternion coordinate $g_i$,
$$
 p_i=\tfrac12+\tfrac14\mathbb E[g_i\mid\mathcal H_{i-1}],\qquad
 q_i=\tfrac12+\tfrac14\frac{\mathbb E[g_i e^S\mid\mathcal H_{i-1}]}{\mathbb E[e^S\mid\mathcal H_{i-1}]} .
$$
Both lie in $[1/4,3/4]$. The same history includes all previous observations of the same link and rotations shared by other links. The $q_i$ are predictions under one simultaneous signed law, not under a product of separately tilted boxes. Put
$$
 \begin{aligned}
 k_i &=p_i\ln(p_i/q_i)+(1-p_i)\ln((1-p_i)/(1-q_i)),\\
 \ell_i &=\operatorname{logit}(q_i)-\operatorname{logit}(p_i),\\
 a_i &=\frac{\operatorname{Cov}_{\mathbb P}(X,g_i\mid\mathcal H_{i-1})}
                         {4p_i(1-p_i)},\qquad \zeta_i=\omega_i(a_i-\ell_i),\\
 b_0&=0,\qquad b_i=b_{i-1}+\omega_i k_i+\zeta_i(Y_i-p_i).
 \end{aligned}
 \tag{10}
$$
Here $\zeta_i$ is the scalar signed innovation coefficient. The field expression in the numerator of $a_i$ is exactly
$d\sum_j u_j\operatorname{Cov}_{\mathbb P}(E_{h_j}(z_j),g_i\mid\mathcal H_{i-1})$ with the site notation of §1. It is evaluated at interpolation zero. The other term is a finite log odds change at the full endpoint.

**Proof.** Conditional expectation of $X$ jumps by $a_i(Y_i-p_i)$ by binary regression. The log of the observed likelihood ratio jumps by $-k_i+\ell_i(Y_i-p_i)$, by evaluation at the two atoms. Sum the increments over the completed radii. If $L$ is the total number of bits,
$$
 \widehat B=b_L=K_L+M_L,\quad
 K_l=\sum_{i\le l}\omega_i k_i,\quad M_l=\sum_{i\le l}\zeta_i(Y_i-p_i),\quad
 V_l=\sum_{i\le l}p_i(1-p_i)\zeta_i^2 .
 \tag{11}
$$
$M_l$ is an ordinary martingale with predictable variance sum $V_l$. In particular $\mathbb E\widehat B=\mathbb E K_L$ is the average reverse KL of the ordinary completed records against the fully tilted records. Since $k_i$ lies between $2(p_i-q_i)^2$ and $(16/3)(p_i-q_i)^2$, the drift is nonnegative whatever the source sign. The square in $V_l$ contains the cross term $-2a_i\ell_i$. Relaxing to separate squares can destroy cancellation. If an odds change tracks a site contrast exactly, that step has zero innovation, but it still pays $k_i$.

There is a deterministic cutoff bound for every partial $b_i$. The weighted sum of completed and partial prefixes through step $i$ is a convex combination of their unweighted site projections minus log likelihoods, using the last available prefix in place of each future one. Thus
$$
 |b_i|,\ |B|\le L_R=64d\sum_j |u_j|=O_c(nR^5).
 \tag{12}
$$
Indeed $|X|\le32d\sum_j|u_j|$ and $S$ has range length at most $32d\sum_j|u_j|$. This polynomial bound will absorb the permitted deletion. It does not give a fixed-rate moment directly.

For data from an arbitrary alternative record law with next-bit chances $r_i$ on this same tree, the entropy version of (10) is
$$
 \mathbb E_\rho\widehat B=
 \mathbb E_\rho\sum_i\omega_i
 [a_i(r_i-p_i)+D(r_i\|q_i)-D(r_i\|p_i)],\qquad
 D(\rho\|\mathbb P_{\rm rec})=\mathbb E_\rho\sum_i D(r_i\|p_i).
 \tag{13}
$$
The divergences inside the sums are binary. This follows by evaluating the two log masses and applying the chain rule. In particular an event conditioning of ordinary probability $p$ spends $\ln(1/p)$. A KL budget alone permits a very small mass on a deleted branch of enormous signed score. The next test keeps the deletion scale explicitly.

### Positive local test at exactly the requested rate

At a history before bit $i$ write $b=b_{i-1}$ and $b^y=b+\omega_i k_i+\zeta_i(y-p_i)$, $p^1=p_i,p^0=1-p_i$. For any $x\ge0$ define
$$
 \begin{aligned}
 c_i(x)=&\ \mathbf1_{\{b>x\}}\,\omega_i k_i\\
 &+\mathbf1_{\{b\le x\}}\sum_y p^y(b^y-x)_+
   +\mathbf1_{\{b>x\}}\sum_y p^y(x-b^y)_+,\\
 W_\epsilon(x)=&\ \sum_i\mathbb E_{\mathbb P} c_i(x).
 \end{aligned}
 \tag{14}
$$
All terms are predictable and nonnegative. Crossings in **both directions** count. Only the two possible next predictions and the accumulated value at the past are used. There is no sign-independent bound on the log term being tacitly subtracted. The identity
$$
 W_\epsilon(x)=\mathbb E(\widehat B-x)_+
 \tag{15}
$$
follows by subtracting $(b-x)_+$ from the conditional mean of $(b^Y-x)_+$. Above the strike use $(w-x)_+=w-x+(x-w)_+$. Below it use the positive part directly. Telescoping starts at zero.

For $T>0$ define the fully predictable price
$$
 \mathcal C_\epsilon(T)=1+\lambda W_\epsilon(0)+
          \lambda^2\int_0^T e^{\lambda x} W_\epsilon(x)\,dx .
 \tag{16}
$$
This is a finite sum of elementary integrals over the tree. It is **equivalent** to (1) at the same rate, in the sense that it suffices and is necessary for some $\kappa>0$, $A\ge1$ fixed before the lists and separation to have
$$
                   \mathcal C_\epsilon(\kappa R)\le A^n
                     \quad\text{for every sign.}
 \tag{17}
$$
All binders and onsets are as in §1. Indeed the function
$$
 \phi_T(y)=1+\lambda y_++\lambda^2\int_0^T e^{\lambda x}(y-x)_+\,dx
$$
equals one for $y\le0$, $e^{\lambda y}$ up to $T$ on the positive side, and $e^{\lambda T}[1+\lambda(y-T)]$ above it. Thus (16) is its expectation. From the noisy analogue of (1), the good part costs at most $1+D_{\rm rec}^n$. For any $0<\kappa<\gamma/\lambda$ the bad part costs at most
$$
       (1+\lambda L_R)e^{\lambda\kappa R} C'_{n,h,\delta}e^{-\gamma R}=o(1).
$$
Conversely delete the union over signs of $\{\widehat B_\epsilon>\kappa R\}$. Its ordinary probability is at most $(2A)^n e^{-\lambda\kappa R}$ and the remaining moments are bounded by $A^n$. Section 3 moves the common deletion back to the field. Thus no power loss in $\lambda$ is needed. For example, a starting $\gamma$ allows $\kappa=\gamma/(2\lambda)$, with return deletion rate $\gamma/2$.

Equation (17) identifies the minimal remaining positive price for this channel. Evaluating it on the entire tree amounts to the original problem. The following sufficient test instead uses **unexponentiated conditional costs**, which can be controlled without a terminal signed tail. The distinction is important.

## 5. A sufficient first-passage test and actual finite-volume obstructions

Let $\tau_x=\inf\{i:b_i\ge x\}$ with $\inf\varnothing=\infty$, $T_x=\mathbb P(\tau_x\le L)$, $x>0$. Fix $H>0$. Define
$$
 \begin{aligned}
 U_x=\mathbb E\Big[\mathbf1_{\{\tau_x\le L\}}\Big\{
 &\min(1,3(b_{\tau_x}-x)/H)\\
 &+3(K_L-K_{\tau_x})/H+
           9(V_L-V_{\tau_x})/H^2\Big\}\Big].
 \end{aligned}
 \tag{18}
$$
Take the entire integrand as zero off a hit. The first term counts overshoot. The other terms can be computed at each first-hit prefix by conditional prediction to the end with the **ordinary** transitions. They involve the full signed sources through $q_i$ and the actual signed mismatch in (10). Neither a tilted path measure chosen post hoc nor a conditional variance of the whole hidden core is needed.

**First-passage implication.** Always $T_{x+H}\le U_x$. Suppose there exist fixed $x_0,H,\eta_0,\kappa,\xi>0$, $0<\eta_0<1$, such that at $x=x_0 n+jH$ through $\kappa R$,
$$
                 U_x\le \eta_0 T_x+C_{n,h,\delta}e^{-\xi R}
 \tag{19}
$$
for all signs and placements with a common onset. Then (1) follows at every fixed
$$
             0<\lambda<\min\{\ln(1/\eta_0)/H,\ \xi/\kappa\}.
 \tag{20}
$$
In particular (19) with $\eta_0<e^{-H}$ and $\xi>\kappa$ pays rate one.

To prove it, after a hit of $x$ a subsequent hit of $x+H$, possibly at the same step, requires overshoot at least $H/3$, later drift at least $H/3$, or an upward martingale excursion at least $H/3$. Apply conditional Markov to the drift. For the martingale use the maximal inequality for its squared future increments given the stopping history, with expectation $\mathbb E[V_L-V_{\tau_x}\mid\mathcal H_{\tau_x}]$. This proves the first comparison. Iteration gives
$$
 T_{x_0n+jH}\le \eta_0^j+C_{n,h,\delta}e^{-\xi R}/(1-\eta_0).
$$
Delete all signs hitting the last grid level at or below $\kappa R$. Its ordinary probability is bounded by a tuple-dependent constant times $\exp[-\min\{\kappa\ln(1/\eta_0)/H,\xi\}R]$ eventually. Sum the exponential contributions of the remaining strips using the geometric series with ratio $e^{\lambda H}\eta_0<1$. The error from the second term tends to zero by $\lambda\kappa<\xi$. The initial band costs at most $e^{\lambda x_0 n}$ and the fixed prefactors fit a base to power $n$. Apply §3.

Here the allowed **mean remaining costs on the hitting ensemble** are of order $H$ and $H^2$, independent of rank and tuple size after reaching $x_0 n$. A generic order-$n$ restart bound would lose the required fixed rate. In checking (19) one may replace the two future costs by rigorously proved upper bounds at each hit, then average. As an example, if every such history has overshoot $\le H/24$, conditional mean remaining drift $\le H/24$ and conditional mean remaining variance $\le H^2/72$, then $U_x\le(3/8)T_x$. This is a numerical sufficient budget, not a Wilson estimate. The criterion is deliberately one-sided. Rare very large future costs can make it stronger than (17).

### A simple stronger sufficient assumption with no crossing variables

Fix positive $C_K,C_V,b$ before the list and separation. Stop *before* the first bit for which $K_i>C_K n$, $V_i>C_V n$ or $|\zeta_i|>b$. These tests are predictable. Require that the probability of any stop before completion, over all signs, is exponentially small under the ordinary law with a fixed rate. For the stopped experiment, Taylor's inequality gives
$$
 \mathbb E[e^{\lambda \zeta_i(Y_i-p_i)}\mid\mathcal H_{i-1}]
 \le\exp\big(\lambda^2 e^{\lambda b}p_i(1-p_i)\zeta_i^2/2\big).
$$
Iterate with the predictable compensator and retain only paths without a stop. The log moment costs at most $n(\lambda C_K+\lambda^2 e^{\lambda b} C_V/2)$ before §3. This version can be tested on prefixes without computing any $b_i$. The stop must be determined by the available past. A favorable stop is not itself a fresh independent sample.

### A directional test using only local forces

For either full sign and a held bit prefix, leave a queried shell link $g$ exact and integrate everything else. With $T_g$ the tangent derivative of the sum of the six incident unhalved traces, $\|T_g\|\le12$. Write $\langle\cdot\rangle_{t,g}$ for this normalized posterior with tilt $t$ and pin $g$. If the history already reads $g$, its own past likelihood is fixed at the pin and cancels. Other history likelihoods do not contain the pinned link. Let $p(g),q(g)$ be the ordinary and endpoint marginal densities at this prefix. Direct differentiation gives
$$
 \begin{aligned}
 \nabla\ln(q(g)/p(g))&=\beta(\langle T_g\rangle_{1,g}-\langle T_g\rangle_{0,g}),\\
 \nabla\big(\langle X\rangle_{0,g}-\ln(q(g)/p(g))\big)
 &=\beta\{\operatorname{Cov}_{0,g}(X,T_g)
                 -\langle T_g\rangle_{1,g}+\langle T_g\rangle_{0,g}\}.
 \end{aligned}
 \tag{21}
$$
The signs and the original site scaling are inside $X$. There are no derivatives of a core term at a shell link. The right sides may also be integrated along a geodesic from a reference link. Normalize $q$ by $\int p(q/p)=1$. Together with the ordinary one-link marginal and the conditional site mean up to a constant, these formulas determine the binary quantities in (10). This gives a way to test the **same sign difference** by local expectation contrasts, with no bulk log subtraction.

A separate sufficient route uses exact link revelations instead of bits, with the same layer weights. Given the exact past, let $\Gamma_i$ be $\pi$ times the supremum of the norm of the first gradient in (21) and $\Delta_i$ the analogous second quantity. Here $\pi$ is the geodesic diameter of the unit sphere. The conditional drift is $\omega_iD(p\|q)\le\omega_i\Gamma_i^2/8$ since $\mathbb E_p e^{\ln(q/p)}=1$ and the centered log has range length at most $\Gamma_i$. The centered signed increment has range length at most $\omega_i\Delta_i$. The bounded-range log moment estimate follows by integrating the second derivative of the log moment twice, since a variable of range length $l$ has variance at most $l^2/4$ even under exponential reweighting. Thus a predictable stop as above before either sum $\sum_i\omega_i\Gamma_i^2,\sum_i\omega_i^2\Delta_i^2$ exceeds $Cn$ gives log moment $\le(\lambda+\lambda^2)Cn/8$ on no-stop paths. Completion except on a common exponentially small ordinary set is required. For $O(nR^4)$ links, root mean square gradients of order $R^{-2}$ on the layers of order-one weight would suffice. The site covariance alone would need order $R^{-7}/\beta$ for a single head before multiplication by $d|u|$ and $\beta$. The permitted second-gradient test retains subtraction of the endpoint torque response. Supremizing over pins may be very costly. No such gradient estimate is inferred from the rough charge bound.


### Necessary budgets with their physical scaling

A necessary consequence of (1), by ordinary Jensen on $G$ and (12) on its complement, is
$$
 \mathbb E K_L\le P B=\frac1R\sum_r
          D(P|_{\mathcal F_r}\|P_1|_{\mathcal F_r})
      \le n\ln D/\lambda+o(1).
 \tag{22}
$$
The first inequality follows by data processing to each noisy prefix. The error is uniform for the specified placements after fixing the list and $\delta$. An observed average divergence growing past every such budget refutes the fixed-rate route. The reverse orientation is essential.

There is also a necessary **signed** second-order test. For one head write $A_i=\overline{Q_{ir}\psi_{h_i}(z_i)}$, $\sigma_i=32R/c_{h_i}$. Apply the two signs of the single-head estimate using $P e^{\overline F}\le1$ to get
$$
 P(d\sigma_i A_i)^2\le 4 D^{1/(1+\lambda)}/\theta^2+o(1)=:C_X+o(1).
$$
Indeed on its good event the exponential of $\theta d\sigma_i|A_i|$ has integral at most $2D^{1/(1+\lambda)}$. Use the quadratic term and (12) on the exceptional set. The one-head and tuple onsets can be taken together.

For any two distinct heads in separated boxes, even with different radius choices, conditional independence given the joint exterior gives
$$
 P A_i A_j=P[\psi_{h_i}(z_i)\psi_{h_j}(z_j)] .
 \tag{23}
$$
The first-layer data of either kernel are exterior to both interiors. In particular the absolute centered two-point function must be at most $(C_X+o(1))/(d^2\sigma_i\sigma_j)=O(R^{-10})$. This is a necessary scale at physical separation. A fixed-offset, then large-offset limit cannot be substituted at $R$ here.

Write $\widehat U_\epsilon=R^{-1}\sum_j\widehat M_j$ and $U_\epsilon=d\sum_i u_i A_i$. In the noisy schedule (10),
$$
 \mathbb E V_L\le 2\mathbb E\widehat U_\epsilon^2+
                         (64/9)\mathbb E K_L .
 \tag{24}
$$
Indeed the weighted site innovations add to $\widehat U_\epsilon$ and are orthogonal. On $[1/4,3/4]$ the logit derivative is at most $16/3$, so $p(1-p)\ell^2\le(32/9)k$. Apply the square bound only for this **necessary** test. The sufficient tests retain the cross term.

For each fixed list there is an absolute-in-rank constant $C_3(c)$ with $\mathbb E|\widehat U_\epsilon-U_\epsilon|^2\le C_3(c)n+o(1)$. To see it repeat (9) with $F$ omitted and $t=\pm1/\sqrt n$. The quadratic term of the sum of the two exponentials pays this second moment since $b_R/\sqrt n=o(1)$ for each fixed $n$ and $V_W=o(1)$. On irregular records use (5) and (12). Average (24) over the $2^n$ signs, keeping the same ordinary record. The cross terms of $P U_\epsilon^2$ vanish, yielding
$$
 2^{-n}\sum_\epsilon\mathbb E V_L(\epsilon)
 \le [4C_X+4C_3(c)+(64/9)\ln D/\lambda]\,n+o(1).
 \tag{25}
$$
This uses the one-head estimates for the diagonal. The asserted constant is independent of list and separation. Neither (22) nor (25) controls the exponential crossing profile. Ordinary mean budgets cannot be promoted to (19).

For a record probe $Z$ with finite second moment one can lower bound the actual residual by
$$
 \mathbb E V_L\ge
 \frac{\left(\operatorname{Cov}(\widehat U_\epsilon,Z)
       -\sum_i\mathbb E[\omega_i\ell_i(Y_i-p_i)\Delta_i^Z]\right)^2}
      {\operatorname{Var} Z},
 \quad \Delta_i^Z=\mathbb E[Z\mid\mathcal H_i]-\mathbb E[Z\mid\mathcal H_{i-1}]
 \tag{26}
$$
when the variance is positive. This follows from (11), orthogonality and Cauchy. A probe of record-only stopped data uses its full posterior increments, including information obtained before the last query. The signed subtraction is needed even if the probe reads actual invariant loops.

## 6. Does Wilson structure force a useful HB734 split?

**Answer for a direct identification.** HB734 (28) is a necessary condition on an independent pair of weighted partial sections and their additive color. The actual Wilson source is a core function. The Gibbs conditional law of arbitrary exterior variables given a record generally has no product-rectangle factorization. For a finite label $T$ and a target $S$, the literal information comparison behind that condition is $H(T\mid S)>\rho H(T)$, $\rho=(1-c)/2$. The following tests show the danger of asserting that Wilson structure excludes high ambiguity. Entropy in this section is in nats.

1. **Exact gauge example.** The links of a forest under any gauge-invariant held law are joint product Haar and independent of the gauge-invariant data, including the whole vector of core sources. Average the vertex gauges on the forest, fixing one root per component. The map from the independent remaining gauges to the new edge values is Haar preserving by successively solving out leaves. Apply this to the joint expectation against any invariant probe. Thus two disjoint forest labels supply genuinely independent inputs, and every nonconstant deterministic pair of their messages has $H(T\mid S)=H(T)$. If read first using independent noise, the forest carries zero $k_i$ and zero $a_i$ on those prefixes, even with repetitions. Once a joint read completes a cycle or a frame is held, these conclusions need a new argument. This example concerns a physical source independent of the input labels. It does not implement an additive sum table.

2. **Gauge-invariant example on the actual first layer.** At a positive flat face $x_1=R+1$ choose two tangential plaquettes in directions $2,3$ with bases separated by four units along direction 2, centered away from corners. For instance relative to one origin use bases $(0,R+1,0,0)$ and $(0,R+1,4,0)$ for $R\ge8$. Take the forward direction-2 link at the base of each as pivot. No plaquette touches both. Freeze the other links. The pivots are independent, with densities against probability Haar proportional to $e^{v\cdot g}$, $|v|\le12\beta$. Every core source misses both, so this is also true under every simultaneous $P_t$, all real $t$. Replacing each pivot by its plaquette product is an orthogonal transformation on unit quaternions at the frozen data. Write its half-trace $\cos\varphi$, and take the genuine invariant bit
$$
                      T=\operatorname{sgn}\cos(k\varphi),
                \qquad k\ge4\text{ an integer}.
$$
Ties are null. The Haar integral of $T$ times a polynomial of total coordinate degree at most $k-3$ is zero. In polar coordinates the angular average of a monomial is a polynomial in $\cos\varphi$ of at most that degree, since odd imaginary powers average to zero. Multiplication by the radial density proportional to $\sin^2\varphi$ gives cosines of degrees at most $k-1$. Their orthogonality to the even periodic square wave of frequency $k$ follows by shifting by $\pi/k$ on the full circle. Taylor remainder and the normalizer lower bound one by Jensen now give
$$
              |\mathbb E_t[T\mid\text{nonpivots}]|
                 \le e^{12\beta}(12\beta)^{k-2}/(k-2)! =:\epsilon_k .
 \tag{27}
$$
For example $k=R$ makes this smaller than $e^{-AR}$ eventually for every fixed $A$ on the stated schedule. Conditional on all the nonpivots, both binary probabilities lie in $[(1-\epsilon_k)/2,(1+\epsilon_k)/2]$. Since the source vector is measurable there, for any separate deterministic maps of the two bits, of which $l=1$ or $2$ are nonconstant, the message pair $T'$ satisfies
$$
 H(T'\mid\text{core data})\ge l\, h_{\rm nat}((1+\epsilon_k)/2),\qquad
 H(T')\le l\ln2,
$$
where $h_{\rm nat}$ is binary entropy in nats. This gives the strict HB734 ambiguity inequality for every such nontrivial split and any fixed $\rho<1$ eventually. It even survives an event of loss $\eta'<1$ under the law being tested up to a conditional entropy error of at most $(h_{\rm nat}(\eta')+\eta'l\ln2)/(1-\eta')$, by revealing the event flag. For a deletion common only under ordinary $P$ this last assertion applies only there.

There are many disjoint choices with separated pivots. The calculation is a counterexample to a universal **local** low-ambiguity inference on the physical model. These bits may be nearly useless to the signed response. It does not prove that every split of the full record has high ambiguity, construct a Wilson violation of (1), or disprove an additive theorem. In fact any coarse label explicitly computed from the full signed record can be informative about that record. The target in the entropy display is the core data, not an arbitrary function of the observed bits.

**Boundary and deletion scope.** The 604324 audit reported a worst-case adjacent-layer distinction using many boundary-translated stencils. Neither (9) nor (19) requires contraction of that whole operator. They keep the two deep heads, the full source and ordinary prefix frequencies. Exchanging those heads for a growing boundary detector would change $a_i$ in (10). No upper bound for the missing drift or residual has been borrowed from the overlapping annulus work.

If a future comparison restricts a probability law $\nu$ to an event $G$, the lost log normalizer of $e^H$ before base renormalization is $-\ln\nu_H(G)$ with $\nu_H=e^H\nu/\nu e^H$. For a normalized restricted base add $\ln\nu(G)$. Apply this separately to every actual global and conditional normalizer, with its own sign and history. Restricting the centered site also costs its conditional change of mean multiplied by $d u_i$. An ordinary exception in (1) does not certify any such tilted retention. Equations (3)–(25) use uncut kernels. An auxiliary field cut can destroy the derivative bound on the marginal $W$ if it pins a moving link or imposes a hard boundary. The earlier exterior charge event is not silently inserted.


## 7. Exact alternative through bounded reweighting

This section gives the closest counterpart of HB734 (30a). The adaptive identity (13) and the restriction on rare events are both essential. The formulation is useful when another argument controls relative entropies of an exterior law under a change of measure. It preserves the full requested rate.

Use the finite noisy tree or the deterministic cell tree under the ordinary record law $P^0$. For **each sign**, allow all adaptive choices $r_i$ of the probabilities of the next bit. At reachable histories propagate a capital $l$, initially one, by
$$
        l^1=l\,r_i/p_i,\qquad l^0=l(1-r_i)/(1-p_i).
$$
Require $0\le l\le e^{\kappa R}$ throughout, where $\kappa>0$ is fixed before the list. Zero-mass branches need no test. This is exactly $d\rho/dP^0\le e^{\kappa R}$ at the leaves, since prefix densities are conditional means. With independent random ordering coins either include their transition costs as well or just take the fixed schedule.

**Exact entropy criterion.** The signed test (1) at rate $\lambda$ is equivalent to the existence of $\kappa>0$, $C<\infty$ fixed before the lists such that every one of these policies satisfies
$$
 \boxed{\ 
 \mathbb E_\rho\sum_i
 \big[
 \lambda\omega_i a_i(r_i-p_i)+\lambda\omega_i D(r_i\|q_i)
        -(1+\lambda\omega_i)D(r_i\|p_i)
 \big]\le Cn .\ }
 \tag{28}
$$
The same binders on the cold schedule, geometry and placements apply. Ordinary $p_i$, true endpoint $q_i$ and the observable in $a_i$ **do not** become predictions under the testing law. The testing law only chooses where to look and pays for that choice.

Here is the proof with both directions. By (13) the left side is $\mathbb E_\rho U-D(\rho\|P^0)$, $U=\lambda\widehat B$. If the noisy test holds, pick a common $G$ of loss at most $C'e^{-\gamma R}$. Write $a=\rho(G^c)\le C'e^{-(\gamma-\kappa)R}$ with $0<\kappa<\gamma$. Apply the Gibbs inequality to the conditional law on $G$, keeping the term $-(1-a)\ln(1-a)$ from the normalization of its density. On the complement use $U\le\lambda L_R$ and the analogous normalization term, discarding the nonpositive log of its ordinary mass. This yields
$$
       \mathbb E_\rho U-D(\rho\|P^0)
           \le n\ln D_{\rm rec}+h_{\rm nat}(a)+a\lambda L_R .
$$
It is important that $L_R$ is polynomial. The same estimate applies directly to the field before discretization.

Conversely set $L_*=e^{\kappa R}>1$. There is $z>0$ such that
$$
             l=\min(L_*,e^U/z),\qquad P^0 l=1 .
$$
Indeed the mean is continuous from $L_*$ to zero. The policy with this terminal density obeys the prefix constraint. On every leaf $U-\ln l\ge\ln z$. Hence (28) gives $z\le e^{Cn}$. The saturated leaves have ordinary probability at most $1/L_*$. Off them $e^U=z l$, so their removal gives a moment at most $e^{Cn}$. Delete the union over all signs, of probability at most $2^n e^{-\kappa R}$, and use §3. This proves the equivalence at the same rate. The cap here is on an **adversarial record density**. It serves a different purpose from the additive multiplicity threshold in HB734. No truncation of the physical source is used.

In particular the admissible policies include conditioning on any terminal event of ordinary probability at least $e^{-\kappa R}$. Such a probe must satisfy $\lambda\mathbb E[\,\widehat B\mid A\,]\le Cn+\ln(1/P^0(A))$. Conversely such event tests alone give all smaller positive rates by applying them to upper level sets and integrating the resulting tail through $Cn+\kappa R$ in the variable $U$, then deleting higher values. A pure exponential tail at slope one can cost a linear factor in $R$ in the slope-one moment. The entire bounded-density test avoids this loss. Unrestricted KL budgets allow tiny amounts of weight where the signed score is of order $R^5$.

For a prospective proof of (28), its worst next-step reward with no continuation value at capital $l>0$ is a one-dimensional concave maximization. Restrict $r$ to
$$
 [0,1]\cap[\,1-L_*(1-p_i)/l,\ L_*p_i/l\,].
$$
The optimum is the projection onto that interval of
$\operatorname{logistic}(\operatorname{logit}p_i+\lambda \zeta_i)$, since the reward is $\lambda\omega_i k_i+\lambda \zeta_i(r-p_i)-D(r\|p_i)$. The immediate reward alone does not optimize the future. A sufficient inductive proof supplies a function $V(h,l)$ nonnegative at the leaves, at most $Cn$ at the root, and at each node at least the immediate reward plus $rV(h1,l^1)+(1-r)V(h0,l^0)$ for every allowed $r$. Iteration proves the bound. This local test uses no presumed outer supremum. Taking the exact optimal continuation simply solves the whole tree. A useful analytic majorant must use the actual dynamics in (10) or (21).


## 8. Independent audit of HB734

Return to bits in this section. I read the saved *III-Half-Bit-Couplings-20261227-HB734.md*, including the covering, shared-label, limiting and rate arguments. Here is an audit of the logical directions and an independent arithmetic check. No Wilson result is used.

### Variational equality and limiting order

For $G_n=(\mathbb Z/4)^n$, a section gives one point of each binary parity. The tested sum $S_0$ uses two fixed sections, sampled independently and uniformly with replacement. The two sections may differ. Define
$$
 g(t)=\inf_{n,A,B} H_{t/(1+t)}(S_0)/n-1,\qquad
 \Phi_t(p,q)=\max_{\pi\in\Pi(p,q)}\{H_\pi(X+Y)-t I_\pi(X;Y)\}.
$$
Use $H_0=\log_2|\operatorname{supp}|$ and the independent Shannon values at infinity. Write $\bar H$ for the mean of the marginal entropies and $\bar h$ for the mean parity entropy. HB734 (2) states
$$
 1+g(t)=\inf_{\rm partial}\Phi_t/\bar H,\qquad
 g(t)=\inf_{\rm arbitrary}(\Phi_t-\bar H)/(2\bar h-\bar H).
 \tag{29}
$$
Both denominators have to be positive. The first infimum is over laws supported on partial sections of a common group, the second over arbitrary laws there, and both allow all ranks.

**Audit outcome.** Both equalities survive. The first also works with identical laws for the identical-section problem. I do not infer the identical-law assertion for the second formula or equality of the mixed and identical constants.

* For a uniform full pair the variational identity $\max_R\{H(R)-t D(R\|P_{S_0})\}=H_{t/(1+t)}(S_0)$ follows by completing a divergence to the normalized power of $P_{S_0}$. Lifting $R$ with the original conditional representation law realizes its divergence at the input. Fixing the two marginals can only lower the maximum. This proves the easy direction. At zero restrict to the actual support.
* For the other direction swap the order of two independent copies on the two sides to equalize entropies. This doubles the optimum since the output entropy is subadditive and the joint information is at least the sum of the two component informations when each input has product marginals. Now use rational marginals and exact type classes of length $m$. On each coupling type the sum word is uniform on its sum type. Its mass is $2^{-mI+O(\log m)}$. For $\alpha=t/(1+t)<1$ the power sum lies between the largest single type contribution and the sum of the contributions. The exponent of each is $m[(1-\alpha)H_\pi(X+Y)-\alpha I]+O(\log m)$. Overlap of sum types does not reverse either inequality. This proves the limit after rounding the transportation array at fixed margins. At zero it is a support count. Rational approximation follows by coupling nearby marginals separately and compactness.
* On partial sections parity injection permits $d=\lfloor m\bar H-\sqrt m\rfloor$ common binary hash rows. The squared deviations after hashing have expected sum at most the original parity collision probability, which is $o(2^{-d})$. Both occupied sets have density at least half for some common hash. A fixed cover by $d+2$ translations per side exists by the expected missed count below one. One word per covered target suffices. At a given ordered pair of offsets each word pair contributes at most once, and its lifted output depends only on its sum. The power sum increases by at most $(d+2)^2(M_1M_2/2^{2d})^\alpha$ with $M_i$ the list sizes. This is subexponential. Vanishing variation by itself would not justify that step.
* For hidden entropy $r=\bar H-\bar h<\bar h$ use $\ell=\lfloor mr\rfloor$ common mod-four rows with **independent** uniform labels on the two sides. Set $Q=4^\ell$, $d=\lfloor m(\bar h-r)-\sqrt m\rfloor$. If a side has $M$ words and $K$ parity strings of equal fiber size, the variance of its count divided by $(M/Q)^2$ and the expected sum of squared parity counts with the same denominator are each at most $Q/M+2^\ell/K=o(2^{-d})$. The two collision probabilities for unequal and equal parities are respectively $4^{-\ell}$ and $2^{-\ell}$ for distinct words. For each sum word the kept pair mass, divided by the prescribed expected list sizes, has mean equal to its original mass. Its support as a random variable is gated by a label equation of probability $1/Q$. Conditional concavity therefore saves $Q^{1-\alpha}$ in the power sum. This saves $2\ell$ bits and leaves dimension $d$, giving the denominator $2\bar h-\bar H$. This argument uses independent labels even for equal underlying laws when proving the mixed result.
* For the one-sided integer comparison use odd-prime labels separating the alphabet, with $\log_2 Q=mr-o(m)$ and enough sublinear slack. Independent labels work for different lists. For one shared list and label, remove identical words first. Distinct words still have inclusion probability $Q^{-2}$ and the sum test has probability $Q^{-1}$. The identical pairs after covering contribute at most $2^{(1-2\alpha)d+o(m)}$ to the power sum. This fits since $\Phi_t\ge\bar H$ by the independent candidate. The integer formula is an upper construction, not an equality with a scalar search.

The left limit $\lim_{\alpha\uparrow1}\inf H_\alpha(S_0)/n=1+c_*$ is an infimum of infima. The same monotonicity for $\Phi_t$ follows by compactness and vanishing optimizer information as $t\to\infty$. For the opposite side let $d_Q=2n-H_Q(X,Y)$ and $w_p=\inf(H_Q(S_0)+p d_Q)/n-1$ over all tables and joint laws, $p>1$. Minimizing at fixed output law gives $1+w_p=\inf H_{p/(p-1)}(S_0)/n$. A near-minimizer has $d_Q/n=O(1/p)$ because at most $2^n$ pairs represent any sum and hence $H_Q(S_0)\ge n-d_Q$. Repetition makes its dimension grow. Conversely any sequence with $d_Q=o(n)$ tests every fixed penalty. Hence
$$
 \lim_{\alpha\downarrow1}\inf H_\alpha(S_0)/n=1+s,\qquad
 s=\inf_{n\to\infty,\ d_Q=o(n)}\liminf(H_Q(S_0)/n-1).
$$
One may not interchange the supremum in $p$ and the infimum in rank. The tail statement HB734 (30a) also survives. Conditioning on a subexponential-mass set of labels of surprisal at most $an$ gives deficiency $o(n)$ and support at most $2^{an}$. Conversely below $an$ by a fixed linear margin the joint law must give a fixed positive mass to that set, by $H_Q(S_0)\ge\mathbb E_Q[-\log_2 P_{S_0}]-d_Q$ and minimum surprisal $n$. Binary divergence then forces subexponential ordinary mass. The use of a liminf and slack in $a$ is essential. Nothing here proves $s=c_*$.

### Covering detail and the matching rate

There is a minor proof detail to make explicit in HB734 §7. If only half the bins meet the occupancy test, the union bound with $n+2$ fresh translations gives $2^n2^{-n-2}=1/4$, which by itself does **not** tend to zero. Equation (22) there implies a stronger premise. The fraction below $\mu/2$ is at most four times the average squared relative count deviation, so it is below $1/4$ with probability tending to one. The missed-bin probability is then at most $2^n4^{-n-2}$. This repairs the sentence without changing the law, offsets, exponents or finite disproof.

For clarity the new cap is $\sum_s\min(P_{S_0}(s),2^{-3n/2})$. The rank limits use a common section on both sides. With $p=(1,182,192)/375$, choose $m$ the first multiple of 375 satisfying $mh\ge n+\sqrt n$, and $\ell=\lfloor(ma-\sqrt m)/\log_2 3\rfloor$ with $h=H(p\bmod2)$ and $a=H(p)-h$. For a coupling type $\pi$ write $w_j=\sum_{i+k=j}\pi_{ik}$ on integer sums. The rate per rank is $E(K_1)/h$, where
$$
 E(K)=\min_{\pi\in\Pi(p,p)}\max(2H(p)-H(\pi),K-H(w)),\qquad K_1=3h/2+a .
$$
The old linear-slack parameters are $n_0=4920000000$, $R_0=hn_0/(n_0+130)$ and $K_0=K_1-315h/(n_0+130)$. The old rate is $E(K_0)/R_0$.

Here are the checks that make the new measured rate more than a proxy calculation. The class mass upper bound uses only distinct words and distinct targets. Reusing one word at different offsets costs at most $(n+3)/2^n$ total. The support bound uses the ternary sum test, not independence of output letters. For the lower bound the minimizing type is within variation $1/4000$ of the product by the trials below and Pinsker. Its rounded class has $L$ edges, uniform degree $L/M$ on $M$ type words. Given one edge, a second fails affine independence with probability at most $3/M+9M/L$ since its second point is uniform on its neighbors given its first. Multiplying by $3^{2\ell}$ still gives a vanishing relative variance bound. With both offsets zero, endpoint denominator overloads cost a vanishing **relative** fraction by conditioning on the retained edge and excluding its three-point affine line. At fixed sum $y$ and conditioned on $Ay=2c$, the matrix is uniform. Two nonzero ternary difference tests are dependent only at equality or reversal. Thus the retained count has variance at most twice its conditional mean.

The typical class has at least $2^{.46m}$ representations per sum eventually. Counting residue types gives the collision error bound $2^{1.54m-2n}+2^{.55m-n}+2^{.012m}3^{-\ell}$ after removing overloaded sums. The independent check gives $H(p*p\mid\bmod2)<.523104$ and $H(p*p\mid\bmod4)<.000119$, enough for the continuity margins. At a nonzero measured parity, target pairs are disjoint after forgetting orientation, so the conditional standard deviation sum after normalization is at most $\sqrt{2\cdot 2^{1.54m}/2^{2n}}$ for the selected class. It is negligible relative to the rare class. The proof gives the rate in probability and by deterministic selection. The unconditioned mean cap exponent for the new sampling law does not follow from the high-probability covering step. I found no need to revise the disproof.

### Fresh numerical enclosure

I evaluated integer rational bounds independently of the old bundled checks. Numbers here are in bits or bits per rank. Let $Q$ be symmetric with margins $p$ and take $Q_{00},Q_{01},Q_{11},s_0$ in units $10^{-30}$ respectively as
$$
 \begin{gathered}
 7120514768083184295792058,\quad1294920955200836806182927414,\\
 235567919669313239979731893875,\quad236248000678706888875608614 .
 \end{gathered}
$$
For either $K$ set $I=2H(p)-H(Q)$ and $J=K-H(w(Q))$. Use
$$
 d_{ij}=\log_2(Q_{ij}/(p_i p_j))+s_0\log_2 w_{i+j}(Q),\qquad
 e=\max_{ij}|d_{ij}-d_{i2}-d_{2j}+d_{22}|.
$$
The row and column terms vanish on the tangent space of fixed marginals. Convexity and $\|\pi-Q\|_1\le2$ give $(I+s_0J-2e)/(1+s_0)\le E(K)\le\max(I,J)$. For the new upper endpoint use instead $Q'=Q+(131/100000)(Q-p\otimes p)$, which has positive entries and the same margins. Only the upper bound uses $Q'$.

For reproducibility, rescale positive log arguments by exact powers of two to $1\le x<2$, set $v=(x-1)/(x+1)$ and sum $2v^{2j+1}/(2j+1)$ for $j=0,\ldots,95$, rounding each term **down** at $10^{-75}$. Add $96\cdot10^{-75}+2v^{193}/[193(1-v^2)]$ for an upper endpoint. Apply the same rule to $\ln2$ at $x=2$. The error in each binary log after division is below $10^{-71}$, including the exact restored integer. Linear entropy sums have probability weights. Even $10^{-60}$ widening for the displayed tangent and ratio arithmetic is more than sufficient. The numerical enclosures I obtain are

| Quantity | Lower | Upper |
|---|---:|---:|
| $h$ | .99937923149283724 | .99937923149283726 |
| $H(p)$ | 1.02346298630424399 | 1.02346298630424402 |
| $H(p*p)$ | 1.52310336341047713 | 1.52310336341047716 |
| $K_1-H(p*p)$ | .00004923864018548 | .00004923864018549 |
| $e$ | $1.87\cdot10^{-26}$ | $1.89\cdot10^{-26}$ |
| $10^9 E(K_0)/R_0$ | 5.81103073837523 | 5.81103073837525 |
| $10^9 E(K_1)/h$ | 5.82615264 | 5.82626545 |
| New Shannon excess | .49995073077503127 | .49995073077503130 |

For a quick independent check at $Q'$, $10^9 I(Q')$ lies in $(5.82264,5.82266)$ and $10^9 J(Q';K_1)$ in $(5.38756,5.38759)$. At $Q$ the old two active costs lie between $5.8074232800505$ and $5.8074232800506$ in units $10^{-9}$. For the double-centered score in HB734 §7 I get variance in $(.30035199,.30035200)$ and maximum absolute value below $8.073$, so the $t=2200$ strict Rényi test also survives. The rate improvement is specific to the two constructions. The prior overall bracket $.3565893173\le s\le c_*<.499950569676797127$ uses different certificates, which were not recomputed here.

## 9. Master-ready next step

**Use the joint test.** Choose fixed signs and expose the shells outside-in under ordinary probability. Equation (9a) is the shorter deterministic tree. Use (3) for bounded binary probabilities. For the actual $p_i,q_i,a_i$ in (10), the positive price (17) or the bounded-density comparison (28) is exact at the chosen rate, with the proof of the noisy reduction in §3. A lower bound violating (22), (25) or (28) under these laws would be a matched obstruction. High entropy of arbitrary exterior labels is insufficient.

**A complementary assignment to annular overlap.** Try to pay (19) only on the ordinary first-hit histories of the signed process. Sum the **remaining** predictive reverse divergences with weight $\omega_i$ and the mismatch squares with weight $\omega_i^2$. Keep the binary overshoot term. Alternatively use the restricted capital interval after (28) and the signed staple derivative (21) to majorize the continuation costs. These tests do not ask for independent variance bounds on the two bulk partition functions. The stopping rule, the law used to average first hits and the coefficients multiplying each head are part of the statement. I have no uniform bound on those future costs. A late-prefix estimate at one interpolation value, the axial subrecord alone or the fixed-offset covariance limit would not supply it.

**Scope and custody.** This is a new paper only, with no repository change or claimed Lean verification. It preserves HB734 and the earlier transfer packet unchanged. The open annulus calculation and any build or module allocation stay with their owners and III/master. Edwin can relay the paper. Nothing was sent outside this session.
