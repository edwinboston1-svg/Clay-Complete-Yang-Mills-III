# The common raw layer and the change of the Wilson prediction

27 December 2026. I use [CG418 §§1, 3, 8, 9](https://chatgpt.com/library/file/libfile_fde3_f-5814aea28ffc8191bf55796f76e9a944_78ed59bab5b08191b94c49438ccfef53), [the raw law](WilsonCurrentsThroughOneJointSeparatingLayer4D.md#1-physical-variables-and-pinning), [One angular integral](OneAngularIntegralAndTheOptimalPairCorrectionAtAWilsonTrial4D.md) (O) and [First crossings](FirstCrossingsAndRoughPartsOfAJointWilsonPrediction4D.md) (F). I give a smaller constant in the two-radius implication and a different scalar estimate for all layers after the first. The latter removes any level of a prediction already carried by the preceding complete layer. In §§8–11 I bound the cost of the observation compensator and use a local square root to pass from its conditional entropy directly to the angular derivative. Its variation on the regular part remains open.

## 1. Exact geometry and common pins

Write $x=\delta/(16a_m)$, $R=\lfloor x\rfloor$, $S=\lfloor3x/4\rfloor$. Both runs use the same $K(m)\ge m$, period, ordinary periodic SU(2) Wilson law $P$ at the same $\beta$, centers, head list and signs, with $3\delta/4$ as the second physical parameter. The original placement is allowed since its separation is at least $\delta/3$. Keep $4\mid N$, $N>8R+8$, $1\le\beta\le N$, $\beta=\Theta_\delta(\log R)$. The same conditions follow for $S$ eventually. All asymptotic estimates below are for $n\ge1$, with the empty list costing zero. For $D=R,S$ put
$$
 d_D=(\lfloor D/2\rfloor+1)^4,\quad u_{Dj}=32D\sigma_j/c_{h_j},\quad
 X_D=d_D\sum_j u_{Dj}\psi_j(z_j),\qquad
 T_D=\prod_j\exp\left(u_{Dj}\sum_{v\in[0,\lfloor D/2\rfloor]^4\cap\mathbb Z^4}
                  \psi_j(z_j+v)\right).
$$
Here $\psi_j$ uses $01$ with the transported difference of $12$ or $23$, subtracting the same ordinary periodic mean. See also [site and source](Aperanton/WilsonAngularCurrentsAtOnePinnedTrial4D.lean#L60). Repetitions are allowed at distinct centers.

For a single center write $W_r$ for **all** positive raw links based at maximum torus distance $r$. Each face reads only bases $p,p+e_i,p+e_j$. Their pairwise torus maximum distances are at most one, including across a seam. Their radii therefore differ by at most one, also at edges and corners. Conditioning on $W_{r+1}$ separates bases of radius at most $r$ from those of radius at least $r+2$. All faces touching the former read only the former and $W_{r+1}$. The remaining faces are independent of the former *as functions*, so the conditional density factors against product probability Haar. The same proof works jointly. The different balls of radii at most $2R$ are separated by a distance at least $16R/3-4R>1$ eventually. All insertions for a box have bases within $\lfloor D/2\rfloor+2$ of its center. There is no assertion of independence of the original unconditioned walls.

For $R+1\le r<6R/5$, eventually
$$
 7R/10\le S\le4R/5,\qquad 6S/5<r,\qquad r+1\le 2S,\qquad
 w=(r-R)/R\le1/5,\quad v=(r-S)/S\ge1/4 .
$$
Thus $W_{r+1}$ is complete in both runs at the incoming pivot. Use the same order on common later layers. In particular use physical $r$, the same even transverse coordinates, posts at $\pm\lfloor r/2\rfloor$, designated paths and endpoint normals, the same tethers, trees, solves and within-class and box order. The stage numbers $2D+1-r$ differ. After fixing auxiliary seeds, compatible ordering means that the fresh raw link and the set and values of already determined raw links *inside* $W_{r+1}$ agree. Taking the later-layer LF274 rule with ties resolved by the same physical coordinates gives this match. Indeed the common outer layer supplies the same links for the outward squares, and on reading the same field every reversible disclosure determines the same next raw value. Induct on the ordered disclosures, retaining the earlier boxes and preliminary paths. A frame depending on additional outer data is held at its actual value, with trials matched by the raw value. Its isometry transports both angular vectors together.

Use the actual prefix. One can price a stopped sublist from the full uncut compatible orders, since later disclosure has no effect on an earlier kernel. If only a stopped second estimate is available, it must include every matched pivot needed by the first. A smaller run stopping earlier without such coverage does not justify the implication. Nothing here couples two independent pasts, transports a noisy likelihood or conditions an early trial on a later success.

## 2. A shared prediction and different likelihoods

At the pivot in box $j$ let $c(z,u)$ be the product of ordinary factors touching its interior of radius $r$, with all local pins and the common wall inserted. Integrate every remaining local variable $u$. In either run all other factors give an exterior weight $e_D(y)$ independent of $z,u$, with the actual other pins. Write $T_D=T_{Dj}(u)T_{D,-j}(y)$ and $X_D=X_{Dj}(u)+X_{D,-j}(y)$. The latter terms in the other boxes need not be deterministic. Put
$$
 a=\int c,\quad b_D=\int c T_{Dj},\quad p_D=\int c X_{Dj},\qquad
 E_D=\int e_D,\quad F_D=\int e_DT_{D,-j},\quad J_D=\int e_D X_{D,-j}.
$$
The full three child masses are $E_D a,F_D b_D,E_Dp_D+J_Da$. A bar denotes probability Haar integration in the fresh raw argument. The parent masses are $E_D\bar a,F_D\bar b_D,E_D\bar p_D+J_D\bar a$. Consequently the child densities are $ce_D/(aE_D)$ and $ce_DT_D/(b_DF_D)$, the trial densities $a/\bar a,b_D/\bar b_D$, and
$$
 g_D=p_D/a-\bar p_D/\bar a,\qquad
 \ell_D=\log(b_D/a)-\log(\bar b_D/\bar a).
$$
The exterior site cancels between child and parent. No cancellation between $b_S$ and $b_R$ is used. With $L_D=\nabla\ell_D$ and $C_D=\nabla(g_D-\ell_D)$ differentiation in the same raw frame gives
$$
 C_R+L_R=q(C_S+L_S),\qquad q=\frac{R d_R}{S d_S}.                 \tag{1}
$$
This follows from $X_{Rj}=qX_{Sj}$ even before local integration. At any later layer of one run, whether matched or not, the same factorization leaves exactly the sign and head of the pivot box. At the first layer of either run this simplification is unavailable until a separator has actually been observed.

For $R,S>0$, $10S\ge7R$, let $k=\lfloor R/2\rfloor$. Then
$\lfloor S/2\rfloor\ge \lfloor(7k+4)/10\rfloor$ since $S\ge\lceil7k/5\rceil$. For $k=0,1,2,3,4$ the lower bounds are $0,1,1,2,3$. For $k\ge5$ the floor is at least $(7k-5)/10$, giving $3(\lfloor S/2\rfloor+1)\ge2(k+1)$ in all cases. Hence $q\le405/56$ with equality at $R=10,S=7$, and the separate triangle estimates of CG418 (53) give $3+6q\le1299/28$. The exact floors give $3R/4-1<S<3(R+1)/4$ and $q\to(4/3)^5$. The comparison below keeps the squared weights.

## 3. The weighted comparison at the original square

Use $U_{D,B}=\sup_z|B_D(z)|$ for $B=L,C$ at one incoming pivot. Let $A$ be the norm in CG418 (5) at $R$ including all likelihood entries and the signed entries at $r\ge6R/5$. Let $B$ be the joint norm at $S$ for $r\ge6S/5$. Use an injective match of pivots as above. For each inner pivot, Cauchy in the two **weighted** coordinates yields
$$
 w U_{R,C}\le \sqrt w\,(\sqrt w U_{R,L})
      +q\frac{w}{v}\sqrt{1+v}
              \sqrt{vU_{S,L}^2+v^2U_{S,C}^2}.
$$
Indeed the second summand bounds $qw|C_S(z)+L_S(z)|$ at the corresponding trial. Both $w/v=(S/R)(r-R)/(r-S)$ and $\sqrt{1+v}$ increase in $r$. Their product times $q$ is at most
$$
 q\frac{S/R}{6-5S/R}\sqrt{\frac{6R}{5S}}
 \ \longrightarrow\ (4/3)^5\sqrt{8/5}/3<9/5 .
$$
It follows by the triangle inequality on just the missing entries that eventually
$$
 \mathcal N_R^2\le A^2+(A/\sqrt5+9B/5)^2,\qquad
 \mathcal N_R\le(5/2)\max(A,B).                                 \tag{2}
$$
For three separate partial bounds $C'\sqrt n$ in the order of CG418 (53), $A\le\sqrt2 C'\sqrt n$ and $B\le C'\sqrt n$. The first inequality in (2) then gives $\mathcal N_R\le3C'\sqrt n$. These are implications for exact uncut suprema.

To recover **both** original Gram inequalities keep the test and the denominator of the original run. For each $D$ set $H_D=\tilde a_D^2\tilde b_D$ in the cavity convention of CG418 (13), and $J_{D,G},J_{D,L}$ its polynomial numerators. For $D=R$ use $\rho=\phi^2 H_R^2 dz/\int\phi^2 H_R^2 dz$ for the given nonzero square. Put $e_L=J_{R,L}/H_R-L_R$, $e_G=J_{R,G}/H_R-G_R$ where $G_R=C_R+L_R$. The two integrands against $\rho$ are
$$
 |L_R|^2+2L_R\cdot e_L+|e_L|^2,\qquad
 |G_R|^2+|L_R|^2-2G_R\cdot L_R
 +2(G_R-L_R)\cdot(e_G-e_L)+|e_G|^2+|e_L|^2-2e_G\cdot e_L .
$$
Thus the mixed integral is exactly $-2\int\phi^2 J_{R,G}\cdot J_{R,L}\,dz$ in the unnormalized numerator. Only $G_R$ is replaced by (1) on the inner range. There is no change of test measure to the smaller run. Use the vector errors in (13) and Minkowski, with null squares automatic. Per-pivot prices $U_{R,L}+R^{-16},U_{R,C}+R^{-16}$ suffice in (51).

Write $A_g,B_g$ here for the corresponding partial Gram norms with both weights and the per-pivot suprema, using their respective polynomial degrees. From CG418 (22) at fixed localization tolerance $0<\xi<1$ take
$$
 A\le A_g/(1-\xi)+48\sqrt{2n}R^{-14},\qquad
 B\le B_g/(1-\xi)+48\sqrt{2n}S^{-14}.
$$
The full original Gram norm is bounded by the right side of (2) plus $48\sqrt{2n}R^{-14}$. In particular $\max(A_g,B_g)\le(1-\xi)\sqrt{C n}/4$ suffices eventually for original Gram squared budget $Cn$ with slack. For a separate physical budget on $V_\epsilon$ use $\pi\mathcal N_R/\sqrt8$ before motion. For the corrected norm $\mathcal P$ of [Local angular loss (23)–(24)](LocalAngularLossInTheInvariantWilsonTransfer4D.md), add the stated norm error $576\sqrt n\,\beta R^2 B_* b_{\rm err}+48\sqrt{2n}R^{-14}$ to the full original Gram bound. Its ratio to $\sqrt n$ tends to zero for each fixed tuple. This argument uses exact features and the source localization estimate. It gives no upper bound for $A_g,B_g$ by itself.

## 4. Probability and motion

Take the union of the two **ordinary** exceptional events on the same field, each already common to every sign. With rates $\gamma_R,\gamma_S$ the resulting mass is at most
$$
 C_R e^{-\gamma_R R}+C_S e^{\gamma_S}e^{-3\gamma_S R/4}.          \tag{3}
$$
These $C_D$ are probability prefactors only. The use of two runs needs no independence. Equal rates give $3\gamma/4$, or $7\gamma/10$ using just the displayed coarse geometry. To retain $\gamma$ take $\gamma_R=\gamma,\gamma_S=4\gamma/3$ before the ordered tuple. A hypothesis available only at equal fixed rates gives no such inference. All bounds are per placement, with onset and probability prefactors allowed to depend on the list and separation.

Apply the comparison before cuts. At each run needing restoration use the four log retentions
$\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$,
where $R_t$ is the retention under its own normalized law. Use the retained ordinary site numerator divided by the retained ordinary mass at child and parent before subtraction. For $v_D=6 k_D^4$, $M_D\le n(4D+1)^4$, $\eta_D=M_D e^{-3v_D}$ add $M_De^{-4v_D}$ once to (3) and $(\pi/2)\sqrt{N_{p,D}}(10A_{X,D}+4)(24\beta+48)\eta_D$ to the $\sqrt{V_\epsilon}$ comparison at that radius, as in CG418 (45). Transport any input error through (2). With $k_D=\lfloor D/8\rfloor$ these charges allow any fixed rate. With $k_D=\lceil D^{1/4}\rceil$ both lower events allow any rate strictly below $18$ in units of $R$ using the exact floor conversion. A charge event cannot pay for an unpaid angular estimate.

## 5. Subtracting a scalar retained by the actual wall

Here is a direct route at the original radius that needs no compatible second run. Take $l\ge2$ from F §3 for threshold one, and $b=l+4$ fixed. For each center and sign write
$$
 M_s=E_P[X_{Rj}\mid W_s],\qquad K_s=E_P[T_{Rj}\mid W_s].
$$
These are the raw ordinary filling ratios with the internal faces at radii below $s$ and boundary $W_s$, using probability Haar for every internal link. By §1 they are also the predictions given all raw links of that box's exterior, meaning all bases at distances at least $s$ from its center, anywhere on the torus. In this paragraph the sigma fields are these **nested exterior** fields. $M_s,K_s$ are two ordinary martingales as $s$ decreases, for fixed terminal observables. We only use $s\ge R+1-b$, beyond every internal stencil for large $R$.

At each later layer $r=2R-1,\ldots,R+1$, put $t=r+1$, $s=r-b$ and
$$
 m=M_s-M_t,\quad V=K_s/K_t,\quad U=V-1,\quad H=m-U,\qquad
 D=(U^2+H^2)/(2+U).
$$
The two reference values at $t$ are already held. $V$ is positive and has conditional mean one at $t$. Its ordinary reweighting gives precisely the wall law at $s$ obtained by keeping the exterior at $t$ **ordinary** and then using the normalized local tilt inside. For a nonnegative function $f$ of both walls,
$$
 E_P[fV]=E_P[f T_{Rj}/K_t].                                      \tag{4}
$$
This does not replace $K_t$ by the periodic partition ratio. $D$ measures change, so its value is zero if both predictions are unchanged, even for arbitrarily large positive $K_t$ or large $|M_t|$.

At $r=2R$ use the **joint** $W_{2R-b}$ in all boxes and use $X_R,T_R$ in these predictions. Replace $M_t,K_t$ by $E_P X_R,E_P T_R$. This convention includes an unfinished first layer with exterior and other box factors still integrated. For every $r$ use $D_r^*$ equal to the maximum of $D$ over all signs at the first layer, and over boxes and both local signs later. Define
$$
 a_*=\min(1,\sqrt{C_{\rm tar}}),\qquad
 \theta_{2R}=1/2,\quad \theta_r=1/[2(R-1)]\ (r<2R),\qquad
 \tau_r=\frac{a_*\sqrt{\theta_r}}{2^{18}\beta R^{3/2}},\quad
 Z_r=(D_r^*-\tau_r^2)_+ .
$$
The same proof allows any positive deterministic $\theta_r$ summing to one. These terminal variables read **no raw link based at radius $r$ of any box**. Using $s=r$ instead would break this step.

Use the ordinary stopped filtration of all raw disclosures on the actual field, including the preliminary paths, at fixed independent auxiliary seed. Apply the cylinder proof of F §1 to the single continuous nonnegative field function $Z_*=\sum_r Z_r/\tau_r^2$ with first-passage level $e^{-24\beta}$. Its failure probability is at most
$$
 e^{24\beta}\sum_r E_P Z_r/\tau_r^2 .                              \tag{5}
$$
At any active incoming record the forecast of $Z_r/\tau_r^2$ is bounded by the forecast of the sum. Apply O (2) to **that summand alone**, since the whole sum may read the current pivot. Off this one event every fixed trial has ordinary child expectation $E_pD\le2\tau_r^2$. There is no filtration of changing terminal variables here. The argument integrates over the seed and needs no union over signs.

At that same trial let $F$ be the three angular force components. Its faces miss the interior of $W_s$. By the separation in §1, $M_s,K_s$ substitute inside the masses and fluxes. At a later layer use the local ratios of §2. At the first layer use the full masses. Writing $a_0,b_0$ for the ordinary and tilted child integrals in that convention, the divisors are
$$
 N=E_pV=b_0/(a_0 K_t),\qquad N^-=\bar b_0/(\bar a_0 K_t).
$$
Thus $\ell=\log(N/N^-)$, $g=E_p m-E_{p^-}m$ and
$$
 L=\operatorname{Cov}_p(F,U)/N,\qquad
 C=\operatorname{Cov}_p(F,H)+(N-1)\operatorname{Cov}_p(F,U)/N .
$$
The reference values are constant throughout this pivot. They cancel in the differences without changing either normalized child. In particular this deals with a scalar predicted from held links, including its multiplication of a tilted density. It does not make the residual $m$ orthogonal to $F$.

## 6. Payment for all layers and removal of rough parts

As in O §3, $2\tau_r |y|\le D+\tau_r^2(2+U)$ for $y=U,H$. At $E_pD\le2\tau_r^2$ and $\tau_r\le1/32$ this gives both first moments at most $3\tau_r$. Thus $N\ge1-3\tau_r$ and each true squared vector norm is at most $3(96\beta\tau_r)^2$ by $|F_i|\le12\beta$. Use the actual squared integrands in §3 with no change of radius to price each Gram by
$K_r^*=6(96\beta\tau_r)^2+2R^{-32}$ times its original test denominator. At most
$$
 4n[(2r+1)^4-(2r-1)^4]=n(256r^3+64r)\le 2304nR^3
$$
raw fresh links occur at a layer, including the first, since the bases are distinct within each direction and $N>8R+8$. All unpriced disclosures can be left in this upper count. With $R^{-28}\le(a_*/2^{12})^2$ the sum with $\omega_i=(r_i-R)/R$ satisfies
$$
 \sum_i(\omega_i+\omega_i^2)K^*_{r_i}
 \le4608 n\left[6(96a_*/2^{18})^2+2 R^{-28}\right]\le a_*^2 n/64 .
$$
The first layer thus has allowance of order $1/(\beta R^{3/2})$ in the scalar comparison. The later allowance is of order $1/(\beta R^2)$ and concerns only the **change** from a known value. Constants precede the ordered list. The Gram, corrected-norm and motion comparisons in §§3–4 apply with just the original radius and its one lower charge failure.

The high-count and connected rough parts of F §3 may be removed here as well. Use its graph on the faces contained in the single wall $W_s$ (or the union over boxes in the first comparison, with the bad event defined separately in each box). For later layers apply the held ball bound of root 2927 in the full field with positive multiplier $T_{Rj}/K_t$ in (4). A radius-$l$ free ball around a tested face misses $W_t$ by $t-s=b+1$ and misses every core eventually. The multiplier has oscillation zero there. The ordinary multiplier is one. This gives F (2) with $L_0=\lceil gR/\log R\rceil$ and second exponential $\exp(-\rho g R/(100J))$ under **each** of these two probabilities, with $J=6(4l+9)^4$. The same one-wall count follows since the number of candidate bases is at most $(2s+1)^4-(2s-1)^4$.

Here is an explicit bound on the late rough contribution. Set $A_j=32d_R |u_{Rj}|$. Then $|m|\le A_j$ and
$$
 D\le3(V-1)^2/(1+V)+2m^2\le3(1+V)+2A_j^2 .
$$
Hence for a bad local wall $B_{rj}$ the expectation of $1_{B_{rj}}D$ is at most $(6+2A_j^2)p_R$ for each sign, with $p_R$ the preceding two-exponential bound. Use the maximum over the **regular** local walls and both signs (zero if none), plus the sum of these bad contributions. This loses no multiple of the regular maximum.

At the first layer one may instead apply F (1)–(3) directly to the joint $W_s$ with threshold $\tau_{2R}$. The proofs require only the separation and the held balls above. For clarity let $B_g^0,A_g^0$ denote F §4's two regular terms on this wall with the joint, ordered $Q_i$ and $\eta=\tau_{2R}/(64n)$. Then a sufficient scalar inequality for (5) is
$$
 \frac{n(B_g^0+A_g^0)}{\tau_{2R}^2}
 +\sum_{r=R+1}^{2R-1}
 \frac{E_P[(\max_{j:\,B_{rj}^c,\ \pm} D_{rj}^{\pm}-\tau_r^2)_+]}{\tau_r^2}
 \le C_{n,h,\delta}\exp(-24\beta-\gamma R).                       \tag{6}
$$
Indeed (6) ensures the smallness hypothesis of F (1) eventually by F (3). The first regular term costs at most $768$ times its displayed contribution. All the rough parts inside (5) together cost at most
$$
 e^{24\beta}p_R
 \left[\frac{n^2(5376+4A_X^2)}{\tau_{2R}^2}
       + 2\sum_{r=R+1}^{2R-1}\sum_j\frac{6+2A_j^2}{\tau_r^2}\right].
$$
For $\rho g/(100J)>2\gamma$ and the displayed $\theta_r$ this is at most $e^{-\gamma R}$ eventually. There is no transfer from an ordinary bad event to a tilted one and no separate exponential sign factor. In particular the late local calculation has no preceding-box multiplier. A charge cut or another declaration of exceptional histories cannot replace (6).

## 7. Exactly which scalar changes can be charged once

There is a quantitative estimate without a gap or a hypothesis on correlations. It concerns ordinary shell losses. For a fixed box and sign on the later layers put
$$
 P_s^X=E_P M_s^2,\qquad P_s^T=-E_P\log K_s,\qquad
 B_s=2P_s^X+6P_s^T.
$$
These are deterministic. Both component sequences are nondecreasing in the inward direction. The martingale identity and conditional Jensen, applied to the actual filtration in §5, give
$$
 E_P m^2=P_s^X-P_t^X,\qquad
 E_P[V-1-\log V]=P_s^T-P_t^T .
$$
The derivative of $2(v-1-\log v)-(v-1)^2/(1+v)$ is
$(v-1)(v^2+v+2)/(v(1+v)^2)$ and the value at $1$ is zero. Consequently
$$
 E_P D\le B_{r-b}-B_{r+1}.                                      \tag{7}
$$
This follows after forming the signed square, using exactly the first inequality of §6's local rough calculation. There is no additional charge for the cross term. The second difference is the conditional relative entropy of the ordinary inner observation against its reweighted law, averaged over the ordinary outer observation. No relative entropy of the full bulk tilt has been used.

For deterministic $c_r\ge0$, summing (7) gives
$$
 \sum_{r=R+1}^{2R-1} c_r E_P D_r
 \le \sum_{u=R+1-b}^{2R-1}(B_u-B_{u+1})
      \sum_{\substack{R+1\le r\le2R-1\\u\le r\le u+b}}c_r .       \tag{8}
$$
Thus the exact multiplicity is the indicated sum, at most $(b+1)\max c_r$. Each single-step loss occurs once with this coefficient. Equivalently there is a separate telescoping sum on each residue class modulo $b+1$. The first layer has its own charge. No telescoping of conditional test norms at different pivots has occurred. Taking $c_r=\tau_r^{-2}$ and summing over boxes and both signs bounds the late part of (6) by (8). A sector carried without change across these layers has zero late price in this calculation, including when the site level differs from its periodic mean. Large changes can be localized by retaining the positive part in (6).

To check the size supplied by positivity alone, the range of $\log K_s$ for this box is at most $8\beta$ times the number of positive faces using the fixed wall and the interior. Indeed changing the fixed wall changes each such log weight by at most $4\beta$ in both the numerator and denominator. There are at most $6[(2s+1)^4-(2s-3)^4]$ possible such faces, using the two base layers and six orientations. Also $E_P K_s=E_P T_{Rj}$. Therefore $P_{R+1-b}^T-P_{2R}^T=O(\beta R^3)$, and the site difference is at most $A_j^2$. Even after telescoping, the resulting upper allowance for the late contribution to (5) has order at most
$$
 C_b\,e^{24\beta}\beta^2 R^4 a_*^{-2}
       \sum_j (A_j^2+\beta R^3).
$$
It grows. This comparison cannot certify (6). It gives no lower bound on the actual angular response.

In particular the unresolved estimate is an exponential tail for the **regular changing part** at the thresholds of (6), or a direct bound on its pairing with the true exterior force. The absolute regular prediction estimate F (4) also remains open. The next sections price the actual endpoint using a different potential.

## 8. The sign of the compensator and its actual bulk size

Use $S_0=\log T_R$ for the exponential source. The separate site $X_R$ is never exponentiated here. Take the ordinary filtration $\mathcal H_k$ generated by the actual ordered exterior disclosures of F §1, including all unpriced steps, starting before them, with a fixed seed. A fixed incoming subinterval can be treated by conditioning on its initial record. Pad at any predictable stop. For fixed signs write
$$
 Z_k(v)=E_P[e^{vS_0}\mid\mathcal H_k],\quad
 M_k(v)=Z_k(v)/Z_0(v),\quad
 x_k=E_P[X_R\mid\mathcal H_k].
$$
These are ordinary martingales at fixed $v$. At a fresh trial let $p(z)=a(z)/\bar a$, $q(z)=b(z)/\bar b$ be the two predictive densities, with $a,b$ the full ordinary and tilted masses. The normalized children are the full Wilson weight divided by $a(z)$ and that weight times $T_R$ divided by $b(z)$. Thus $M_k(1)/M_{k-1}(1)=q(z)/p(z)$, including at incomplete records, and
$$
 d_k=E_{k-1}[-\log(M_k(1)/M_{k-1}(1))]
     =\int p\log(p/q)\ge0 .
$$
Here and below $E_k$ conditions under the ordinary law. The logarithm has the **negative** sign in this price. The analogous formula for whole-wall observations uses the nested exterior fields of §5, giving §7's expectation. No claim identifies a diagonal of different site or tilted predictions with a single martingale.

Conditionally, Cauchy and Lyapunov give $Z_k(1) Z_k(-\lambda)^{1/\lambda}\ge1$ for $\lambda\ge1$. With $C_0(\lambda)=\log Z_0(1)+\lambda^{-1}\log Z_0(-\lambda)$ this proves
$$
 -\log M_k(1)\le\lambda^{-1}\log M_k(-\lambda)+C_0(\lambda).
$$
Stopping the positive mean-one martingale on the right at its first crossing proves the conditional probability bound $e^{-\lambda u}$ at level $C_0(\lambda)+u$. For all signs take $u=(\gamma R+n\log2)/\lambda$. Integration of the **fixed-sign** tail also gives at most $C_0(\lambda)+1/\lambda$ for the conditional mean of the negative-log maximum.

Here is an obstruction to this particular budget at the physical insertion. Write $a_j=|u_{Rj}|$, $W_j$ for the uncentered head, $d=d_R$, $A=d\sum a_j$, $c_0=\sum_j u_{Rj}d\,E_P W_j(0)$. At every permitted exterior prefix the disjoint core caps in [Ordinary stopping §2](OrdinaryStoppingAndSaturationOfTheSignedWilsonCore4D.md#2-simultaneous-maximizers-for-the-actual-insertions) give
$$
 \log Z_k(1)\ge16A-c_0-\sum_j C_j,\qquad
 \log Z_k(-1)\ge16A+c_0-\sum_j C_j,                                \tag{9}
$$
where $C_j=1024d+m_j(24\beta+\log(1/c)+(3/2)\log a_j)$,
$m_j\le64d$, $c=8/(3\pi^3)$. Indeed on the cap of radius $a_j^{-1/2}$ around the saturating field the loss in the exponent is at most $1024d$. At fixed exterior the Wilson conditional probability is at least $(c a_j^{-3/2})^{m_j}e^{-24\beta m_j}$. Multiply on disjoint cubes or condition successively before integrating all remaining links. Use the reversed saturating fields for the other sign. The core construction works for both heads, all repeated lists and every sign. In particular $\sum C_j\le A$ eventually. Conditional Lyapunov makes $C_0(\lambda)\ge30A$ **uniformly** for $\lambda\ge1$. Allowing $\lambda$ to grow cannot bring this cost down.

Likewise the bulk potential $G_k=\log Z_k(1)-E_k S_0$ satisfies
$$
                 G_k\ge7A                                                     \tag{10}
$$
eventually. To see this, apply the held-ball bound of F §3 now at deficit $1/16$ to each electric face in the core. Every fixed-radius ball here misses the pins eventually. With ordinary multiplier one, the expected imaginary norm is at most $1/4+C_{1/16}e^{-\beta/64}\le1/2$. Use $|W_j|\le16|\operatorname{Im} U_{01}|$ and (9). This checks the mean under the actual ordinary conditioning. Both bounds concern the full source inside the logarithm. Neither is a lower bound on $d_k$, on a marginal divergence, or on the physical Gram norm.

## 9. A smaller potential and a weighted conditional tail bound

The bulk potential is a nonnegative supermartingale with drift $G_{k-1}-E_{k-1}G_k=d_k$. Subtract its exact terminal forecast. If $N_*$ is the padded final index, define
$$
 J_k=G_k-E_k G_{N_*}=\log Z_k(1)-E_k\log Z_{N_*}(1),\qquad
 I_k=E_k[(x_{N_*}-x_k)^2] .
$$
$J_k$ is the relative entropy of the remaining ordinary record against its tilted law at this parent. Indeed the tilted density on the terminal record relative to ordinary is $Z_{N_*}(1)/Z_k(1)$ conditionally. Jensen gives $J_k\ge0$ and its drift is still $d_k$. The drift of $I_k$ is $v_k=E_{k-1}(x_k-x_{k-1})^2$. The compensators of the observable laws thus omit all information staying forever in the hidden variables. In particular (10) does not apply to $J_k$.

Let $w_k$ be the nonincreasing deterministic layer weight on each ordered step, including unpriced steps at the same radius, padded to zero at the end. One may use the full order with inactive updates equal to identity. Define
$$
 a_k=2 w_k^2 v_k+24 w_k d_k,\qquad
 B_k=2w_{k+1}^2 I_k+24 w_{k+1} J_k .
$$
For every stopping index $T$, $E_T\sum_{k>T}a_k\le B_T$ by the two drift identities and monotonicity. This version charges each reveal exactly once. It is an alternative to (8). If overlapping intervals of §7 are used, each unweighted one-step drift has the sum of the weights of the intervals covering it as coefficient **in conditional expectation from their start or earlier**. The pathwise sum of the forecasts made at different starting walls cannot be identified with that realized sum. One may use each residue class separately with its coarser filtration and add their bounds.

For $B>0$ stop charging after the first $k$ with $B_k>B$, so that the stopped charges $a'_i=a_i 1_{\{B_0,\ldots,B_{i-1}\le B\}}$ are predictable. At every $T$, $E_T\sum_{i>T}a'_i\le B$. Set $Y_k=\sum_{i>k}a'_i$. For every integer $p\ge1$,
$$
 E_k Y_k^p\le p! B^p .
$$
Indeed $Y_k^p\le p\sum_{i>k} a'_i Y_{i-1}^{p-1}$ by telescoping powers. Condition first at $i-1$, use predictability and induct. Therefore $E_0\exp(Y_0/(2B))\le2$ in conditional notation. For $b_*=\gamma R+(n+1)\log2$ one ordinary event of mass at most
$$
 e^{-\gamma R}+P\{\exists\sigma,k:\ B_k^\sigma>B\}                \tag{11}
$$
leaves $\sum_i a_i^\sigma\le2 B b_*$ for all signs. Here the $2^n$ cost appears explicitly in $b_*$. For $R\ge(n+1)\log2/\gamma$ it is at most $2\gamma R$ in total. This is not a bound uniform in lists growing arbitrarily fast at a fixed level. It has precisely the fixed-list onset convention. Even without stopping the same proof would apply given a uniform potential bound. The second term of (11) needs its own proof.

## 10. A localized derivative from the observation compensator

The terminal substitution in §9 is precisely $S_{\rm obs}=\log E_P[e^{S_0}\mid\mathcal H_{N_*}]$. For each earlier record $E_k e^{S_{\rm obs}}=Z_k(1)$, so it gives the same predictive densities $p,q$ including their two parent divisors. It need not give the same expectation of the physical force on arbitrary hidden fields. Below the derivative is taken on the **original** normalized integrals as functions of the fresh raw value, so no such equality is assumed.

We can charge one-step KL directly without bounding the variance of a large logarithm. At one pivot write $g=x_k-x_{k-1}$ in its trial argument, $\ell=\log(q/p)$, $h=1/(1200\beta)$, $D_0=\lceil64\log_2R\rceil$, $K_0=200(D_0+1)^8 h^{-5}$. At a selected $z$ consider a local variable $y$ in the cube of half-side $h$ in angular coordinates about $z$. Write $P_y=p(y)/p(z)$ and $Q_y=q(y)/q(z)$ in those coordinates. Use the local analytic function
$$
 f(y)=
 \begin{cases}
 2(\sqrt{Q_y/P_y}-\sqrt{p(z)/q(z)}) & q(z)\ge p(z),\\
 2(\sqrt{q(z)/p(z)}-\sqrt{P_y/Q_y}) & q(z)<p(z).
 \end{cases}
$$
The choice is fixed throughout the cube. At its center $\nabla f=L(z)$ in both cases. As in [Forecast increments §3](ForecastIncrementsAndRareTrialsInTheSignedWilsonPrice4D.md#3-from-the-process-to-every-trial-argument), $P_y,Q_y$ both differ from one by at most $1/4$ on the complex polydisk of radii $4h$. Indeed each trial-dependent six-face Wilson factor relative to its center differs from one by at most $\exp(12\beta(\exp(12h)-1))-1<1/4$. All other factors enter positive averages in the true ordinary and tilted masses. The square roots analytically continued from zero angle thus give $|f|\le6$. Similarly $|g|\le 2 A_X$ there by subtracting the ordinary parent mean in its numerator.

On the real cube let $u(y)=(\sqrt{p(y)}-\sqrt{q(y)})^2$. In the first case $p(y)f(y)^2=4p(z)u(y)/q(z)$, and in the second $p(y)f(y)^2=4P_y u(y)/Q_y$. Hence for probability Haar $dz'$ in this patch
$$
 \int_{\rm patch} p f^2\,dz'\le
 \frac{8 d_k}{\max(1,q(z)/p(z))}.
$$
Here $\int u\le d_k$ follows from $-2\log t\ge2(1-t)$ with $t=\sqrt{q/p}$. For the signed derivative take $g-f$ on **that same patch**. Its squared integral with weight $p$ is the integral of $p(g^2+f^2-2gf)$, bounded by $2v_k+16d_k$. Both patch functions are auxiliary differentiation tests.

For completeness the degree-$D_0$ Taylor polynomial of a function bounded by $A$ on the indicated polydisk has error $\le4A R^{-64}$ on the cube, with the exact first derivative at zero. Probability Haar has angular density at least $1/(8\pi^2)$ and $p(y)\ge3p(z)/4$. If the local squared integral with weight $p$ is $V$, the squared norm of the polynomial under uniform **probability** on the cube is at most $4\pi^2 V/(h^3 p(z))+32 A^2 R^{-128}$. For normalized Legendre polynomials the sums of squares of values and derivatives at zero through degree $D_0$ are at most $(D_0+1)^2$ and $(D_0+1)^4/h^2$ respectively. Tensorization and Cauchy in the three coordinates give the gradient bound with $K_0$ above. Therefore at every actual trial
$$
 \begin{split}
 |L(z)|^2&\le K_0[8d_k/\max(p(z),q(z))+36R^{-128}],\\
 |C(z)|^2&\le K_0[(2v_k+16d_k)/p(z)+(2A_X+6)^2 R^{-128}].
 \end{split}                                                    \tag{12}
$$
The signed derivative here is $G(z)-L(z)$ for the actual $G=\nabla g$. The patch need not carry substantial ordinary mass. Equation (12) costs one inverse predictive density, with no extra factor from the range of $\log(q/p)$.

Return to the original probability $\rho$ of §3 separately at every pivot. In (12) one can integrate the reciprocals against $\rho$ and take the per-pivot supremum. A uniform upper bound on either reciprocal is $e^{24\beta}$ since the six traces vary by at most $24\beta$ in the log weight, also with any held faces and either insertion. Thus each of the true weighted pairs of squared prices costs at most
$$
 K_0 e^{24\beta} a_k+K_0[36+(2A_X+6)^2]R^{-128} .
$$
This uses $8w_k+16w_k^2\le24w_k$. The estimate is pointwise, hence also valid for the two separate optimizing Gram tests at that pivot. For the signed test the full mixed and correction terms of §3 apply before Minkowski. Denoting the weighted Gram norm by $\mathcal T$, outside (11) we get
$$
 \frac{\mathcal T}{\sqrt n}\le
 \sqrt{2K_0 e^{24\beta} B b_*/n+
            2304 K_0[36+(2A_X+6)^2]R^{-124}}
           +48\sqrt2\,R^{-14}.                                  \tag{13}
$$
No endpoint estimate has been integrated in heat time. With $a_*=\min(1,\sqrt{C_{\rm tar}})$ a sufficient cap on the observation potential is
$$
 B=\frac{a_*^2 n}{128 K_0 e^{24\beta} b_*}.                       \tag{14}
$$
The first term under the root becomes $a_*^2/64$, with the rest vanishing eventually. The correction to $\mathcal P/\sqrt n$ and the moving-cut terms are those of §§3–4. This is a route to both (51) with the original rate if the second probability in (11) is $\le C_{n,h,\delta}e^{-\gamma R}$ at (14).

## 11. Comparison with the actual observation cost

One can unconditionally improve the bulk cap. Use a fixed joint inner wall $W_R$ of all centers, strictly inside every pin. Every record forecasts the prediction from that wall by the ordinary tower property and the face factorization. The same statement holds at a stop. In particular $Z_{N_*}(1)$ takes values in the range interval of the joint wall prediction. By the two-layer face count of §7 the log range is at most
$$
 L_*=48n\beta[(2R+1)^4-(2R-3)^4].
$$
The interval is uniform even at a partially completed first record. The positivity and tower identity therefore give $J_k\le L_*$ at every prefix, without comparing an arbitrary tilted history event with an ordinary one. The site range gives $I_k\le A_X^2/4$ by the elementary interval variance bound. The resulting cap is $A_X^2/2+24 L_*$. Compare this with (14), which at fixed list has order
$$
 n R^{-1-24c_1}(\log R)^{-13-1224c_1/121},\qquad c_1=11/(6\pi^2),
$$
on the two-loop schedule of O §6. The upper bound from the observation range is much too large. Unlike (10), this does **not** establish a large observation cost.

The exact surviving input to this compensator route is concentration of the conditional variance of the observable site prediction together with the conditional Jensen deficit of the observable partition ratio at (14), or a sharper price of the signed derivative than (12) on the modes carrying those two quantities. Neither the bound for a bulk potential nor the geometric shared-layer identity supplies it. This calculation establishes no counterexample to the physical inequality. The later-wall, compensator and localization calculations here are paper results. The [seven audited entries](../../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/CG418_1227_joint/README.md) concern the separate fixed-belt argument.
