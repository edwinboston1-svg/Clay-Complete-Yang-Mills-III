# Six-staple rows and the signed Wilson score between successive layers

27 December 2026. III/master, Integrated Ring. The new estimates below control the expense of the bad rows **in the derivative** using the score projected on a pair of nearby layers. The entire growth of the source is retained. Three different comparisons are given for Fisher length, endpoint entropy and a single ordinary site. All claims about the enlarging layers and mixed laws here are paper proofs.

## 1. The actual probability and geometry

Use [E §§1, 8](ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md#L9) at `34af929792`, [stopped rows §5](StoppedRoughRowsAndDivergenceOfTheSignedWilsonScore4D.md#L123) at `2c1824f3e6` and [the pressure calculation](SaturationAndTheNormalizedPressureOfTheWilsonElectricMagneticSources4D.md#L152) at `519f92f6c3`. The reference is probability Haar on each positive link of the periodic $N^4$ lattice. A plaquette has log weight $2\beta\operatorname{Re}U_p$ in quaternions. Link radii count the periodic sup distance of the positive **base** to $z$. Put $a=\lfloor 3R/5\rfloor,\ b=\lfloor4R/5\rfloor$, $M=\lfloor R/2\rfloor+1,\ d=M^4$. For $(k,l)=(1,2),(2,3)$ use $h=(1,k,l)$ and
$$
 E_h(v)=8\operatorname{Im}U_{01}(v)\cdot\operatorname{Im}
  [U_0(v)U_{kl}(v+\hat0)U_0(v)^{-1}-U_{kl}(v)],\quad
 \psi_h=E_h-\mathsf W E_h(0),\quad
 S=\epsilon\frac{32 R}{c_h}\sum_{v\in z+[0,M-1]^4}\psi_h(v).
$$
$\mathsf W$ denotes ordinary Wilson probability on the torus. Each $\epsilon=\pm1$ gets its own maximizer $y_*$ of $z_1(y)=\nu_y(e^S)$ for the ordinary filling $\nu_y$ through radius $b$ at exterior $y$. The difference of crossing log weights $D_y=B_y-B_{y_*}$ reads only the last interior layer and the given exterior values. Define
$$
 \nu_t=\frac{e^{(1-t)S+tD_y}}{\nu_{y_*}e^{(1-t)S+tD_y}}\,\nu_{y_*},
 \quad A=D_y-S,\quad X_t=A-\nu_t A,\qquad 0\le t\le1 .                      \tag{1}
$$
Thus $\nu_0$ is the tilted anchor and $\nu_1$ the ordinary filling at $y$. The projected log density derivative on any fixed set $C$ of contact links is $E_t[X_t\mid C]$. All constants independent of the field, including the original centering, cancel here. The source and boundary contributions remain in the same conditional expectation.

Fix $c_h>0$, physical $\delta>0$ as in E, $4\mid N,\ N>8R+8$, $R=\lfloor\delta/(16a_m)\rfloor$ and
$\beta=c_1\log R+(51c_1/121)\log\log R+O_\delta(1)$ with $c_1=11/(6\pi^2)$. All asymptotics are for sufficiently late cutoffs, uniform over all placements, both signs, exteriors and $t$. For fixed finite tuples fix the labels and separation first. At a common late onset $a_m d_\infty\ge\delta/3$ separates the balls by more than $4R+4$ lattice units between centers. Other core sources are external to each such ball.

For a fixed integer spacing $D$ chosen below, let $C_0$ consist of all links at radius $a$, and $C_j$, $j\ge1$, of the two layers at radii $a-jD,a+jD$. Use $0\le j\le L_R=\lfloor R/(32D)\rfloor$. There are $256r^3+64r$ links in a layer of radius $r\ge1$. Throughout, $|C_j|\le 640 R^3$. All the layers lie strictly between the source and the boundary. Each plaquette's link bases have pairwise sup distances at most one.

**Screening.** For $j<L_R$, write $H=C_{j+1}$. Given $H$ the region strictly between its two layers has a single common conditional kernel for (1), independent of the two remaining regions. This follows by factoring the finite product of the face weights and normalizing. All terms of $A$ are on the far sides. The same statement holds on the ordinary periodic lattice for $\psi_h(z)$, and remains true with any positive weights on the far sides. For events $B$ and functions $f$ in that open strip,
$$
 E_t[X_t f\,1_B\mid H]=E_t[X_t\mid H]\,E_t[f\,1_B\mid H].                  \tag{2}
$$
The pairs $C_j$ are not nested sigma fields. It is (2) that allows the changes of layer. A pin in the open strip or a charge restriction reading the patch is a different experiment.

## 2. A joint radius curve and the change from periodic to held probabilities

Source pin `dcaf26369a585f69e7b0b1bffbb3d2d9c3734797` under `LEAN/aperanton/Aperanton/`. For link $i=(x,\sigma 0)$ let $u_1,\ldots,u_6$ be the six paths between its endpoints in the common spin frame of `TheWilsonActionAroundALinkWithSmallStapleRadius4D.lean` lines 156–183, 294–347. Its true bare row parameter is $A_i=\beta\sum u_l$. The six terms are the six detours around the incident plaquettes. Their sum is independent of the current link. Put $\rho_i=\|\sum u_l\|$, $B_i=\{\rho_i\le s\}$. All $B_i$ for rows in $C_j$ lie in the open strip in (2) when $D>2$.

Here is the deterministic bound for $0\le s$ and $\rho_i\le s$ on sides at least five. The sum of full deficits $2-2\operatorname{Re}U_p$ on the distinct local patch satisfies
$$
 \mathcal Q_{\rm patch}\ge g(s):=\frac{1089}{50}-2s-\frac{26}{25}s^2.        \tag{3}
$$
To see the coefficient use `AnOctahedralEnergyBoundForTheSixWilsonStaples4D.lean`, `rim_pair`, `floor_sum`, `edges`, `rows` (lines 228–297) and `row_le` (543–549). Denote by $Z$ the sum of squares of the six sums over four adjacent octahedron vertices. The paired inner product sum is $2\rho_i^2-Z/2$. Set $k=(19/12)(152/465)$. The shell alone costs at least
$$
 24\left(2\frac{19}{12}-\frac54-\frac{19}{12}\frac{437}{465}\right)
 -\frac{12}{45}-\frac6{25}-2k\rho_i^2+(k/2-1/6)Z .
$$
The constant is above $9.78$, $2k<1.04$ and $k/2-1/6>0$. Add $12-2\rho_i$ from the central faces. The same frame acts at all four neighboring paths of each vertex, as required by `frame_shift`. The transfer to actual faces uses `TheLocalPlaquetteCostOfACollapsingWilsonStar4D.face_comparison`, lines 296–301, `TheDistinctPlaquettesAroundTheSixWilsonStaples4D.eval_patch` at 244, and `patch_to_box` at 242 in the action module. The patch is within the cube of base offsets $[-2,2]^4$, so a contained-face cube of radius four covers it. No parity restriction on the central link is used. In particular $g(1/4)=21.215$ and $g(1/10)=21.5696$.

The ordinary periodic estimate from `TheFullWilsonDeficitInABoxByFourChessboardEstimates4D.full_box_moment` (491ff) assumes sides divisible by sixteen. For the new comparison at fixed boundaries one must use a different argument. On the lifted **free** patch use the refilling proof of the stopped rows paper lines 136–146, starting at half side $8$ instead of one and replacing its lower energy by $g(s)$. In detail, for fixed $0<\xi<g(s)$, if no interior replacement saves $g(s)-\xi/2$, the contained energies $a_l$ at half sides $8^l$, $l\ge1$, obey
$$
 0<\xi/2\le v_l=a_l-g(s)+\xi/2
 \le C\min\{a_{l+1}-a_l,(a_{l+1}-a_l)^{4/5}\}.
$$
This is `exists_filling_of_box` of root 2911 applied with $k=3l$. First $v_l$ grows geometrically, then $v_{l+1}/C^5\ge(v_l/C^5)^{5/4}$, impossible for arbitrarily many levels since $a_l\le1944\cdot4096^l$. Hence a fixed radius suffices, uniformly over the outer links. Product caps of chord $\xi/(96m')$ on the $m'$ free links about a minimizer lose at most another $\xi/2$ in energy by six incidences per link and telescoping four factors. Their Haar probability is bounded below by a fixed positive constant. Use a spacing $D$ exceeding twice this fixed patch radius plus eight, and take the onset large enough for lifts and buffers. This is a fixed large constant, with no numerical onset claimed.

All factors modifying the ordinary density are constant on this patch at fixed complement. Integrating its normalized estimate again gives
$$
 \Pr_t(B_i\mid H)\le C_\xi e^{-(g(s)-\xi)\beta}=q,\qquad
 \sum_{i\in C_j}\Pr_t(B_i\mid H)\le\eta=640 R^3 q .                         \tag{4}
$$
It holds at **every** value of the buffering layers for the canonical positive-kernel version. No bound at every contact prefix was used. The full periodic moment and this refilling argument are separate routes. Only the latter supplies (4) at held boundaries. At $\xi=1/100$, write $\alpha=(g(s)-\xi)c_1$. Then
$$
 \eta=O_\delta(R^{3-\alpha}(\log R)^{-51\alpha/121}),\quad
 \alpha(1/10)>4.0048,\qquad \alpha(1/4)>3.9389 .
$$
For these strict lower bounds one may insert $\pi<3.141593$. A one-plaquette application of root 2927, `su2_rough_chance_le`, has exponent $\delta_{\rm face}/4$ and does not supply (4). A conditional mean under a new prefix cannot be replaced by the same bound without ensuring the free patch.

## 3. Row by row on the true mixed law

Fix $t,j$ and order $C_j$ deterministically. Use the probability $\nu_t$ itself for each prefix. For row $i$ write $E_-$ for expectation at the preceding observed prefix. At the full latent environment excluding the row the bare kernel is
$$
 k_i(q')=\frac{\exp(2 A_i\cdot q')}{\int_{S^3}\exp(2 A_i\cdot u)\,du},
 \qquad p_i(q')=E_- k_i(q') .
$$
Here $q'$ is the fresh link and integration is probability Haar. The current link is absent from $X_t,B_i$ and the fixed prefix. This uses the mutual placement of source, boundary and contact. Consequently the following quantities use the **full predictive denominator**, without renormalizing the retained subdensity:
$$
 L_i(q')=\frac{E_-[X_t1_{B_i^c}k_i(q')]}{p_i(q')}-E_-[X_t1_{B_i^c}],
 \qquad
 T_i(q')=\frac{E_-[X_t1_{B_i}k_i(q')]}{p_i(q')}-E_-[X_t1_{B_i}].             \tag{5}
$$
The numerator in $L_i$ can equivalently be centered against $k_i-p_i$. The $X_t$ in both terms uses the **global** center at $t$. Replacing it by a prefix-centered variable requires an extra term, since $E_-[1_{B_i^c}(k_i-p_i)]$ need not vanish. The two formulas apply at every finite cutoff by normalized Bayes integration. Define
$$
 D_j(t)^2=\sum_i E_t\int p_i(q') L_i(q')^2\,dq',\qquad
 U_j(t)=\|E_t[X_t\mid C_j]\|_{2,t}.
$$
Writing the identical energy with $T_i$ as $V_j(t)^2$, the following is a bound on the **actual omitted signed contribution**:
$$
 |U_j(t)-D_j(t)|\le V_j(t)\le\sqrt\eta\, U_{j+1}(t).                        \tag{6}
$$
Indeed the increments in (5) have prefix mean zero and sum in each row to the martingale increment of $X_t$. For each row separately, by (2), conditioning $X_t1_{B_i}$ at either prefix is equivalent to conditioning $E_t[X_t\mid H]1_{B_i}$ there. The squared norm of the difference of these two orthogonal projections is at most $E_t[(E_t[X_t\mid H])^2 1_{B_i}]$. Sum over rows and apply (4) given $H$. The triangle inequality for the direct sum proves (6). There is no comparison of the tilted prefix with an ordinary prefix and no assumption that repeated rows or different stars are independent.

Write $\mathcal L_j=\int_0^1 U_j(t)\,dt$ and $\mathcal D_j=\int_0^1 D_j(t)\,dt$. Then
$$
 \mathcal L_0\le\sum_{j=0}^{k-1}\eta^{j/2}\mathcal D_j+
       \eta^{k/2}\,C_{h,\delta} R^2\log R .                                \tag{7}
$$
The last term uses the full-length estimate in [the pressure paper §6](SaturationAndTheNormalizedPressureOfTheWilsonElectricMagneticSources4D.md#L174), independent of which projection ends the iteration. Explicitly $\Psi(t)=\log \nu_*(e^{(1-t)S+tD_y})$ with $\nu_*=\nu_{y_*}$, so $\Psi''=\operatorname{Var}_t A$. Its $(1-t)$-weighted integral is $O_{h,\delta}(d\log R)$ by the full endpoint entropy. Cauchy up to $1-1/\lambda$, $\lambda=32R/c_h$, then Cauchy using $\int\Psi''\le\operatorname{osc}A\le C\lambda d$ on the last interval gives the stated length. The residual in (7) tends to zero with **four** layers of estimates at $s=1/10$ or **five** at $s=1/4$. This works with true derivatives and no subdivision count. If full pointwise oscillation $O(R^5)$ is used instead, ten and eleven levels respectively give a vanishing terminal term, uniformly in time.

For example it would suffice that the finite sum in (7) is at most $\pi-\kappa$ for fixed $\kappa>0$ at every required ordinary exterior apart from the allowed exponentially rare set. The normalized square-root contact densities on the unit sphere then have endpoint angle at most $(\pi-\kappa+o(1))/2$. Their squared affinity gives the required fixed partition fraction. The inequality on the clean sum is an open Wilson estimate. In particular the four or five terms in (7) are **not** proved bounded by removing the last term.

## 4. Endpoint entropy with one common event per layer

Let $P_j,Q_j$ be the marginals on $C_j$ of $\nu_0,\nu_1$ respectively. Set $G_j=\bigcap_{i\in C_j}B_i^c$. In this section use $P_j^g,Q_j^g$ for the contact marginals of those two laws after conditioning on $G_j$, and $p,q_g$ for their respective prior probabilities of $G_j$. Both probabilities are at least $1-\eta$, even conditionally on $H$. The following estimate holds for either endpoint order, with the same order throughout:
$$
 D(P_j\Vert Q_j)\le p D(P_j^g\Vert Q_j^g)
            +\frac{\eta^2}{1-\eta}+\eta\,D(P_{j+1}\Vert Q_{j+1}).           \tag{8}
$$
To prove this use the nonnegative entropy integrand $\Phi(a,b)=a\log(a/b)-a+b$, with the limiting convention at zero. Integrate over the same reference measure for each pair. Split the input using the **same strip kernel** at $H$ for both endpoints. By log-sum, forgetting the flag costs no increase. Its good part gives $pD(P_j^g\Vert Q_j^g)+\Phi(p,q_g)$ with $\Phi(p,q_g)\le(p-q_g)^2/q_g$. Before forgetting $H$, the bad part has integrand $\Phi(dP_{j+1},dQ_{j+1})$ multiplied by $\Pr(G_j^c\mid H)\le\eta$. This proves (8). Positive densities ensure common support including after the identical event restriction. There is no factor charging one marginal's conditional law to the other marginal's exceptional prefix.

Four applications at $s=1/10$ or five at $s=1/4$ leave $o(1)$ in the tilted-first direction by (9) of the pressure paper, data processing and $\eta^k O(d\log R)=o(1)$. The reverse direction has the elementary bound $\operatorname{osc}A=O(R^5)$, so five or six suffice there. In particular (8) is an alternative with no angle constraint, at the price of estimating the clean entropies. At $j=0$ the exact normalized quantity is
$$
 r_y=\frac{z_1(y)}{z_1(y_*)}=\int T f_y\,d\mu
 \ge \left(\int\sqrt{T f_y}\,d\mu\right)^2
 \ge e^{-D(P_0\Vert Q_0)},\qquad
 \mu=\nu_*^{C_0},\quad T=\frac{dP_0}{d\mu},\quad f_y=\frac{dQ_0}{d\mu}.
$$
The product identity follows by screening under the ordinary law at $C_0$. These are the uncut marginals. The analogous product using the two conditional laws on $G_0$ need not equal this partition ratio.

There is a further simplification for the partition alone. If $z_1(y)$ is measured by the ordinary interior kernel at a common layer, the two factors are positive. One can lower bound by a single retained contribution. Inequality (8) instead controls the full projected KL, which is stronger than a one-sided positive fraction.

**Change of rows on $G_j$.** Given all other links, a row $i$ under this joint restriction must use the bare kernel multiplied by $\prod_{l\ne i}1_{B_l^c}(q')$, divided by its integral. The row's own indicator is constant at this conditioning. At most 18 other factors depend on the proposed link, by six faces and three other links per face. The normalized kernel is only needed at environments of positive retained marginal density. Thus the KL term in (8) cannot be estimated by plugging an unmodified bare row into both conditional laws. Formula (5) avoids this alteration.

### A denominator that can be checked at each retained environment

For $0<s\le1/4$, the extra row normalizer in the preceding paragraph is at least
$
 s^3\exp(-96\beta s^2).                                                     \tag{9}
$$
Indeed the varied link occurs in just one detour of each affected other star on these sides. Distinct positive links share at most one elementary face, since parallel edges on such a face fix its plane and displacement, and perpendicular edges fix its corner and signs. Each forbidden set therefore has the form $\|v+O q'\|\le s$ for fixed $v\in\mathbb R^4$ and a real orthogonal map $O$ (multiplications and possible inversion). If nonempty it lies within angle $\arcsin s$ of $-O^{-1}v/\|v\|$ by the tangent cone from zero to a radius-$s$ ball meeting the sphere, or by minimizing $(1+\|v\|^2-s^2)/(2\|v\|)$. Its normalized area is at most $2(\arcsin s)^3/(3\pi)$. Use $\arcsin s\le4s/\sqrt{15}$. A chord cap $4s$ about the mode of the bare row has area at least $8(4s)^3/(3\pi^3)$ by the spherical lower bound. Subtracting eighteen forbidden areas leaves more than $s^3$. On the remainder the density relative to Haar is at least $\exp(-\|A_i\|(4s)^2)$ by bounding the bare partition by its maximum, and $\|A_i\|\le6\beta$. This proves (9) whenever all factors independent of the proposal allow the row. Its cost at fixed $s$ need not be bounded independently of $\beta$.

For a smaller exclusion, $s\le1/(100\sqrt\beta)$ with $\beta\ge1$, one has the stronger uniform bound $1/2$. On a cap of chord $(6\beta)^{-1/2}$ the unnormalized density is at least $e^{-1}$ times its maximum. Thus the normalized density everywhere is at most $e(6\beta)^{3/2}3\pi^3/8$. Multiply by the above bound on the total forbidden area to get a loss below $1/2$. For (4) one may keep the fixed $1/10$ patch in this case, by inclusion. This smaller exclusion leaves weaker control of the bare concentration at the edge of the retained domain. Different holes can give infinite KL at fixed paired environments even when each normalizer is positive.

## 5. Exponential precision for the ordinary site

Now use only $\mathsf W$ and set $X=\psi_h(z)$ with $|X|\le32$. Let $m_j=E[X\mid C_j]$, $m_j^g=E[X\mid C_j,G_j]$, $a_0=K R^{-5}$ and $\phi(v)=(|v|-a_0)_+$. No mean is changed on retention. Conditional Jensen first splitting the flag then revealing $H$ on the bad branch gives
$$
 W_j:=E\phi(m_j)\le E[1_{G_j}\phi(m_j^g)]+\eta W_{j+1}.                     \tag{10}
$$
In detail, on the bad branch, conditional on $H$, the joint readings $(C_j,1_{G_j})$ do not change the mean of $X$ by (2). Thus the term is at most $E[1_{G_j^c}\phi(m_{j+1})]\le\eta W_{j+1}$. On null fibers use an arbitrary version multiplied by zero mass. One can bound every good term against its **own true retained law**, without transferring the hidden flag through an unrelated cut.

For either fixed threshold $1/10$ or $1/4$ we have $\eta\le R^{-9/10}$ eventually. Given a fixed $\gamma>0$, take $k_R=\lceil 2\gamma R/\log R\rceil\le L_R$ eventually. If on the first $k_R$ layers
$$
 \sum_{j<k_R}\eta^j E[1_{G_j}\phi(m_j^g)]\le C_{h,\delta}e^{-\gamma R},       \tag{11}
$$
then $W_0\le C_{h,\delta}e^{-\gamma R}+32e^{-1.8\gamma R}$. The conditional site at radius $R$ is the conditional expectation of $m_0$ there by screening. Convexity and Markov therefore give
$$
 \mathsf W(|K_R\psi_h|>(K+1)R^{-5})
 \le R^5(C_{h,\delta}e^{-\gamma R}+32 e^{-1.8\gamma R}).
$$
This is exponentially small with any strictly smaller positive exponent. The price for the unfinished clean terms has no factor $k_R$ if each is bounded by $C_{h,\delta}e^{-\gamma R}$, since their weights sum to at most $(1-\eta)^{-1}$. Conversely (11) has not been obtained from the ordinary polynomial moment. In particular a polynomial chance of meeting one bad shell was never charged as an allowable exterior exception.

## 6. Physical accounting

If (7) gives a fixed angle margin or (8) gives a fixed endpoint KL price $K_t$, use the resulting fixed bound $r_y\ge e^{-K_t}$ at each sign's own anchor off ordinary $y$-mass $p=C_{h,\delta}e^{-\gamma R}$. A union over the signs followed by deletion where the conditional union chance given the radius-$R$ exterior exceeds $1/2$ costs at most $4p$. On its complement $K_R e^S\ge e^{-(K_t+\log 2)}\sup K_{2R+1}e^S$. Combine with the exceptional event from (10)–(11). Constants $K,K_t,\gamma$ must precede choice of physical $\delta$, with the prefactor and onset allowed to depend on the fixed tuple and $\delta$. For that tuple take a common union, preserve the one joint denominator $\mathsf W e^{\sum_i S_i}$ and use [E lines 287–295](ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md#L287) for the signed radius average. No pointwise tilted interpolation hypothesis follows from a test of the endpoint.

The estimates proved here are the deterministic cost, the buffered fixed-patch probability and control of the actual bad terms with the displayed residuals. The terms left are the signed clean predictions (5) or clean relative entropies in (8), and the ordinary clean excess (11). A clean lower radius alone supplies none of those three inputs. No physical gap conclusion follows.
