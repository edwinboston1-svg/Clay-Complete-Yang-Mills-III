# Wilson prediction at two radii and the cost of a rough corridor

**III · 27 December 2026 · Continuation of Exterior and Prediction (126)**

## Result and scope

I get a reduction of the fixed positive rate question to two estimates with **no preceding score in either integrand**. The first is ordinary prediction at just the initial exterior. The second uses the accumulated predictable entropy under the original noisy law. For one origin the first estimate is strikingly strong. The scaled ordinary exterior prediction has to be **bounded by a fixed constant outside an exponentially small set of exteriors**. A mere exponential moment of that prediction gives a different test. I prove necessity and sufficiency for existence of a positive rate, with explicit losses. At a prescribed rate I give a different test retaining the exact signed integral.

These reductions do not prove that the required two estimates hold. I give a preselected mixture on the actual exteriors, quantify exactly how much signed conditional excess would survive common deletion, and show a geometric failure of the finite-region proof even for a clean coarse corridor at a common threshold. The geometric example does not prove large signed response.

The reference for the recursion is [III at e279dd82](https://github.com/edwinboston1-svg/III/commit/e279dd826972761d3b98d7454c897f6d9e013e50), especially the [recursion page](https://github.com/edwinboston1-svg/III/blob/e279dd826972761d3b98d7454c897f6d9e013e50/DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md) §§11.7–9 and [import list](https://github.com/edwinboston1-svg/III/blob/e279dd826972761d3b98d7454c897f6d9e013e50/LEAN/aperanton/Aperanton.lean). WQ916, Projected Wilson Comparisons (43)–(60), Mirror and Signed Scores (91)–(109) and Exterior and Prediction (114)–(150) are paper references. I use the **restricted** one-origin integral of (109), (120), (126). I track the difference from a normalized conditional test below.

## 1. The laws and the fixed-rate question

On the periodic four-torus use positive links, probability Haar on unit quaternions, and
$$
 D_p=2-\operatorname{ReTr}U_p=|1-U_p|^2,\qquad P(dU)=Z^{-1}e^{-\beta\sum_pD_p}\,dU .
$$
Count one increasing orientation. With $a_m=\ell/(2^mM_1)$, $R=\lfloor\delta/(16a_m)\rfloor$, $N=2^{1+K(m)+m}M_1$, $K(m)\ge m$, root 471's schedule with the convergent remainder gives
$\beta=c_1\log R+(51/121)c_1\log\log R+O_\delta(1)$.
Choose the two $c_h>0$, rates, bases and cutoff before the number $n$, ordered heads and $0<\delta\le r_*$. Onsets and ordinary loss prefactors may depend on this latter data. The result is uniform in placements at $a_m d_\infty(z_i,z_j)\ge\delta/3$. Use one event per placement for every sign and all uses of that experiment. Fixed finite intersections over the two head choices at each position are allowed.

For $h=(1,k,l)=112,123$ set
$$
\begin{aligned}
 E_h(x)&=8\operatorname{Im}U_{01}(x)\cdot\operatorname{Im}
 [U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)],\\
 \psi_h&=E_h-P E_h(0),\qquad u_i=\epsilon_i32R/c_{h_i},\\
 Y_i&=z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4,\quad d=|Y_i|,\\
 X&=d\sum_i u_i\psi_{h_i}(z_i),\qquad
 S=\sum_i u_i\sum_{x\in Y_i}\psi_{h_i}(x).
\end{aligned} \tag{151}
$$
No change of centering occurs. In the joint case $P^o=P$, $b=\log P e^S$. At one origin, $W$ consists of link bases outside the closed radius $2R+1$ ball, $P^o=Q_W$ its normalized Wilson conditional and $b=\log\sup_{W'} Q_{W'}e^S$. Write $\xi$ for the ordinary exterior law. Let $P_W$ denote the held law including the channel, with marginal on the variables being tested understood. The optional exact layer $Y$ at radius $2R+1$ is used in selecting an event or disintegrating an integral only. Given $Y$, the inside conditional $P^Y$ is independent of $W$ since no face spans two base layers in distance. Its $b$ stays unchanged.

Read **all** bases at radii $b_j=2R+1-j$, $1\le j\le R$, completing layers from outside in. Take $s_f=\lceil\beta^2R^{12}\rceil$ bits per link coordinate. First take $s=\lceil\beta^2 R^8\rceil$ per coordinate on the layer interface of links in faces meeting the strict interior, in contiguous link blocks cycling coordinates. Keep the same gauge forest, long closures, short squares and remaining closures in order, including all nonforest evidence. The forest has zero charge by fresh vertex rotations at the unobserved endpoints. Equivalently charge the entire contiguous interface. There are $600R^4+168R^3-72R^2-5R$ nonforest blocks per box by summing $20h^3+18h^2-4h+1$ at $h=2b_j-1$. This is the $s$ choice of (59), with about $2400 n\beta^2R^{12}$ charged scalar readings and about $3840n\beta^2R^{16}$ actual readings. No shortening is needed here.

At any prefix $h$ use
$$
\begin{aligned}
 L_h&=\prod_{(e,a,\eta)\in h}(1+\eta U_{e,a}/2)/2,\qquad
 \nu_{t,h}f=\frac{P^o[L_h e^{tS}f]}{P^o[L_h e^{tS}]},\\
 m(h)&=\nu_{0,h}X,\qquad Z_t(h)=P^o[L_h e^{tS}]/P^o L_h.
\end{aligned}\tag{152}
$$
A continuation $v$ has probability $P^o[L_hL_v e^{tS}]/P^o[L_h e^{tS}]$. Its ratio to ordinary is $Z_t(hv)/Z_t(h)$. This retains all earlier readings and the simultaneous source for every $t$. The bit plus probabilities are $p=1/2+\nu_{0,h}g/4$, $q=1/2+\nu_{1,h}g/4$ for the queried coordinate $g$. Let $r$ denote the realized bit likelihood ratio $q/p$ or $(1-q)/(1-p)$, and $k=D_{\rm KL}(p\Vert q)$ in nats. Write $w=(R-j+1)/R$ on charged bits and zero otherwise. Define
$$
\begin{aligned}
 a&=b-\log Z_1(\varnothing),\qquad M=m(\varnothing)+\sum w\Delta m,\\
 L&=a-\sum w\log r,\qquad H=a+\sum w k,\qquad U=M+L.
\end{aligned}\tag{153}
$$
Here $a=0$ jointly and $a\ge0$ at every actual $W$. The latter sign need not hold at $P^Y$. Use $H$ for predictable entropy, never for a terminal density below. For a restart use its true $m(h)$ and $Z_1(h)$, retaining the past separately. The likelihood part can always be restarted with zero new initial slack by taking $b_{\rm in}=\log Z_1(h)$.

Passing at $(\lambda,\gamma)$ means that on one common event $G$ with ordinary loss $\le C_{n,h,\delta}e^{-\gamma R}$ the restricted integral of $e^{\lambda U}$ is at most $D^n$ jointly or at most $D_0$ under **every** $P_W$ locally. Write $G$ on the word in the joint case and allow $(Y,\text{word})$ locally. The signs share the ordinary law. No normalization by a possibly tiny $P_W(G)$ enters this definition.

## 2. What an exterior mixture really tests

Take any preselected exterior prior $\pi$, and its record mixture $\bar P=\int P_W\,d\pi(W)$ on the variables that decide the deletion. Let $P_0=\int P_W\,d\xi(W)$. All scores below use the **actual** $W$ in (152). The identity obtained by inserting $\bar P$ between the two densities is
$$
 \int D(P_W\Vert P_0)d\pi
 = D(\bar P\Vert P_0)+I_\pi(W;\text{record}). \tag{154}
$$
The mutual information is the integral of $D(P_W\Vert\bar P)$. For word-only selection use the word marginal throughout. If $Y$ is used, the density is precisely $D_W(Y)=dQ_W^Y/dP^Y_{\rm marg}$ and its mixture $D_\pi(Y)$, by the preceding conditional independence. Integrating $Y$ back out gives the word density by conditional expectation. Never use a word-only divergence to bound deletion that can see $Y$.

Writing $\epsilon=P_0(G^c)$ or any upper bound in $(0,1)$, binary projection gives $\bar P(G^c)\le u(d,\epsilon)$ for $d=D(\bar P\Vert P_0)$. Indeed if the deleted mass exceeds $\epsilon$, its binary divergence against $\epsilon$ is at most $d$, by log-sum and monotonicity in the second argument. Binary divergence increases from zero to $\log(1/\epsilon)$ on $[\epsilon,1]$ as a function of the first argument. Use its upper inverse, saturated at one. If a bad event has probability $q_*$ under the **labeled** mixture, its surviving mass is at least $(q_*-u)_+$. Thus if $U^W\ge t$ on that event, the exterior supremum of the restricted integral is at least $e^{\lambda t}(q_*-u)_+$. Labels can enter this last score comparison since deletion uses only the projected record.

Here is a specific choice requiring no control of individual exterior-to-record densities. For a sign and either head define the exterior deterministic prediction
$$
 B_\epsilon(W)=Q_W X_\epsilon+a_\epsilon(W)
                  + E_{P_W}\sum_i w_i k_{i,\epsilon}^W .
 \tag{155}
$$
This is exactly the conditional signed mean of $U_\epsilon^W$. The suffix likelihood normalizers enter every $k_i$. The conditional expectation of the weighted site increments is zero. Select $A=\{W:B_\epsilon(W)\ge t\}$ before observing the record and $\pi=\xi(\cdot\mid A)$ if $p_A=\xi(A)>0$. The **actual projected** mixture has density
$$
 \frac{d\bar P}{dP_0}=\frac{\Pr_\xi(A\mid\text{record})}{p_A},
 \quad D(\bar P\Vert P_0)
 =\log(1/p_A)+ E_{\bar P}\log\Pr_\xi(A\mid\text{record})\le\log(1/p_A).
 \tag{156}
$$
Moreover $\bar P(G^c)\le\epsilon/p_A$. This last estimate is stronger here than using the entropy upper bound alone. It is a property of this selected mixture. It gives no such cap for its components.

For $g_W=P_W(G)$ and $\bar g=\int g_W d\pi$, put $C_R=\sup_{W,h,\epsilon}|U^W_\epsilon(h)|$, polynomial in $R$ by (151)–(153), for example $C_c n^2R^9$ by block endpoints. Then
$$
\begin{aligned}
 \sup_W P_W[1_G e^{\lambda U^W_\epsilon}]
 &\ge \bar g\exp\left\{\frac{\lambda}{\bar g}
    \left(\int B_\epsilon\,d\pi-C_R(1-\bar g)\right)\right\},\\
 \int P_W[1_G e^{\lambda U^W_\epsilon}]d\pi
 &=\bar g\int P_W[e^{\lambda U^W_\epsilon}\mid G]\,
                           \frac{g_W d\pi}{\bar g}.
\end{aligned} \tag{157}
$$
These follow by Jensen on the surviving labeled law, for $\bar g>0$. Components with zero surviving probability have zero weight. For a conditional supremum over positive surviving masses omit the factor $\bar g$ on the first right side. The reverse transfer from a restricted upper bound would cost $1/g_W$ individually. No lower bound on all $g_W$ follows. If one redefines the sampling law by conditioning, a log partition changes by $\log\Pr_t(G\mid h)-\log\Pr_0(G\mid h)$ with future channel randomness included and a likelihood ratio needs the incoming shift subtracted too. Selection here does not do that.

For $p_A\ge e^{-\gamma' R}$, $\gamma'<\gamma$, the mean cost of deletion is at most $C_R C e^{-(\gamma-\gamma')R}$. A passing local bound forces $t\le\log D_0/\lambda+o(1)$ on every such upper tail. Equivalently one can condition directly at $W$. Except on an exterior set of mass $\le R^{12}\epsilon$ one has $1-g_W\le R^{-12}$, which in (157) with a point mass gives the same bound for $B_\epsilon(W)$. The same $g_W$ works for the opposite sign. Consequently for almost all exteriors at this precision,
$$
 |Q_W X|\ \le\ \lambda^{-1}\log D_0+o(1),\qquad
 E_{P_W}(H_++H_-)\le 2\lambda^{-1}\log D_0+o(1). \tag{158}
$$
The first inequality follows by choosing the sign of $Q_W X$ and the second by adding, since both slacks and both entropies are nonnegative. The first even holds with the chosen sign's $E_{P_W}H$ added on its left. In particular $|Q_W\psi_h(z)|$ must be at most $(c_h/(2R^5))(\lambda^{-1}\log D_0+o(1))$, because $32Rd\ge2R^5$. A divergent excess on exterior sets of mass $e^{-o(R)}$ would settle the local question negatively. I do not have such an excess for the two sources.

There is also a useful bound on the **maximizing** mixture in (120) without any global cap on a held exterior. For any normalized $\bar P$, $\bar P\{\log(d\bar P/dP_0)>v\}\le (D(\bar P\Vert P_0)+1/e)/v$ by $x\log x\ge-1/e$. In contrast, (156) gives the hard bound $\log(1/p_A)$ for the indicated preselection. There is no reason the two priors agree. The surface distinction in (136) is consistent with (154) at $\pi=\xi$, where the projected mixture divergence is exactly zero.

## 3. Two tests without a preceding score

Write $\mathcal W_R$ for all bases off the union of the closed radius $2R+1$ balls. Define $T_R=P[X_R\mid\mathcal W_R]$. Subscripts indicate the radius used for the normalization in (151). Conditionals are explicit finite-volume kernels. In particular $T_R$ is a sum of separate single-box terms, measurable just on the first exterior collars. In a one-box problem $T_R=Q_W X_R$.

Here are the two inputs. All unknown positive constants are uniform in the same order as in §1.

* **Initial prediction.** For the joint bound choose an exterior event $A_R$ of ordinary loss $\le C e^{-\gamma_s R}$,
  and require $P[1_{A_R}\exp(\theta |T_R|)]\le D_s^n$ for all signs. Locally require instead $|T_R|\le C_s$ on $A_R$ with that ordinary loss.
* **Predictable entropy.** On a common record event $G_e$ of ordinary loss $\le C e^{-\gamma_e R}$,
  $E[1_{G_e}\exp(\eta H)]\le D_e^n$ jointly, or $\sup_W E_{P_W}[1_{G_e}\exp(\eta H^W)]\le D_e$ locally, for all signs. $H$ includes the actual initial slack. Only the binary predictions in (152) occur in its sum.

For existence of some fixed positive rate, these two inputs are **necessary and sufficient**, in their respective problems. No trial version of a positive site moment is assumed in the second. One can even replace $k$ by $(p-q)^2$ after changing constants, since $2(p-q)^2\le k\le(16/3)(p-q)^2$ by the entropy second derivative and $\log x\le x-1$. The second input is an exponential estimate for an observable known just before each charged bit. There is no optimization over record tilts in it. Both inputs remain open.

### 3.1 The likelihood calculation and necessity

For $0<u<1$, $t>0$ put
$$
 c_u=u(1-u)3^{-u},\qquad d_t=t(1+t)3^t .
$$
Under either actual start, or conditionally for future increments at a restart,
$$
 E e^{-uL+c_u H}\le1,\qquad E e^{tL-d_t H}\le1 . \tag{159}
$$
Indeed $r\in[1/3,3]$, $E_i r=1$, $E_i(r-1-\log r)=k$ given the actual past. For $v=uw$ compare $1+v(x-1)-x^v$ to $x-1-\log x$ via the second derivative ratio $v(1-v)x^v\ge w c_u$. Both functions and first derivatives vanish at one. For $v=tw$ use $x^{-v}-1+v(x-1)$ with ratio $v(1+v)x^{-v}\le w d_t$. Thus $E_i r^{uw}\le e^{-c_u w k}$, $E_i r^{-tw}\le e^{d_t w k}$. Multiply conditionally through every bit. The initial factors are at most one because $a\ge0$. For an arbitrary given initial $a$ keep the factors $e^{(c_u-u)a}$ and $e^{(t-d_t)a}$ respectively. These formulae also cover arbitrarily unlikely parents, with the actual law at that parent.

Use signs $\epsilon,-\epsilon$ at the same ordinary histories. Write $L_*=(L_++L_-)/2$ and $H_*=(H_++H_-)/2$ in this paragraph. Since $M_-=-M_+$ exactly, $L_*=(U_++U_-)/2$. Cauchy gives $E1_G e^{\lambda L_*}\le D^n$ and $E e^{-uL_*+c_u H_*}\le1$. Hölder with weight $u/(\lambda+u)$ on the former gives
$$
 E1_G \exp\left(\frac{\lambda c_u}{2(\lambda+u)}H_\epsilon\right)
 \le D^{nu/(\lambda+u)} . \tag{160}
$$
Use $D_0$ instead of $D^n$ at every $W$. The inequality $H_\epsilon\le2H_*$ used here is for actual starts. This is the necessity of the second input with the original deletion. It uses the two opposite full sources without identifying their tilted laws. It works for either head and their simultaneous signed tuples. No symmetry interchanging 112 and 123 is needed.

Local initial prediction follows from (158). For joint necessity, at $\theta=\lambda/(1+\lambda)$ Hölder applied to $e^{\lambda U}$ and $e^{-L}$ gives
$E1_G e^{\theta|M|}\le2D^{n/(1+\lambda)}$
using sign reversal and $Ee^{-L}\le1$. Let $h_1^s$ be the first interface endpoint. The site score $M$ is a martingale transform and $E[M\mid h_1^s]=m(h_1^s)$ since the entire first interval has weight one. This statement would require a correction if the first layer were shortened link by link.

We will use the following elementary transfer twice. For $|V|\le C_n R^9$ with restricted moment of $e^{\theta|V|}$, condition on any data. Keep the conditional histories where the failure probability is at most $R^{-12}$. Ordinary loss increases by at most a factor $R^{12}$. There
$$
 e^{\theta|E[V\mid\mathcal A]|}
 \le e^{\theta C_n R^{-3}}\left(1+ E[1_G e^{\theta|V|}\mid\mathcal A]\right)
$$
by Jensen applied to $V1_G$. First use $h_1^s$, excluding irregular readings as specified below. Next condition this result on $\mathcal W_R$. Uniformly for all such exteriors
$$
 \left|E[m(h_1^s)\mid\mathcal W_R]-T_R\right|\le C_c n+o(1).
 \tag{161}
$$
In fact, the mean computed with that exterior averages to $T_R$ under its own word law, and differs from the global prediction by at most $C_c n$ on every regular first endpoint by §3.2. Irregularity has exponentially small probability uniformly. This proves joint initial prediction at $\theta$ with a new fixed base and ordinary loss $O_{n,h,\delta}(R^{24}e^{-\gamma R})$ plus negligible terms. It avoids inferring the outer conditional mean of a smaller experiment from the martingale property in a larger filtration.

### 3.2 Endpoint estimates used here

For completeness the following supplies the needed uniform comparison. At a link with $s'$ full rounds let $z$ be twice the empirical sign means. Call the word regular if its distance to the unit sphere is at most $1/256$. Irregularity costs at most $8e^{-c s'}$ uniformly by the bounded independent bit tails conditional on the link. The per-round negative log likelihood on the unit ball has gradient $(v_i-z_i)/(4-v_i^2)$ with Hessian between $1/9$ and $1$ by the two denominators. At a closest unit vector the gradient is at most $1/768$. The spherical minimizer lies within $18/768$ of that point by strong convexity, and its radial gradient has magnitude less than $1/32$. Taylor on chords gives lower and upper rises $|v-v_*|^2/32$ and $|v-v_*|^2$. Haar cap integration gives a bounded exponential moment of $c s'|v-v_*|^2$ under the direct likelihood normalized against Haar. The claim persists under a log tilt of Lipschitz constant $12\beta$ for $s'\gg(1+\beta)^2$, by absorbing the linear term and lower bounding the mass at radius $1/\sqrt{s'}$.

For the product reference $\pi$ on one interface this gives
$$
 \log\pi e^{t(F-\pi F)}\le t^2 v(F),\qquad
 v(F)=C\sum_e {\rm Lip}_e(F)^2/s'. \tag{162}
$$
For one variable symmetrize with an independent copy. Even moments of the difference are bounded by $C j!(C{\rm Lip}^2/s')^j$ and $(2j)!\ge(j!)^2$. Expose independent variables in sequence, applying this estimate to each conditional mean difference. Other likelihoods and Wilson weights on the complement give a tilt $e^V/\pi e^V$ with each chord constant of $V$ at most $12\beta$, since all other readings miss these links. For this tilt entropy is at most $4v(V)$ by the secant from one to two of the centered log moment. Thus means change from reference by at most $4\sqrt{v(V)v(F)}$ by the entropy inequality. A log mean exponential of $F$ differs from $\pi F$ by at most $2(v(V)+v(F))$ by Jensen and Cauchy on numerator and denominator.

Given the interface, the conditional mean $F$ of any sum of separate bounded interior insertions of range at most $C T$ per box has separate constants $C\beta T$ by comparing normalized face weights. This remains true with bound $C\beta T$ for a single joint insertion of total range $C T$. The conditional log partition of the simultaneous source has separate constants $24\beta$. Strict interiors separate by the definition of the interface. All observations so far are outside or on it. Thus at $s$,
$$
 v(V),v(\log Z_{\rm inside})\le C n R^{-5},\qquad
 v(F)\le C n T^2 R^{-5}. \tag{163}
$$
For $X$ take $T=C_c R^5$ per box. Comparing both exteriors to the same reference proves (161). At $s_f$ multiply the proxies by $R^{-4}$ up to rounding. These estimates concern **completed interface endpoints**, not arbitrary partial words.

### 3.3 Sufficiency by conditional integration at a smaller radius

Fix $0<\rho<1/2$, for example $1/3$. Use the initial prediction input at $\delta'=\rho\delta$ at the **same** lattice spacing and volume. With $r=\lfloor\rho\delta/(16a_m)\rfloor$ one has $2r+1<R+1$ eventually. Thus all the actual observations, $Y$ and $W$ are outside the smaller interiors. Let
$$
 J_0=P[X_R\mid\mathcal W_r]
   =\frac{R d_R}{r d_r} T_r,\qquad
 \frac{R d_R}{r d_r}=\rho^{-5}(1+O_\rho(1/R)).
 \tag{164}
$$
Only the site normalization changes. The tilt never changes to $S_r$. For all ordinary posteriors in (152), conditioning first on $\mathcal W_r$ replaces $X_R$ by $J_0$ exactly. This also holds at held starts since $W$ is already outside. Select a fixed $K_\rho>\rho^{-5}$. Clip $J_0$ to $[-T,T]$, obtaining $J_1$. Use $T=K_\rho C_s$ locally and $T=C'R$ jointly, where $C'$ is chosen so $\theta C'/K_\rho>\rho\gamma_s$. Then
$$
 P(J_1\ne J_0)\le C_{n,h,\delta}e^{-\rho\gamma_s R},\qquad
 P e^{(\theta/K_\rho)|J_1|}\le D_s^n+e^{(\theta/K_\rho)T}P(A_r^c).
$$
For the second bound the displayed extra term can be large. **Use the smaller parameter**
$$
 \theta_1=\min\{\theta/K_\rho,\rho\gamma_s/(2C')\}
 \quad\Longrightarrow\quad P e^{\theta_1 |J_1|}\le D_s^n+o(1)
 \quad\text{jointly}. \tag{165}
$$
The clipped insertion is supported on the smaller first exterior collars by the range-one Wilson specification. It is an analysis device. Even $A_r$ need not be local since it is not inserted. This is why clipping the value rather than using a far-dependent indicator matters.

Use the true joint ordinary tree, or the ordinary tree starting with $Y$ locally. At all its prefixes, failure of
$E[1_{\{J_1\ne J_0\}}\mid\text{prefix}]\le R^{-20}$
has total ordinary probability at most $R^{20}P(J_1\ne J_0)$ by stopping the conditional-probability martingale. On the remaining paths each conditional mean changes by $O_{n,c}(R^{-15})$. This pays even the $O(nR^4)$ block endpoints. One can instead stop at $e^{-a' R}$ with loss $O(e^{-(\rho\gamma_s-a')R})$ for any $0<a'<\rho\gamma_s$.

For the clipped insertion let $D_j$ be its conditional mean at completion minus that at the early endpoint in layer $j$. On a regular early word, the interior conditional function of the interface has range $\le2T$. Other data in that layer miss the strict inside. By conditional Jensen for the later posterior, (162) on the early reference for $V+tF$ and the bound on the centering shift,
$$
 \log E[e^{tD_j}\mid h_j^s]\le C nR^{-5}(1+t^2 T^2).
$$
Put zero in this auxiliary sum at irregular entrances. Iterate the estimate and its negative with weights $w_j$. Optimizing the resulting Gaussian bound gives, except at cost $2e^{-A R}$ for any fixed $A>0$,
$$
 \left|\sum_j w_j D_j\right|\le C_A \sqrt n\,T R^{-3/2}
 \tag{166}
$$
eventually, plus the original irregularity loss when undoing the modification. Thus for the real joint process and for the $Y$ process the early site score differs by $o(1)$ from the average of the **completed clipped predictions** off the stated ordinary losses. This uses summation by parts with $w_1=1$. The completed average has exponential bound (165) by conditional Jensen and averaging jointly, and absolute bound $T$ locally.

For the actual local starts compare the original site score at $W$ and $Y$ directly. All of the first layer telescopes with the start through its early endpoint. Compare every later early interval by its two endpoints using the first interface, now with $s_f$ repetitions. Its interior conditional includes all later data and its Lipschitz constants are still $C_c\beta R^5$ by the face comparison. Thus (163) costs $O_c(1)$ once and $O_c(R^{-4})$ each on at most $2R$ later comparisons. This yields one common event on which
$$
 \sup_W |M^W|\le K_\rho C_s+C_c+o(1) . \tag{167}
$$
In this step one can define the event by the bound on the $Y$ score and regularity. No sampled exterior is put into the deletion rule. We did not condition a global rare event under an arbitrary $W$.

Finally (159) and Hölder with weights $\eta/(d_t+\eta)$ and $d_t/(d_t+\eta)$ transfer the predictable input to
$$
 E1_{G_e}e^{\lambda_e L}\le (D_e^n)^{d_t/(d_t+\eta)},\qquad
 \lambda_e=\frac{t\eta}{d_t+\eta}.
 \tag{168}
$$
Use $D_e$ for the local version. Intersect the events. Locally (167) proves passing at $\lambda_e$. Jointly use Hölder with (165)–(166), at rate $\lambda_*=\theta_1\lambda_e/(\theta_1+\lambda_e)$. One may take $t=1$, $d_t=6$ and $u=1/2$, $c_u=1/(4\sqrt3)$ in the converse. The available deletion exponent is every $\gamma_*<\min(\rho\gamma_s,\gamma_e)$, taking $A$ sufficiently large. This proves the equivalence for some positive rate. In particular it would be incorrect to report the original numerical rate after these Hölder steps.

For a **prescribed** local $\lambda$ there is an exact option. Keep initial prediction as above. In the second input use the causal law on words with transition $p_i(x)r_i(x)^{-\lambda w_i}/g_i$, $g_i=\sum_x p_i(x)r_i(x)^{-\lambda w_i}$. Use the very same conditional law of $Y$ given the full word as under $P_W$ if needed for selection. Require
$$
 \sup_W\widehat E_W[1_{G_e}\exp(\lambda a+\sum_i\log g_i)]\le D_e .
 \tag{169}
$$
Noncharged bits have $g_i=1$ and retain their original predictive transitions. The density product proves equality with the restricted moment of $L$ at $\lambda$. The predictable price satisfies $\lambda w_i k_i\le\log g_i\le d_\lambda w_i k_i$. By (167) this is necessary and sufficient together with initial prediction for the same moment rate with the stated deletion losses. It is a change of sampling law, not a bound on that law by any fixed global density cap. For the joint problem at prescribed rate keep the full signed test of §4.

In particular local passing implies joint passing at the same moment rate. At the first endpoint compare the joint posterior to the product of the separate local ones by (163), paying $O_c(n)$ in site means. The later $2R$ endpoints cost $O_c(n R^{-4})$ each using the completed first interfaces. The log comparisons cost $O(nR^{-5})$ and $O(nR^{-9})$ respectively. The joint initial log normalizer is at most the sum of the local suprema by conditioning on the exterior of the disjoint balls. Hence the joint score is at most the sum of the separate scores plus $C_c n$ on common regular data. Integrate their restricted product conditionally on that exterior, where the interiors and channels actually factor. Intersect the local events, adding their ordinary losses. The equality of the comparison functions given all interfaces uses the fact that every later observed base belongs to one of these interiors. No product approximation of the ordinary marginal was made.

## 4. Paying the actual preceding argument in (126)

Use $T_B(z)=e^z$ for $z\le\log B$ and $B(1+z-\log B)$ thereafter. Write $B_B(z,v)=T_B(z+v)-T_B(z)-T'_B(z)v$. Set the cap $B=e^{\kappa R}$. Jointly use $D_\pi=1$. Locally use the ordinary law of $(Y,\text{word})$, the exact $D_\pi(Y)$ of §2, and the score under $P^Y$ with the original $b$. The physical score uses $W$. Equations (161)–(163) and the argument for (167) compare the two **whole** scores by $C_c$ on regular first readings, including the log part. This step requires no initial-prediction hypothesis. In particular the sign of the analysis start slack is immaterial.

At the actual charged parent put $z=\log D_\pi+\lambda U_{\rm prev}$, with an optional common shift throughout. For the current raw link use its ordinary and tilted marginals $\mu,\mu_1$ under (152), and
$$
\begin{aligned}
 f(g)&=w(\nu_{0,h,g}X-m(h)),\\
 l(g)&=\log\frac{d\mu_1}{d\mu}(g)=\log\nu_{0,h,g}e^S-\log Z_1(h),\\
 F&=f-wl,\qquad
 \Delta=\sigma F-w(\log\sigma e^l-\sigma l).
\end{aligned} \tag{170}
$$
Here $\sigma$ is the ordinary link posterior after the charged word and $\Delta$ its true score increment. The inner and outer likelihood normalizers follow by dividing the integrated direct word likelihood against $\mu_1$ by its integral against $\mu$. The common-path derivative for a fresh trial rotation is
$$
 \partial F=w\left(\operatorname{Cov}_{0,h,g}(X,T_g)
 -\int_0^1\operatorname{Cov}_{t,h,g}(S,T_g)\,dt\right),
 \quad |T_g|\le12\beta ,
$$
from differentiating the six action faces in the normalized measures. Current evidence is fresh and the core misses the link. This formula keeps both signed heads and all mixed contributions. The exact local raw price is
$$
 \mathcal R_B(z)=\int[T_B(z+\lambda F)-T_B(z)]d\mu
 =\lambda T'_B(z)wD(\mu\Vert\mu_1)+\int B_B(z,\lambda F)d\mu .
 \tag{171}
$$
In particular the weight depends on the **whole preceding score**. Using $\lambda\Delta$ and the word law instead gives a smaller nonnegative price by conditional Jensen and (170). The word prices telescope even when there are uncharged bits between blocks. Denote the terminal word price by $\mathcal T_B=E_0 T_B(\log D_\pi+\lambda U)$ and the initial tangent plus the sum of expected (171) by $\mathcal P_B$.

### 4.1 A direct transfer for the two-radius test

The initial prediction hypothesis alone gives, uniformly in the prior, with $\kappa<\rho\gamma_s$,
$$
 0\le\mathcal P_B-\mathcal T_B
 \le C_{\lambda,c} n R^4\,\frac{\beta^2(1+T)^2}{s}\mathcal T_B+o(1).
 \tag{172}
$$
Here $T=C'R$ jointly and $T=O(1)$ locally as in §3.3. Thus the relative coefficient is $O(n R^{-2})$ jointly, $O(R^{-4})$ locally. The absolute error is uniform for each fixed tuple. This estimate does not use a successful terminal moment as a premise.

To prove it, use the exponential stopping option after (165) with $0<a'<\rho\gamma_s-\kappa$. On failed parents pay the cap times a polynomial, summed over the polynomial number of blocks. Indeed the score and log density are polynomially bounded, the latter by comparing $O(R^3)$ crossing faces at $4\beta$ per face and paying normalization twice, then mixing. On retained parents replacing the site insertion at the parent **and all trial values of the current link** costs $O_{n,c}(R^5 e^{48\beta-a'R})$. The smaller conditional site and its clipping event depend only on the smaller collars. The density of the fresh link given all other variables is between $e^{-24\beta}$ and $e^{24\beta}$ by its six faces, and the marginal satisfies the same bounds. Bayes therefore gives the uniform factor $e^{48\beta}$ for conditioning the other variables on its value. Inserting the smaller conditional prediction before this comparison is legitimate also at the trial, by (164).

Thus the actual signed function $\lambda F$ at this parent is within $\delta_R=C_{n,c,\lambda}R^5e^{48\beta-a'R}$ of a function with separate chord constant $C_{\lambda}\beta(1+T)$ from the normalized face comparison. The approximation changes no argument $z$. For a regular charged word use (162) for one link, now including its ordinary prior. The centered exponential moment of the approximation is at most $\exp(C_\lambda\beta^2(1+T)^2/s)$ at parameter one. The centered log-likelihood correction in (170) is at most $C\beta^2/s$ since $l$ has chord constant $24\beta$. Hence
$$
 1\le E_\sigma e^{\lambda F-\lambda\Delta}
 \le\exp\{C_\lambda\beta^2(1+T)^2/s+2\delta_R\}.
$$
The map $v\mapsto T_B(\log v)$ is concave, and $T_B(x+c)\le e^c T_B(x)$ for $c\ge0$. Therefore the conditional **upper** price is at most this factor times $T_B(z+\lambda\Delta)$. Its lower bound is $T_B(z+\lambda\Delta)$ by convexity in the log argument and (170). Irregularity costs $O(e^{-cs})$ times a polynomial and the cap. Integrate over words to restore $\mu$. Each expected child tangent is at most the terminal expected tangent by the score submartingale and convexity. Summing proves (172), absorbing the exponentially small relative coefficient into the displayed one eventually. This pays the combined drift and nonlinear price without ever bounding $T'_B(z)$ by its ordinary unweighted mean or squaring two separate forces.

### 4.2 Exact optimization within one signed integral

There is a sharper diagnostic if the moment parameter must be kept. For fixed $z,f,\mu$ and $\alpha=\lambda w>0$ consider the functional
$$
 \mathcal J(r)=\int T_B(z+\lambda f-\alpha\log r)\,d\mu,\qquad \mu r=1,\quad r>0.
$$
No likelihood is changed in the experiment. Its unique comparison minimum is given by
$$
 r_*(g)=\min\{B/k_*,(e^{z+\lambda f(g)}/k_*)^{1/(1+\alpha)}\},
 \qquad\mu r_*=1 . \tag{173}
$$
Indeed the integral decreases continuously and strictly from infinity to zero as $k_*$ runs from zero to infinity. At $v_*=z+\lambda f-\alpha\log r_*$ one has $T'_B(v_*)=k_*r_*$. For the true $r=e^l$ put $u=\log(r/r_*)$. Subtracting at $v_*$ and using $\int r_*(e^u-1)d\mu=0$ gives
$$
 \mathcal J(r)-\mathcal J(r_*)
 =\int B_B(v_*,-\alpha u)d\mu
   +\alpha k_*\int r_*(e^u-1-u)d\mu .
 \tag{174}
$$
Both terms are nonnegative, with equality only at the stated density almost everywhere. Also $\mathcal J(r_*)\ge T_B(z)$ by Jensen. This gives an exact nonnegative split of (171) into the unavoidable minimum and a mismatch computed against the **same** signed site profile. Without clipping the comparison is proportional to $e^{\lambda f/(1+\alpha)}$ and the price ratio is $\int r_*^{1+\alpha}r^{-\alpha}d\mu$. Replacing $r$ by this comparison in the actual transition would erase the entire mismatch. Formula (174) does not allow it.

### 4.3 Cap, selection and the linear budget

Suppose the restricted moment passes at $\gamma_*$. For any $\kappa<\gamma_*$ the terminal tangent is bounded by the restricted moment, times $e^{C_c\lambda}$ in the local comparison, plus $O(\mathrm{poly}(R)e^{-(\gamma_*-\kappa)R})$ and the irregularity price. On the good event integrate $D_\pi$ against the actual analysis law and use the uniform comparison to the held scores. Off it use the **tangent** and the polynomial ceiling for $\log D_\pi$. This costs no exterior density factor on the deleted event. Combining with (172) proves (126) from the two inputs for every $\kappa<\min(\rho\gamma_s,\gamma_e)$ with intervening strict slack. The bases may be increased by a fixed factor.

Conversely a bounded local tangent for all mixtures gives a single event. Maximize over priors on the compact exterior collar, using continuity and strictly positive densities at fixed finite size. With $A=e^{\lambda U^Y}$ the directional derivative toward $\delta_W$ at the maximizing density $D_*$ gives
$$
 E_0[D_W A\min(1,B/(D_* A))]\le E_0\min(D_*A,B)\le D_0 .
$$
This follows by differentiating the concave function used after (172). The common event $D_*A<B$ has global ordinary loss at most $D_0/B$ and restricted integral at most $D_0$ at every exterior before the regular first-layer comparison. Intersect the events for the signs. This uses a maximization different from the diagnostic preselection of §2.

For the joint variational value at cap $B'=e^{\kappa'R}$, $\kappa'<\kappa$, take any density $0\le h\le B'$, $E_0 h=1$. If $\mathcal P_B\le D^n$, eventually $B'D^n\le B$. The identity
$T_{B'}(v-n\log D)=D^{-n}T_{B'D^n}(v)$
and the supporting bound $h(1+v-\log h)\le T_{B'}(v)$ give
$$
 E_0 h(\lambda U-\log h)\le n\log D . \tag{175}
$$
Use the entropy chain rule on **all** bits. The conditional signed drift on a charged bit for tilted plus probability $p'$ is
$$
 w\left[k+\left(
 \frac{\operatorname{Cov}_{0,h_{\rm past}}(X,g)}{4p(1-p)}
 -\int_0^1\frac{\operatorname{Cov}_{t,h_{\rm past}}(S,g)}
                    {4p_t(1-p_t)}dt\right)(p'-p)\right] .
$$
This follows by binary regression and differentiating the logit with $p_t=1/2+\nu_{t,h_{\rm past}}g/4$. The entropy payment is $D(p'\Vert p)$ even at uncharged bits. Thus (175) is precisely (59). Conversely a variational bound at $B$ gives a restricted bound by taking $h=\min(B,e^{\lambda U}/z)$ normalized to mean one. Then $\log z\le E h(\lambda U-\log h)$ and the saturated set has mass at most $1/B$. All converse reductions in §3 can start there. A target strict deletion exponent must be below the cap exponent used to supply it. Fixed $n$ and uniformity before choosing $n$ have distinct roles in absorbing $D^n$.

### 4.4 Linear costs at the actual optimizer

The unshifted tangent budget in (126) is exponential in $n$. A linear statement at the optimizing normalization is stronger than just summing its unshifted upper bounds. Here is that statement under the preceding sufficient inputs or at the unconditional rate in §7.2. Use the joint cap $B'$ from (175), $Z=\lambda U$, $h_*=\min(B',e^{Z-c})$, $E_0 h_*=1$. It maximizes (175) by the pointwise concave tangent and normalization. Put $\Phi=E_0h_*(Z-\log h_*)$. Since $E_0 Z\ge0$ by the positive predictive drift, $0\le\Phi\le n\log D$. The shift satisfies
$$
 -2\|Z\|_\infty/B'\le c\le\Phi,\qquad
 E_0 T_{B'}(Z-c)=1+\Phi-c .
$$
Indeed $|c|\le\|Z\|_\infty$ by normalization, $E_0\log h_*\le0$, and $E_0(Z-c-\log B')_+\le2\|Z\|_\infty/B'$ by the saturated mass bound. The upper estimate and identity use the maximizing scalar in the tangent formula. The raw transfer (172) holds with $-c$ added at **every** argument, since it uses the same increments and only a polynomial absolute bound on the arguments for the exceptional part. Consequently
$$
 \sum_i E_0\mathcal R_{i,B'}(\lambda U_{i-1}-c)
 \le 1+n\log D+o(1).
$$
The initial tangent has simply been dropped. The positive price contains the true combined nonlinear response and entropy of (171). This is an $O(n)$ bound at the actual normalizing shift, conditional at fixed rate and unconditional at (182).

The slope at a parent is generally different from $E_0[h_*\mid\text{parent}]$. To price the latter weighting on the original bits, use a strictly smaller moment parameter $0<a_0<\lambda$ with optimizer $h_{a_0}$ at the same cap. By testing it in (175) and using nonnegativity of the value at $a_0$,
$$
 E_{h_{a_0}} U\le\frac{n\log D}{\lambda-a_0},\qquad
 D(h_{a_0}P_0\Vert P_0)\le\frac{a_0 n\log D}{\lambda-a_0}.
$$
The second bound pays all bit transitions. Given the second input of §3 with $\kappa'<\gamma_e$, apply the entropy inequality to $\eta H1_{G_e}$ and bound the complement using the actual cap and polynomial cost ceiling. This yields
$$
 E_{h_{a_0}} H\le
 \eta^{-1}\left(\frac{a_0 n\log D}{\lambda-a_0}+\log(1+D_e^n)\right)+o(1).
$$
The conditional signed response paired with the changed predictive probabilities is $E_{h_{a_0}}(U-H)$ jointly by the bit identity at (175). Its absolute value after summation is bounded by the larger of the last two expectation bounds since $E_{h_{a_0}}U\ge0$. This does not control the sum of absolute responses and uses no likelihood cap on any held kernel. At the vanishing rate these formulas retain their displayed inverse-rate factors. The distinct weightings cannot be identified merely by using the same terminal cap.

## 5. Prior-weighted deletion without an exterior net

Here is a second characterization of the local test. It gives actual overlap estimates, including the cost of letting the event inspect the auxiliary layer. Put $x=h$ for word-only selection or $x=(Y,h)$ for (120), $r_W=dP_W/dP_0$ on precisely this space. Use $a_{W,\epsilon}(x)=r_W(x)e^{\lambda U_\epsilon^W(h)}$. Include the finite list of heads and signs among the indices $i=(W,\epsilon,h_{\rm head})$. Let $A_\pi=\int a_i d\pi(i)$.

For $0<\varepsilon<1$ the exact randomized deletion cost is
$$
\begin{aligned}
 \inf_{0\le g\le1,\ P_0g\ge1-\varepsilon}\ \sup_i P_0(g a_i)
 &=\sup_\pi\sup_{t\ge0}
       \{P_0\min(A_\pi,t)-t\varepsilon\}.
\end{aligned}\tag{176}
$$
For a single prior, discard the upper $\varepsilon$ fraction of $A_\pi$, splitting any threshold atom. This attains the right side at that quantile since $gA_\pi\ge\min(A_\pi,t)-t(1-g)$. For the interchange, admissible $g$ form a weak-star compact convex subset of the unit ball of $L^\infty(P_0)$, and each payoff is a continuous linear functional there. If no $g$ pays all tests at a given cost, finitely many constraints already fail by compactness. Separate their compact convex vector image from the closed orthant below that cost. The separating coefficients are nonnegative and can be normalized to a finite prior. Conversely any mixture is bounded by the supremum. This proves (176), including for a continuum of exteriors. The deterministic event $g\ge1/2$ costs at most twice the mass and twice the restricted integral. This rounding does not preserve a normalized conditional bound without paying the surviving denominator. For the randomized conditional test at candidate constant $C$, use the signed integrands $r_W(e^{\lambda U^W}-C)$ in (176) and ask for value at most zero, with positive surviving masses required for defined ratios. The same quantile argument leaves all negative cells and uses $t=0$ if the deletion budget need not be spent.

At fixed moment rate a particularly short equivalent test with strict deletion slack is
$$
 \sup_\pi P_0\min(A_\pi,e^{\kappa R})\le C . \tag{177}
$$
Necessity at $\kappa<\gamma$ follows by splitting over $G$. Conversely take $\varepsilon=C e^{-\kappa R}$. For $t$ below the cap the payoff in (176) is $\le C$, and for larger $t$ use $\min(A,t)\le(t/e^{\kappa R})\min(A,e^{\kappa R})$ to get a nonpositive payoff. The same estimate at $t=e^{\kappa R}$ with $(t^{-1}+A_\pi^{-1})^{-1}$ costs at most a factor two. That is an overlap of **unnormalized signed exponential weights** and the reference at height $t$. Replacing $A_\pi$ with $\int r_W d\pi$ loses the effect to be estimated. No net of exteriors occurs.

There is a quantitative obstruction test directly on the actual predictable response. For any preselected prior, let $q_s=\int P_W(H_\epsilon^W\ge s)d\pi$, and let $u_0$ bound its projected deleted mass by §2. With $\eta_0=\lambda c_u/[2(\lambda+u)]$ one has, for **every** candidate common event,
$$
 \sup_{W,\sigma\in\{\epsilon,-\epsilon\}}
 P_W[1_G e^{\lambda U_\sigma^W}]
 \ \ge\ \left[e^{\eta_0 s}(q_s-u_0)_+\right]^{(\lambda+u)/u}.
$$
Indeed (160) uses only the two sign integrals, so insert their supremum on the right there and average the left over this prior. This allows $H^W$ itself to depend on the label. For a prior from (156) take $u_0=\min(1,\varepsilon/p_A)$ or the smaller actual projected bound when known. For $s\to\infty$ a surviving mass $e^{-o(s)}$ suffices to rule out every fixed rate. The surviving mass must concern this predictable source distance or the actual signed integrand. The likelihood discrimination and roughness tests below do not prove it.

### 5.1 How far true record overlaps go

The following calculations quantify why unweighted overlap alone is expensive. For a prescribed good record region $T_0$ let
$$
 \mathcal C(T_0)=\int_{T_0}\sup_W r_W\,dP_0 .
$$
All constants below refer to one origin. At the genuine schedule I obtain
$$
\begin{array}{ll}
 \log\mathcal C(T_0)=\Theta(R^3)
 &\text{for a specified typical word region},\\
 \log\mathcal C(T_0)=\Theta(R^3\log\beta)
 &\text{if the record also includes }Y.
\end{array} \tag{178}
$$
The lower bounds hold for any region of ordinary probability at least $3/4$ eventually. For the second upper bound even the whole space suffices. For the first lower bound I use the first-layer test (132)–(136) of Exterior and Prediction, a paper input. It asserts a matched event depending on $W$ and the first original layer with joint probability $\ge1-e^{-cR^3}$ and reference probability $\le e^{-cR^3}$ per fixed exterior. On this event the matched mass with $r_W<e^{cR^3/2}$ is at most $e^{-cR^3/2}$ by integration. Mixture over $\xi$ restores $P_0$, giving the lower bound. It uses the high-face separated stencils, not a pinned measurement. Here is an independent derivation of the other three estimates.

**Exact outer layer.** For any free link without direct evidence, the Haar density given the rest has supremum $\le C(1+\beta)^{3/2}$ by a cap of radius $(1+12\beta)^{-1/2}$ about the maximizing vector in $\exp(v\cdot g)$, $|v|\le12\beta$. Conditional mixtures obey the same bound. Chain over the $O(R^3)$ links of $Y$, then integrate the common word kernel given $Y$. This bounds $\mathcal C$ by $\exp(CR^3\log(2+\beta))$ with Haar as dominating measure.

For the matching lower bound take $M\asymp R^3$ disjoint tangential 1-links of $Y$ on the low time face $x_0=-2R-1$, with transverse coordinates in $[-R,R]^3$ and even spacing. The $01$ plaquette one step farther out has the other three links in $W$. Denote the closing value by $t_e(W)$. The event
$$
 \mathcal A_W=\left\{\sum_e |Y_e-t_e(W)|^2\le K M/\beta\right\}
$$
has matched complement at most $\exp[-(K/48-C_*/6)M]$ by root 1690, $C_*=8+6\log50$. Take $K=48(C_*/6+2)$. Under $P_0$ these disjoint raw links are independent Haar by vertex rotations at separate endpoints. This independence holds for the **marginal** under the reference. For fixed $W$, exponential Markov in the other direction gives
$P_0(\mathcal A_W)\le(e^K C\beta^{-3/2})^M$
by the Haar polar integral of $e^{-\beta|g-1|^2}$. Therefore under the matched joint law
$$
 \Pr\{\log r_W<(3/2)M\log\beta-(K+\log C+1)M\}
 \le e^{-2M}+e^{-M}.
$$
This proves the lower bound and, using also $x\log x\ge-1/e$ and Jensen under a reference proportional to $\sup r_W$, gives mutual information of order $R^3\log\beta$ for this record. In bare variables the extra logarithm is of order $\log\log R$. The argument uses the actually allowed auxiliary layer, and cannot be used to lower bound information in words alone.

**Word upper bound.** Disintegrate instead through the whole first raw layer $B_1$ of radius $b=2R$. Given it, every reading in the experiment has a common kernel independent of $W$. All vertices on edges of $B_1$ are free of $W$ since their radii are at most $b+1$ and exterior bases have radius at least $b+2$. Thus the marginal of $B_1$ at every $W$ is invariant under all vertex gauges on its graph.

Take the eight disjoint tangential open grids at one coordinate $\pm b$, other coordinates from $-b+1$ to $b-1$, with $h=2b-1$ vertices per axis. In each take the axial spanning tree of a three-dimensional open cube. This leaves $m_h=3(h-1)h^2-h^3+1$ pivots. All but $O(R^2)$ other edges of $B_1$ can be added as pendant forest edges. High outward normals go to distinct terminal vertices. Low inward normals go to distinct interior vertices except where a second coordinate is at a low inner wall, costing $O(R^2)$ edges. Edges at intersections of sides and tangents leaving open grids also number $O(R^2)$. Keeping all high outward normals and just the low normals whose three tangential coordinates avoid $1-b$, the exact residual count after forest and pivots is $528b^2-296b+84$. Subtract $8(h^3-1)+4h^3+4(h-1)^3+8m_h$ from $4[(2b+1)^4-(2b-1)^4]$.

The marginal on this forest is product Haar by successive vertex gauges, even under the held law. On every remaining edge the conditional density bound above still holds given the forest and any previously exposed edges by integration. Hence the full first-layer density against product Haar is at most $(C\beta^{3/2})^{8m_h+O(R^2)}$. For each grid the $m_h$ pivot faces are distinct. In coordinates $1,2,3$ take all 1-links in the tree, all 2-links on the first 1-slice, and 3-links on the first 1- and 2-slices together. For a transverse edge off the first 1-slice take the $1\mu$ face immediately preceding it. For a remaining 3-link on the first 1-slice take the preceding $23$ face. Resolve the latter first by increasing coordinate 2, then the former by increasing coordinate 1. The other factors are known and the map of the pivot is Haar translation and possibly inversion. The resulting list of holonomies under product Haar is independent Haar. No axial change is made in the channel.

Put $m=8m_h$. On the raw region of summed pivot charges at most $4Km/\beta$, the Haar volume is $\le(e^{4K} C\beta^{-3/2})^m$. Multiplication by the density ceiling leaves $\exp(O(R^3+R^2\log\beta))$. Define $T_0$ by summed pivot charges at most $2Km/\beta$ using radial projections of twice empirical means on the **original first layer** at $s_f$. Uniformly given any hidden field, an error above $\sqrt{K/\beta}/20$ on any of the links costs $O(R^3)e^{-c s_f/\beta}$. Indeed each coordinate has bounded sign tails and radial projection at most doubles distance to a true unit vector. Minkowski and four-link telescoping give the two implications from raw threshold $K$ to observed $2K$, and observed $2K$ to raw $4K$, in the displayed units. Root 1690 gives $P_0(T_0^c)\le e^{-2m}+O(R^3)e^{-c s_f/\beta}$. For the contribution to $\mathcal C(T_0)$ from raw fields outside the enlarged region, integrate the common channel against the crude first-layer envelope times this uniform error, at most $\exp[O(R^3\log\beta)-c' s_f/\beta]$. This proves (178). It also bounds the word mutual information above by $O(R^3)$, using the reference proportional to the envelope on $T_0$ and $|\log r_W|\le C\beta R^3$ on the exceptional part averaged under the matched law.

### 5.2 What prior averaging can and cannot buy

Here is a quantitative use of (178). On regular first readings the uniform comparison of §4 makes $a_{W,\epsilon}$ comparable within $e^{C_c\lambda}$ to $r_W A$ for a common positive function $A$ for that sign and head. For the augmented record take $A=e^{\lambda U^Y}$, for words use any fixed held start as reference, increasing the constant. Finite sign and head lists can be separated by subadditivity of $\min(\cdot,t)$. The complements of regularity and $T_0$ cost $o(1)$ after multiplication by $t=e^{\kappa R}$. For $\bar r=\int r_Wd\pi$, the average of $m'$ independent prior draws has empirical density $r^{(m')}$. Cauchy and the variance identity give
$$
 E_{\rm draws}\int_{T_0}|r^{(m')}-\bar r|dP_0
 \le (m')^{-1/2}\int_{T_0}\sqrt{(\sup_W r_W)\bar r}\,dP_0
 \le\sqrt{\mathcal C(T_0)/m'} .
$$
First mix the proposed prior half and half with $\xi$, at cost at most a factor two in the original truncated test. The new density is at least $1/2$, so replacing $A$ by $\min(A,2t)$ is exact at the new population mixture. The empirical truncated test then differs in expectation by at most $2t\sqrt{\mathcal C(T_0)/m'}$, and undoing this clipping for the empirical test only increases it. Thus it suffices to bound every equal-weight prior with $m'\ge4t^2\mathcal C(T_0)$ draws, rounding up, for an additive error one before the fixed factors. This is an integration argument with no net. The sufficient size is exponential in surface order, or in surface times $\log\beta$ with $Y$.

There is an obstruction to inferring the same coverage from small labeled ensembles. At either matching scale $s_R=R^3$ or $R^3\log\beta$ above, all but $o(1)$ of the ordinary exteriors have a set $\{r_W\ge e^{c s_R}\}$ carrying $1-o(1)$ of their own law. This follows from the matched likelihood lower bounds and Markov. A prior on at most $e^{c s_R/2}$ such exteriors has almost all mass on the union of these sets of ordinary size $\le e^{-c s_R/2}$. Its total variation distance to the ordinary mixture tends to one. In fact any discrete approximation to the matched mixture using only these typical components needs logarithmic size $\Omega(s_R)$ for fixed small total variation. This obstructs a sampling argument based on typical components. It does **not** give a lower bound on the number of components required for every possible signed test. The average over $\xi$ itself has zero mixture entropy, and neither surface order proves a large signed excess for (177).

## 6. Independent geometry tests for finite-region exchange

The metric in §11.9 of the recursion page admits **all** fields. In §11.8 the bad set for held variables is defined by a different least-field test. The following are two distinct defects in a deduction from these metrics. Use the SU(2) operator norm, i.e. chord on unit quaternions. A common constant rescaling of chord just rescales the thresholds.

### 6.1 A clean coarse corridor with rough held fine cells

Use a group of $m$ steps with spatial factor $B=2^m$ fixed. Let $0<r_1<2$ be the common strict clean threshold. Use a large embedded region with two free cells $Q$ and $P$ on a time axis, distance $L$ apart. Hold the entire intervening region identically on the two sides. In the tree gauge the reference $U^0(V)$ has unit internal links and copies the corresponding coarse link on each positive crossing. For several levels use this same embedding successively. A fine face then has holonomy one unless it crosses both relevant block seams. At that corner it has precisely the coarse holonomy. This follows immediately by multiplying its four edges.

Choose $0<\delta_0\ll\min(r_1,2-r_1)$ and unit quaternions $v_\pm$ on the same meridian with chords $|1-v_\pm|=r_1\pm\delta_0$. At every second coarse site $j\hat0$ along the segment set the direction-2 link to $v_-$, with all others one. The coarse faces have chords $0$ or $r_1-\delta_0$ since no face contains two marked links. In the held fine cells copy the reference except that the corresponding outgoing 2-crossings take $v_+$ instead. At intermediate levels one may keep the reference. These are non-tree crossings. In particular the fine $12$ face at the corner of a marked block (last coordinates in directions 1 and 2) has chord $r_1+\delta_0$ whenever its adjacent block is held. There are no winding identifications. The fine rough places are separated by $2B$ or less along the line, so the logarithmic fine discount joins the corridor for sufficiently large coupling.

Take $\delta_0$ small enough that $|v_+-v_-|<\tau_0/2$, reducing it further for a norm on a fixed finite collection of links. At each held center whose one-neighborhood is entirely held, **any** least field with these prescribed values agrees there with the held assignment. Its distance from $U^0$ on that neighborhood is below the good threshold. Everywhere the coarse field is clean. Thus the only possible bad centers are next to the two free cells. To model the comparison of (B3), start with both cells free, then hold the far one at two different values close to the reference. Other nearby newly bad centers can only be within a bounded neighborhood of that cell. The count in (B3) is at most a fixed constant. All far conditions and common holdings can be taken in open sets of positive density in their free coordinates. The metric with old coarse discounts gives a gap $L-O(S+D_F+1)$, whereas the fine metric pays at most $O(B)$ for the trip. One can even use the original test with common initial holdings outside the two free cells. If common holdings are obtained by drawings, the definition of goodness at the **final** held strip still holds, and the all-held-state comparison must include that state.

This directly violates the padded covering hypothesis used for (144) in the preceding paper, for arbitrarily long strips. It does not contradict (B3) itself. At bare finite range a large strip can screen perfectly even with zero fine metric distance. The test uses fixed held variables in the prescribed product coordinates, without asserting that a given random repair produces these values frequently. The original normalized 192-path row has density $e^{2a A\cdot V}/Z_a(|A|^2)$ with $|A|\le1$ and $Z_a=\int e^{2a A\cdot v}dv$. Its density is at least $e^{-4a}$. Positivity persists under integration, and for a mixture of rows with the same bound. For a general kernel only the positivity required on the recursion page is used. No nearest-mean constraint is imposed on a held output.

A sufficient repair of this covering implication in a fully held strip is
$$
 r_{\rm fine}\ge r_{\rm coarse}+4\tau_{\rm link},
 \qquad \tau_{\rm link}=\text{the actual allowed per-link chord deviation}.
 \tag{179}
$$
Use the face identity above and four-link telescoping. Include every block meeting a face, and charge a halo of at least $3+\lceil D^*\log(\kappa_{\rm fine})/B\rceil$ coarse cells around the allowed bad centers, the protected set and the far set. A rough face away from those sets would have all its links within tolerance, a contradiction. For a nontrivial intermediate reference also add its maximal plaquette excess over the simple lift. Conversely in the single-meridian construction even a tolerance $\tau$ on one link can spend a chord gap of order $\tau$ for thresholds bounded away from two. For example on chords below one the derivative of chord with respect to angle is at least $\sqrt3/2$. Only the single corner link need be moved. The use of a neighborhood norm with a fixed number of entries costs at most a fixed factor.

This repair is expensive over depth. Along $q$ grouped steps the telescoped allowance in (179) is $4\sum_j\tau_{{\rm link},j}\le r_{\rm top}-r_{\rm bottom}$ if every step is to fit. A fixed positive tolerance cannot work indefinitely. Even the displayed $C'\kappa_j^{-2/5}$ contribution from a held cell itself in §11.9 would require order $q\beta^{-2/5}$ in this rule if $C'>0$ uniformly and $\kappa_j\le\beta$. For $q\asymp\log R$ this diverges as $(\log R)^{3/5}$. This prices the deterministic threshold repair. Allowing a stricter definition of a bad cell independently of the roughness threshold would also require controlling the new discounts in the **output** metric. Counting all almost-rough cells for free silently changes (b').

The [new root 2925](https://github.com/edwinboston1-svg/III/blob/e279dd826972761d3b98d7454c897f6d9e013e50/LEAN/aperanton/Aperanton/CleanFieldsInTheFibreOfABlockStepAtEveryOutsideAndTheirFrequency4D.lean) distinguishes cell energy from this link test. Its three-cell obstruction gives an energy above $e$ in at least one of three cells when the coarse deficit exceeds $88e$. The frequency conclusion needs the cleaned weight inequalities, movable non-tree links through the prescribed radius and a small weighted coarse-size sum. These do not impose the missing implication on arbitrary fixed strip values. Roots 2919–2924 concern cones, healing, fluxes, a cluster count, a sixteen-offset rule and the region read by a block. For example the healing assertion at 2920 has energy and noise assumptions. I found no implication there ruling out the strip. The sixteen-offset rule is not invoked as the 192-path rule.

### 6.2 Artificial off-region disagreements, with actual probability scales

Even if the strip implication were repaired there is a separate obstruction from the artificial boundary. For bare Wilson let $K=\lceil\beta^2\rceil$, $D=\lfloor D^*\log\beta\rfloor\ge2$, and $\phi$ count paid sup steps, with steps within a single $D$-ball around a rough base free. Fix $2K\le L\le N/20$, with the indicated boxes embedded. Write $E_L=\{\phi(0,B(0,L)^c)<K\}$. For a fixed chord threshold in $(0,2)$,
$$
 \exp(-C\beta L/D)\ \le P(E_L)\le\exp(-c\beta L/D)
 \tag{180}
$$
eventually, for the ordinary law. These bounds also hold up to constants for the probability of losing order $K$ of the floor by truncation when the true changed cell is placed as below.

For the lower bound prescribe bases on a time line at spacing $D$ from zero through the exit, with the last center at most $D$ from it. At each force a rough $12$ face by choosing its 2-link, which is distinct from every other test link and shares no action face with one. Given all remaining links, a cap making the face strictly rough has Haar mass at least a fixed $c_r>0$. Conditional probability is at least $c_r e^{-24\beta}$ by the six faces. The balls overlap, so the whole trip is free. Place a true difference in one link at $(L+5K)\hat0$. Impose additionally that the ball of radius $2K$ there, enlarged by $D+3$, has no rough bases. This event depends only on the complement of the chosen links and has probability $1-o(1)$ by a polynomial union of the single-face bounds from 1690. The last $K$ steps to the true change must be paid, also on periodic paths. This proves a loss of the entire floor at the same lower rate. The second configuration can be made by multiplying that link by a fixed nonidentity element. The metric is evaluated in the first one.

For the upper bound take an exiting walk with fewer than $K$ paid steps. Record the ordered discount balls used, shortcutting from first entrance to last departure of a repeated ball inside that ball. The resulting $m$ balls are distinct. Their total possible displacement is at most $2Dm$, so $m\ge L/(4D)$. If $k_0,\ldots,k_m$ are the numbers of paid steps in the intervening runs, their sum is at most $K$. The first center has distance at most $D+k_0$ from zero and each next center is within $2D+k_i$ of the preceding one. The number of lists with face labels is at most
$$
 2^{K+m+1}(C D^4)^m e^{4K}
$$
by weak compositions and $(1+k_i)^4\le e^{4k_i}$. Torus wrapping cannot increase the count. For fixed labels root 1690 gives $\exp[(C_*/6-\beta r_1^2/48)m]$ by distinctness. Since $K/m\le2D=O(\log\beta)$, all counting costs are absorbed, for example leaving $\exp(-\beta r_1^2 m/96)$ for each summand eventually. Sum the geometric series. For loss of a fixed fraction of the cap the same upper bound follows by inclusion in $E_L$.

At the proposed radius $2K$ the exponent has order $(\log R)^3/\log\log R$, much smaller than $\gamma R$. Even any fixed polynomial in $\beta$ used as radius cannot generally supply that deletion. The ordinary scale for such deletion is $L$ of order $R\log\beta/\beta$ with a sufficiently large constant, by (180). This exceeds the polynomial-in-coupling cell budget of Theorem B. A union over polynomially many prescribed origins adds $O(\log R)$ to the exponent. No union over a possibly much larger lattice has been taken.

For a direct record check at $L=2K$, lay the line along a tangential direction on the middle of the first high face of the actual readout, using the two other tangential directions for the forced plaquettes. Choose a strict chord margin below two. Project the original first-layer empirical means as in §5.1. The probability of any relevant link error above a fixed small margin is at most $O(K)e^{-c s_f}$, so the measured corridor alone still has probability at least $\exp[-O(\beta^3/\log\beta)]$. It survives any common exponential deletion. The distant clean barrier is a field event. One can include it jointly by the same argument. Intersecting with the fixed cut loses only the probability estimated in §7. This is a quantitative obstruction to discarding this geometry, **not** to a bounded signed score on that geometry.

Within a source-free, reading-free patch that misses the charge constraints the forcing lower bound is conditional for arbitrary incoming data and every simultaneous source. A clean barrier there also follows from the fixed-exterior estimate $\log E e^{(1-2^{-36})\beta S_4}\le C\beta^{1-\alpha}$ of (130) if every test center has its required $4\sqrt\beta$ clearance. Such space exists for a polynomial-sized patch at distance about $3R/4$ in a free belt. This does not assert (180) under a retained posterior. At integrated levels positivity alone gives deterministic counterexamples to **all-field** localization by the same corridor assignment. The retained estimate in root 1690 has coefficient $\beta/(48\cdot132825600^{k+2})$ at $k+2$ steps under its sharpness hypotheses. It cannot be used unchanged for the physical-depth upper tail.

### 6.3 The relative gauge with a larger certified range

The relative gauge construction survives a recheck and admits better constants. On $[0,l]^4$ suppose the fields agree off the inner links, including the tangential boundary, with all box chords at most $s$. A sufficient condition now is
$$
             18l^2s\le1. \tag{181}
$$
In vertical axial gauges from the common bottom call the transverse links at height $t$ $A_t,B_t$. The gauge uses the ordered transports $G_U,G_V$ from the bottom with action $g_x U_{xy}g_y^{-1}$. Thus $|A_t-B_t|\le2ts$ by successive faces. The top mismatch $h_x=G_U(l,x)G_V(l,x)^{-1}$ satisfies $A_l=h_x B_l h_y^{-1}$ at every top edge. It is one at the sides since the vertical transports there agree. Hence $|h_x-B_l h_y B_l^{-1}|\le2ls$ and $|1-h_x|\le2l^2s$ by walking to a side. Both lie strictly in the open hemisphere about one.

Correct the second gauge by $h_x^{t/l}$. The fractional power at any exponent in $[0,1]$ is nonexpanding in chord on this hemisphere. In polar coordinates its radial derivative is at most one and its spherical factor $\sin(a\theta)/\sin\theta\le1$. The shortest arc stays inside, so arc distance does not increase. Chord is increasing in arc distance up to $\pi$. By conjugation covariance the corrected transverse mismatch is at most
$$
 2ts + |h_x-B_t h_y B_t^{-1}|
 \le 2ts+2ls+2(l-t)s=4ls .
$$
The vertical mismatch is at most $\pi ls$ by the top length divided by $l$. Undo the first gauge simultaneously. The relative transformation is identity on bottom, sides and top. For chord $d\le4ls\le2/9$ angular length is at most $d/\sqrt{1-d^2/4}\le(41/40)d$. Thus simultaneous shortest arcs have speeds at most $4.1ls$. A face product has second derivative in ambient quaternions of norm at most the square of the sum of its four speeds by the product rule including both orders. Subtract the linear interpolation and integrate the one-dimensional zero-endpoint Green kernel of mass at most $1/8$. Throughout the path its chord is at most
$s+33.62l^2s^2\le3s$.
No crossing face outside changes. With a per-link slope bound $\kappa\eta$ on this path and gauge invariance of the error functional, $4l(l-1)^3$ inner links now cost at most $16.4\kappa\eta l^5s$.

If the invariant-frame derivative blocks of that error have bounds $\kappa\eta_2 e^{-a d}$ throughout the needed neighborhoods, the velocity estimate of (142)–(143) improves this to $C_a\kappa\eta_2 l^5s^2$. Indeed start a unit color perpendicular to the gradient at the base, parallel transport along ordered coordinate paths out to radius $d_0$ and cut to zero. The gradient rotation has norm twice its size. At shell $j<d_0$ the gauge velocity is at most $24(j+1)s$ by commuting the last edge past at most $4(j+1)$ letters at chord $3s$ and paying two for conjugation. The center edge itself has zero velocity. Sum the exponentially weighted shells of size $O((j+1)^3)$ and pay velocity two at the cut. Choose $d_0$ with $(1+d_0)^3 e^{-a(d_0-1)}\le s$ in the available clean region. This inference requires derivatives of the error relative to the same least energy used in the comparison.

### 6.4 Depth and travel

Use level index $j$ increasing toward the bare level $J=\log_2 R+O(1)$, $\kappa_J=\beta$. For each actual comparison let $l_j$ cover the difference, $s_j$ bound the endpoint chords and $w_j$ be the exterior cutoff width. If a single common extension preserves agreement off the inner links and (181) holds, the per-level error, divided by $\kappa_j$, is bounded by
$$
 e_j=16.4\,\eta_j l_j^5 s_j+\mathrm{cut}_j/\kappa_j
 \quad\text{or}\quad C_a\eta_{2,j} l_j^5s_j^2+\mathrm{cut}_j/\kappa_j .
$$
Here $\mathrm{cut}_j$ includes both replacement errors, including the reference-energy change if the exchange was proved only for the potential. Separate cutoffs without matching boundary values do not give this estimate. At the previous box $l=4(24(\lceil100\log(1/r)\rceil+2)+6\cdot10^{15}+26)$ and $r=10^{-48}$, $18l^2 r<1.04\cdot10^{-14}$, while $s=3.8\cdot10^{-14}$ and $10^{-13}$ fail by many orders. No rough entry criterion ensures the necessary endpoint chords.

If the diagonal fold is used instead, each single field needs the full $4(l_j+w_j+4)$ sweep. The diagonal swap is a permutation with translation, preserving the 192 ordered path multiplicities and the radial denominator. Each repair must share that symmetry. For the moving half the connector is $(+\hat0,-\hat1)$, and commuting an edge through it costs at most two faces. The crease square backtracks. The finite replay counts 12 zero, six one and six two-face edge comparisons. Changing links one at a time costs angular length $\le\pi s_j$ each, keeping chords $\le9s_j$. The two supports use at most $16(l_j+8)^4$ changes per step. Divide by two when resolving the two final copies by exchange. For **two** fields bounded by the same parameters the normalized estimate becomes
$$
 e_j=64\pi\eta_j s_j(l_j+8)^4(l_j+w_j+4)
          +(E_j+\mathrm{cut}_j)/\kappa_j ,
$$
where $E_j$ bounds each double-copy exchange error. This requires sides at least $100(l_j+w_j+4)$ and the actual clean collar, slope and symmetry on every step. If $E_j\le C\kappa_j^p(l_j+8)^8e^{-c w_j}$ is available, require
$c w_j\ge(p-1)\log\kappa_j+8\log(l_j+8)+\log(8C/\varepsilon_j)$
to pay $\varepsilon_j/8$. The corridor failures prevent using this estimate with ordinary width by default.

For local absorption check $e_j\le\varepsilon_j/2$ **at every required level** in addition to the descent inequality. For cumulative error with transfer multipliers $a_i$ in the order of propagation, pay $\sum_j e_j\prod_{i>j}a_i$ in normalized units, or use $\kappa_j e_j$ in unnormalized units. No transfer factors are supplied by these comparisons. At unit weights, fixed $l,s,\eta$ and $w_j\asymp\log\beta$ the fold allowances sum like $J\log\beta$ and the relative ones like $J$ before cutoffs. At unit weights a sufficient summable allocation down a residue chain is proportional to $(1+j)^{-2}$, adding $2\log(1+j)$ to the width numerator and requiring the corresponding decay of the slope budget. These are costs of proof bounds, not lower bounds on actual errors.

For any grouping size $m$ and fixed running increment $b_0>0$, a chain reaching the top must satisfy $\kappa_{J-qm}+q b_0\le\beta$, $q=\lfloor J/m\rfloor$. Thus $b_0\le m c_1\log 2$ asymptotically for nonnegative couplings. Equality leaves only $(51/121)c_1\log\log R+O_\delta(1)$ as an upper residual budget. The floor gain in the exponential is at least $2c b_0\kappa_j$ conditional on that increment. All residue chains and shorter initial steps require the same checks. The increment alone supplies no lower cold bound at the coarse end.

The separate repair probability uses $k_e=2a_j|A_e|$, with $A_e$ the normalized arithmetic mean of the 192 paths, and the actual row normalizer. For a conditionally independent list of at most $N'_j$ rows fixed by finer levels, the free noise price is bounded by $(2\sqrt2)^{N'_j}e^{-k_{\min,j}\varepsilon_{\rm noise}/4}$ from the Haar one-link ratio. To be within $g_j/2$, $g_j=e^{-\sigma\kappa_j}$, require $k_{\min,j}\varepsilon_{\rm noise}/4\ge\sigma\kappa_j+N'_j\log(2\sqrt2)+\log2$. The adaptive repair needs its own measurability and no-read checks. Root 2912 additionally uses $q_{\rm in}\le2g_j$, $\nu+\phi\le g_j$, and $10N_{0,j}^2g_j\le1$ in the stated cover, plus uniform resampling. The raw one-step work condition (148) still needs its comparison relative to the Wilson action, with the radial log factors and any repair probabilities retained. None of these costs is paid by an ordinary annular deletion. Even $O(J\kappa_{\max}^p e^{-\sigma\kappa_{\min}})$ with all couplings comparable to $\beta$ supplies a power of $R$, not $e^{-\gamma R}$.

### 6.5 Subsequent progress and a conditional corridor theorem

A [later source check at 3c12c98f](https://github.com/edwinboston1-svg/III/commit/3c12c98f81f30c612fba99abf971abf8e3eaceb9) found two additional root imports, 2926 and [2927](https://github.com/edwinboston1-svg/III/blob/3c12c98f81f30c612fba99abf971abf8e3eaceb9/LEAN/aperanton/Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean). The latter has su2_rough_chance_le. For each fixed deficit threshold $d>0$ it gives a fixed ball radius $R_d$ and constant $C_d$. Every side must exceed $2R_d$, the movable set must contain that link ball, and the extra weight must be positive continuous with log oscillation $\le b$ on changing the ball. Its normalized bound at every outside is $C_d e^{b-\beta d/4}$. Use $d=r_1^2$, not $r_1$ or $r_1^2/2$. This is a Wilson action statement with the auxiliary step in that declaration set to zero. I inspected the statement and imports, without rebuilding the registry.

This proves a useful **conditional extension of (180)**. Suppose the exiting box enlarged by $D+R_d+4$ and the indicated distant barrier with clearance $R_d+4$ are free of all observations, sources, exact pins and cut factors. At an arbitrary given record, exterior and simultaneous tilt, condition first outside a test ball. All extra factors are then constant there, including any exterior indicators on exteriors of positive conditional mass. For a specified list of $m$ distinct rough centers take a greedy subset separated by more than $2R_d+6$, of size at least $m/(4R_d+13)^4$. All the other selected tests are exterior when applying 2927 to one selected ball. Iterate conditional integration to get
$$
 \Pr(\text{all listed faces rough}\mid\text{incoming data})
 \le (C_d e^{-\beta d/4})^{m/(4R_d+13)^4}
$$
once the base is below one. The counting argument of §6.2 absorbs the same $O(D)$ cost per center eventually. The single-ball bound pays the barrier by a union bound, and the conditional forcing argument pays the sparse line. Thus both exponents in (180) hold in these free patches uniformly at all such histories, even with the original likelihood denominators. For the patch at $3R/4$ choose $L=o(R)$, including the critical scale $R\log\beta/\beta$. For an observed ball with $M$ bit factors the crude log oscillation already costs up to $M\log 3$, and a full source term touching the ball costs up to $32\sum |u_i|$ with multiplicities of affected sites. A hard mask varying on the ball does not satisfy the positivity premise. In particular this new result does not make the earlier incoming predictions small.

The [revised recursion](https://github.com/edwinboston1-svg/III/blob/3c12c98f81f30c612fba99abf971abf8e3eaceb9/DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md) §11.9 now pays two rim losses and halves the exponent in the held-value influence sum. Neither change covers the middle of the strip in §6.1, or changes the artificial disagreement set in §6.2. Its new §11.11, however, proposes a **different** exchange using the [all-level joint specification](https://github.com/edwinboston1-svg/III/blob/3c12c98f81f30c612fba99abf971abf8e3eaceb9/DOCS/EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md). The preceding counterexamples do not refute this alternative. Its clean cells refer to the least chain with a contraction hypothesis, rather than to the simple crossing lift. Its requested exchange is across a clean layer.

Here is the price check for that route. For grouping $b=2^m\ge22$, put $h=8(S+r_0)$, $g=2h+2S+2r_0+3$, $N_1=N(g)$ and $\Theta=\max(\sqrt p,\sqrt2 q^{1/4})$. The two probabilities are the specified restricted comparison (A2) and unrestricted failure (A1) with **all finer levels integrated inside the ball and held arbitrarily outside**. Assuming the joint coupling conditions in that paper, its structure sum is bounded by $4\Theta$ at every depth because
$2\Theta+b^4N_1(4\Theta)^2\le4\Theta$
when $8b^4N_1\Theta\le1$. Its exchange allowance divided by $\kappa$ is
$$
 C|A|^2 N(2g)(4N_1\Theta)^{w/g-2}.
$$
For local allowance $\varepsilon_j/8$ require
$$
 (w_j/g-2)\log(1/(4N_1\Theta))
 \ge \log(8C|A|^2 N(2g)/\varepsilon_j).
$$
Use the worst valid inputs over the levels being coupled. For fixed grouping, $S\le2s$, $g/s\le40$, $s=M\log\kappa$ and $\Theta\le\kappa^{-a}$ this gives a positive rate for large $\kappa$. The next-level separation exponent $b s/(4g)-2\ge b/160-2$ exceeds 8 at $b=2048$. For $x=\log\kappa$, $b\asymp x^{C_5}$, $g=O(x)$, uniform polynomial counts in $x$ and the same negative power for $\Theta$, the structure inequality still holds and $w_0=x^2$ pays any fixed inverse-power allowance in $\kappa$. If the inputs change with the grouping, check the displayed inequalities again. A uniform grouping for the compared stack or a separate variable-group argument is needed. A lower rate depending on $b$ cannot be treated as a constant independent of $\kappa$.

At this new threshold $T_c=x^{-P_c}$ and roughness $T_r=x^{-P_r}$, $P_r>P_c$, a lift with the proposed $\lambda_m\le C b^{-\theta}$ would leave room for a per-link deviation $T_c/C'$ when $\lambda_m+4/C'<1$ at a common threshold within a group. Across different couplings insert the actual receiving threshold on the right. This addresses a clean layer only, and needs the proposed classical result (K). On a difference box of side $O(x^a)$ condition (181) follows for $P_c>2a$. With the local Hessian bound $\kappa^{-1/4}(1+d)^{-20}$ in normalized units, the color-transport argument works inside $w_0$ with an extra boundary term $O(w_0^{-17})$ in place of exponential decay. The corresponding per-level normalized error is bounded by
$C\kappa^{-1/4} l^5 s(s+w_0^{-17})$
before cutoffs. It is negligible against $T_r^2$ for any fixed powers. Summing these allowances over order $\log R$ levels at unit weight is a different requirement. The deterministic saving (G_m), uniform conditional curvature and boundary comparison for (A2), and quantitative dependence of $R_d,C_d$ at the moving threshold remain to be supplied for this use. A fixed-$d$ existential statement does not give those rates.

There is also a symmetry check. Step 1 of §11.11 invokes four **coordinate** mirrors of the potential error. For the original 192-path step the induced action need not preserve a coordinate inversion. The one-step cosine calculation of Mirror and Signed Scores gives the difference $222514887/20187109531>11/1000$ at ratio one for the potential's leading real quadratic coefficient. That is not by itself a calculation of the difference for the error after subtracting the least energy. A separate cancellation or symmetry proof for that error is needed. The diagonal folds used in §6.4 are valid permutations, but their normals $e_i-e_j$ span only the three-dimensional sum-zero subspace. Four such telescopes do not localize in the common diagonal direction by the proposed independent-coordinate argument. The relative gauge supplies a box comparison with matching boundary, not the missing four-direction lift estimate.

## 7. Cuts, an unconditional price and the remaining gap

### 7.1 Fixed cut and its moving surface

Use $k_c=\lfloor R/8\rfloor$, $v=6k_c^4$. For all closed translates of the side-$k_c$ vertex cube in each base annulus $R+1$ through $2R-1$, sum the six $D$ per base of the smaller $k_c^4$ cube. Let $J$ impose the upper threshold $2T_c$, $T_c=48(C_*/6+4)v/\beta$. Ordinary lower failure per cube is at most $e^{-4v}$ by 1690. This uses $4\mid N$, $\beta\le N$ and the unhalved charge. With the same evidence inside, changing the exterior of a cube costs at most
$a_c=48\beta[(k_c+3)^4-(k_c-1)^4]=o(v)$
in normalized log density by the six faces per crossing base, charge range four and two normalizations. The source misses the cube. Stop the ordinary conditional expected number of lower failures on exceeding $e^{-v-a_c}$ along the entire chronology. Loss is $\le n(4R+1)^4 e^{-3v+a_c}$, up to finite unions for the local versions. Otherwise posterior upper failure is at most $e^{-v}$ at all visited parents and endpoints under all exteriors and all $t$, by comparing and mixing the fixed-outside conditionals. Use only analysis variables exterior to the test cube when making this comparison.

The changed log partition at a history is
$\log Z_t(h)+\log\nu_{t,h}J-\log\nu_{0,h}J$.
For a likelihood ratio subtract the incoming change. For $b$ take the corresponding supremum after changing each actual start. The mean change is at most $\operatorname{osc}(X)e^{-v}$. The sampling density of the word is multiplied by $\nu_{0,h}J/P^o J$, with $Y$ also fixed in the numerator for the augmented observation. The two bit probabilities change by $O(e^{-v})$, hence so does each $k$ by bounded derivatives on $[1/4,3/4]^2$. All polynomial counts and cap times polynomial bounds fit this loss. For a joint variational density use its actual cap on that same base. For held restricted bounds intersect the common events first and compare the sampling factors. Thus the uncut argument can be used before returning to the original fixed cut. Conditioning on an arbitrary extra exterior event in the cut at each level would require its own ratios.

For moving trial values the flux is not estimated from interval mass. Strip direct likelihoods of the fixed trials only for the quotient over remaining variables. With $m_0=O(1)$ trial pins the normalized change costs at most $e^{48m_0\beta}$. If a cube can reach $2T_c$ within one at some trial and two more link choices, it fails the lower test at every such choice since $T_c>1+24(m_0+2)$ eventually. For that cube take two unpinned interior outgoing edges $x,y$ at a common vertex. Given everything else its charge is
$c-2(x\cdot Oy+a\cdot x+b'\cdot y)$
with $O$ orthogonal from the unique common face. The normalized conditional pair density $p$ has supremum at most $C(1+\beta+s_f)^3$ by the second derivative bound of its log along unit geodesics and a ball of radius $c'(1+\beta+s_f)^{-1/2}$ about a maximum in dimension six. Write $d_y=|Oy+a|$, $e_y=(Oy+a)/d_y$, $u=(c-2b'\cdot y-2T_c)/(2d_y)$. The surface density on a bounded integrand $f$ is
$$
 \int dy\,\frac{\sqrt{1-u^2}\,1_{|u|<1}}{\pi d_y}
 \int_{S^2} (pf)(u e_y+\sqrt{1-u^2}\,\theta,y)d\theta ,
$$
zero off the polar interval, by the spherical projection density and slope $2d_y$. The integral of $d_y^{-1}$ is uniformly bounded by inverse-chord integrability in dimension three, splitting $|a|$ in and out of $[1/2,2]$. The remaining variables that can reach the level have mass at most $e^{48m_0\beta-v}$ by the preceding implication. This gives a pointwise flux bound $C\|f\|_\infty(1+\beta+s_f)^3 e^{48m_0\beta-v}$. Ties have zero slice mass. In a protruding base slab of a second cube choose two parallel links normal to the slab one tangential unit apart, absent from the first charge. Their ordinary conditional density on the first slice is continuous in those variables, and the second charge has nonzero linear coefficient in one almost everywhere by varying the other. The pair used in the first slicing can be chosen away from them. Telescope the indicators, using displacement in the polar coordinate bounded by $C|\Delta z|/d_y$, with vanishing endpoint density. The normalized derivative therefore includes
$$
 -\sum_C \frac{\nu_z[(f-\nu_z(fJ)/\nu_z J)\,\delta(D_C-2T_c)\,
             (\partial D_C)J_{\ne C}]}{\nu_z J}
$$
in addition to the inside derivative and centered log-score term. Here $\nu_z$ is the uncut conditional and $\partial D_C$ is bounded by 12 per unit trial rotation. For a log partition take the difference of normalized numerator and denominator fluxes. This justifies the comparison at visited histories, with no pathwise claim at every possible record.

### 7.2 A bound without either missing hypothesis

At the actual joint start define
$$
 \lambda_R=\frac{\beta}{768 d\max_i|u_i|}
 =\frac{\min_i c_{h_i}}{1536}\frac{\beta}{R^5}(1+O(R^{-1})).
 \tag{182}
$$
Then the joint word tangent **and the accumulated raw price** are at most $D^n$ at this rate for a fixed base and any fixed positive cap exponent, eventually. The joint variational bound is linear at any strictly smaller cap exponent. Here is a direct check. For the site insertion
$|E_h|\le8D_{01}+4D_{kl}+4D_{kl}^{\rm shifted}$
by quaternion Cauchy and $|\operatorname{Im}U|^2\le D$. The three faces per site are distinct on the scheduled separated boxes. Hence $P\exp(2\lambda_R|X|)\le e^{C_*n}$ by 1690 and a second payment for centering via Jensen. The completed average of site predictions obeys the same estimate. At $4\lambda_R$ the late site difference costs bounded log moment by (162)–(166) with $T=C_c R^5$ per box, since $nR^{-4}(1+\lambda_R^2 T^2)=o(n)$. On irregularity the polynomial score in the exponent times $\lambda_R$ is $O_{n,c}(\beta R^4)$, dominated by $cs$.

For the log part, a surface comparison from the inside radius-$R$ balls gives a uniform oscillation $A=48n\beta[(2R+3)^4-(2R-1)^4]$. Indeed all evidence misses these interiors, and normalized interior density ratios across boundaries cost at most this much in logs. Integrate the same positive source and mix. At the $2R$ endpoints this costs $O(n\beta R^4)$ in total, whose product with (182) tends to zero per box. Thus Hölder with weights $1/2,1/4,1/4$ gives the word bound. In (172) no clipping or stopping is needed here. Use the true site range $C_c nR^5$ and include the factor $\lambda_R^2$ on the Lipschitz square and $\lambda_R$ on the Jensen correction. The summed relative error is $O_c(n^3(1+\beta^2)/R^4)$, tending to zero for each tuple. This proves the stated raw result including the preceding argument. Under a normalized optimizer with smaller cap it implies (175). A further useful unweighted drift estimate follows from (159) on all bits and (149) of the preceding paper. Since the full log ratio is bounded by $A'=C n\sqrt\beta R^3$, $E e^{c_u\sum w k}\le e^{uA'}$, and every joint density bounded by $e^{\kappa R}$ satisfies $E_h\sum w k\le(uA'+\kappa R)/c_u$. The proof uses only the likelihood upper bound and the entropy inequality. This is still surface scale at fixed $u$.

At arbitrary uncut exterior starts the analogous elementary rate is $c\beta^{\alpha}/R^5$ using (130), $\alpha=-\log[(C_0+2^{-36})/(1+C_0)]/\log(8^4)>0$ for the enlarged filling constant $C_0\ge1$. The unobserved core supplies the completed ordinary site bound $C_c n R^5\beta^{-\alpha}$ there. The same late comparison and log surface price work. For an arbitrary incoming record keep the unfinished layer as one remaining early interval if present, paying its two ordinary endpoints and log difference, then apply these bounds to fresh layers. This is a future estimate under the actual restart, excluding the previously accumulated argument. For a local mixture tangent at the original start use the uniform held estimate and §4, then (172) with the true range and the smaller rate. Both available rates vanish. On the two-loop schedule they are of orders $(\log R)R^{-5}$ and $(\log R)^\alpha R^{-5}$.

### 7.3 Exact outstanding assertions

For a positive rate independent of spacing, §3 gives the two remaining inequalities. For the stronger local route they involve just the initial ordinary exterior projection at scale $R^{-5}$ outside an exponentially small exterior set, and the held restricted exponential of the nonnegative predictable sum $a+\sum wD(p\Vert q)$ on **one** ordinary high-probability event. The latter can equivalently be tested by (176)–(177) with $e^{\eta H^W}$ in place of the signed exponential, keeping its actual record kernel. This criterion uses no unknown future continuation of an optimally tilted tree and no estimate of the answer as a hypothesis. At a prescribed local rate use (169) with the initial projection. The joint-only route has the weaker exponential initial prediction and the joint entropy assertion. Equation (172) then prices (171) directly. For a prescribed joint rate (171)–(175) keep the full signed mismatch.

The estimates proved here neither establish those fixed-rate inputs nor exhibit divergence of the actual signed Wilson moment. A forced rough corridor and a large labeled likelihood are both insufficient. The all-level class at clean fields, uniform exchange, repaired work and covering estimates, running and the remaining LevelBounds channels also remain separate. No continuum construction or spectral conclusion follows.

The accompanying isolated Lean file contains twelve statements on opposite signs, rate arithmetic, a restricted mean, the finite projection split, a normalized log-ratio inequality, cap scaling, the smaller collar, the corridor count, the chord margin, overlap scaling, the improved seam coefficient and the exchange structure arithmetic. No probabilistic, gauge, posterior or continuum theorem in this paper is attributed to that file. There was no root registration or full build.
