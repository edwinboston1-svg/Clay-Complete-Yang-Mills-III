# Five interior layers and the capped Wilson prediction

27 December 2026 · Paper proof for the actual finite four-dimensional SU(2) experiment

## 1. Result and source boundary

The question is how many remote layers suffice to replace integrands in the **original** signed experiment. This answers a cost question left by the seventeen-layer estimate in Grid Pressure §11.3. It does not prove the required clean prediction or the continuum bound.

* **One layer suffices for the predictable entropy comparison** in the original noisy word at every physical start. The discrepancy has an exponential tail relative to the true accumulated entropy, with an additive allowance tending to zero on the stated schedule. No number of bits occurs in the estimate.
* **Five layers suffice for both tests and the actual raw price** at the original parents, including the preceding argument, exterior mixture, or optimizing shift. For the raw price the relative error tends to zero, even if the price diverges. The proof uses the conditional variance of the omitted signed prediction and a bounded function of the tangent slope. Bounding each absolute change and multiplying by the number of trials loses this estimate.
* **One shell also suffices as an exterior test across separations.** Section 7 keeps the sign at that shell and uses the same physical schedule at five fixed geometric scales. It also proves a one-shell raw comparison for the tilted factor, and for the site under the signed test with deletion slack.
* Independently of any clean layers, a compensated moment compares predictable entropy to the geometric mean of the exact inner Wilson partition ratios. This gives the sufficient direction of the exact-to-noisy entropy transfer with no regular sign event.

The layer counts use the finite patch probability (286) of **III-Wilson-Grid-Pressure-20261227** at threshold $1/10$. Sections 2–5 below give the inequalities directly in terms of its failure bound $v$. The arithmetic, hypotheses and their limits are in §6. For the underlying six staples see [the source calculation](SixStapleRowsAndTheSignedWilsonScoreBetweenSuccessiveLayers4D.md) at dddda8d65a. Other equation references are to **III-Wilson-Exterior-and-Prediction-20261227** (119)–(126), **III-Wilson-Free-Interior-20261227** (230)–(231) and **Grid Pressure** (237)–(239), (266)–(273), (283)–(291). All estimates below are by hand.

Use the ordinary periodic Wilson density proportional to $\exp(-\beta\sum_p |1-U_p|^2)$ against product probability Haar, one increasing pair per base. At one origin use $Q_W$ with the exterior of the radius $2R+1$ ball held, as specified by link bases. At a joint start use the periodic law. In the local prior calculation condition on the radius $2R+1$ layer $Y$ under the ordinary law. For $h=112,123$ use the actual centered ${\tt icnrCurvQuadCovDerivRem}$ of the fundamental representation with indices $(1,k,l)$, subtracting its periodic mean at zero. Denote this field by $\psi_h$. For signs $\epsilon_i$, sites $z_i$ and $d=(1+\lfloor R/2\rfloor)^4$ use
$$
 u_i=32R\epsilon_i/c_{h_i},\quad
 X=d\sum_i u_i\psi_{h_i}(z_i),\qquad
 S=\sum_i u_i\sum_{x\in z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4}\psi_{h_i}(x).
$$
In particular $B=\|X\|_\infty=O_c(nR^5)$. Keep the same $b_*$, the log of the exterior supremum of the ordinary source integral locally or the joint log partition ratio globally. Choose physical constants before the fixed list, placements and separation, with onsets as in (237). The number of sites is fixed in the limits.

At a prefix $h'$ write $P_h,Q_h$ for the ordinary and simultaneously tilted laws with **all** evidence $L_h$ included, each normalized on its own start. Here and below the prefix subscript $h$ is distinct from a head index. Thus $Z_h=P_h e^S$ and $Q_h=e^S P_h/Z_h$. A requested hard charge cut is included in both laws before these normalizations. Under the sign channel a plus has probability $1/2+g/4$ for the specified real link component $g$. The probabilities $p,q$ under the two laws lie in $[1/4,3/4]$. Write $k=D(p\Vert q)$ for binary relative entropy in nats, and $r$ for the realized tilted to ordinary transition ratio. For a word,
$$
 m_h=P_hX,\quad a=b_*-\log Z_\varnothing,\quad
 H=a+\sum_i w_i k_i,\qquad U=m_\varnothing+\sum_i w_i\Delta m_i+a-\sum_i w_i\log r_i.
$$
The early intervals on shells $2R+1-j$ have weight $(R-j+1)/R$. All other readings have weight zero and still update the two posteriors. Write $J$ for the number of contiguous constant positive intervals, at most $R$ in this chronology. At a restart use the actual incoming prefix and account separately for the accumulated score. The slack $a$ is nonnegative at a physical start. A start conditional on $Y$ need not have that property.

### The retained integrands

Let $\Gamma$ mean at least one acceptable inner layer at every site, as in (286). Suppose both posteriors give $\Gamma^c$ probability at most $v\le1/2$ at every relevant prefix and raw trial. Use
$$
 \widetilde m_h=P_h[X1_\Gamma],\qquad
 \widetilde Z_h=P_h[e^S1_\Gamma]=Z_h Q_h(\Gamma),\qquad
 \widetilde q=Q_h(+\mid\Gamma).
$$
The ordinary law is unchanged. These functions are computable from (287) by separation, or by the defining integrals. If a physical cut is used, the displayed definition is primary. We do not evaluate a restricted row by a free heat bath. Use the **original** $b_*$ and form $\widetilde H,\widetilde U$ from these predictions, with $\widetilde a=b_*-\log\widetilde Z_\varnothing$. In particular $\widetilde r=\widetilde Z_{hi}/\widetilde Z_h$ includes the incoming denominator. No new ordinary experiment is sampled.

## 2. Predictable entropy without paying per bit

The claim for $0<v\le1/2$, $K=\sum w_i k_i$, and $t\ge0$ is
$$
 P^o\{|\widetilde H-H|>C v(1+K+J+t)\}\le e^{-t}. \tag{A}
$$
Here $P^o$ denotes ordinary sampling on the indicated start. For a suffix the same argument charges only future $K,J$ and any changed starting normalization. Zero failure gives equality. The constant is absolute.

At a node put $m=Q_h(\Gamma^c)/v$ and let $m_+,m_-$ be the two child values. They lie in $[0,1]$. With $d_0=m_+-m_-$ we have
$$
 m=q m_++(1-q)m_-,\qquad
 \widetilde q-q=-v q(1-q)d_0/(1-vm).
$$
These identities follow by Bayes with the full incoming likelihood. In particular $|\widetilde q-q|\le v|d_0|/2$. Under the ordinary transition, writing $m'$ for the child,
$$
 E_p[(m')^2]-m^2
 =p(1-p)d_0^2+2m(p-q)d_0+(p-q)^2d_0^2
 \ge d_0^2/16-8(p-q)^2 .
$$
Use $p(1-p)\ge3/16$ and $2|p-q||d_0|\le d_0^2/8+8(p-q)^2$. The elementary bound $k\ge2(p-q)^2$ follows by integrating the second derivative $1/[p(1-p)]\ge4$ in the first argument from $q$.

Put $V=2-m^2\in[1,2]$. Therefore
$$
 E_p[V'/V]\le1-d_0^2/32+4k
 \le\exp(-d_0^2/32+4k).
$$
Raise the ratio to $w\in[0,1]$ inside the expectation by concavity. Multiply the compensated conditional estimates down the tree. On each constant positive interval the log of the product of the ratios with these weights is at least $-\log 2$. This proves
$$
 E_{P^o}\exp\left(\tfrac1{32}\sum w_i d_{0,i}^2-4K\right)\le 2^J. \tag{B}
$$
The factor is incurred per early interval, even if it contains arbitrarily many closures and repetitions. By the derivative $(q-p)/[q(1-q)]$ in the second argument, the range bound on both endpoints and the inequality for $\widetilde q-q$,
$$
 |D(p\Vert\widetilde q)-D(p\Vert q)|\le C v\big(k+d_0^2\big).
$$
The slack changes by at most $-\log(1-v)\le2v$. Summing and using (B) proves (A).

For example, on any event $G$ where $E[1_G e^{\eta H}]\le D$ at a physical start, $E[1_G e^{\eta'\widetilde H}]$ is bounded for every fixed $0<\eta'<\eta$ once $v(1+J)=o(1)$. Indeed the positive part of $\sum w_i d_{0,i}^2/32-4K-J\log2$ has tail $\le e^{-t}$, so use Hölder with the spare exponent. The converse follows by moving the $CvH$ term to the left when $Cv<1$. The same event works for every held law satisfying the premises. Under a density $h_*$ capped by $e^{\kappa R}$ **on that same base**, add $\kappa R$ to the tail parameter, at extra cost $O(v\kappa R)$. Alternatively the expectation of the positive part under any comparison law of relative entropy $D'$ on this base is at most $2(D'+\log 2)$ by the entropy inequality. These statements apply to the actual optimizer and do not identify its conditional plus probabilities with $p$ or $\widetilde q$. Neither a held cap nor a bound on the deleted exponential follows from a joint cap.

## 3. The signed word

Write $b=Bv$ and $D_h=P_h[X1_{\Gamma^c}]$. This ordinary martingale satisfies $|D_h|\le b$. The log ratio errors telescope on each early interval because $\widetilde Z_h/Z_h=Q_h(\Gamma)$. Their total, including slack, has absolute value at most $2v(1+J)$. The site error is
$$
 D_\varnothing+\sum_i w_i\Delta D_i .
$$
For $b>0$ the transform divided by $b$ has an absolute exponential moment with absolute exponent and base. Here is a direct proof. From every stopping time the conditional second moment of its remaining increments summed together is at most one by martingale orthogonality and $|D|/b\le1$. Each increment has magnitude at most two. Starting afresh after each crossing, stop when the displacement from the last stop reaches two in absolute value. The conditional chance of another crossing is at most $1/4$ by the squared martingale maximal inequality. Every crossing displacement is at most four, with final residual at most two. Thus the probability of a terminal displacement greater than $4j+2$ is at most $4^{-j}$ for integers $j\ge0$. For $b=0$ the error is zero.

It follows at $b+(1+J)v=o(1)$ that a restricted exponential bound for either score at fixed rate gives one for the other on the same event at every strictly smaller positive rate. Apply Hölder under the actual ordinary sampling law at that start. This comparison uses no bound on survival under each exterior. The assertion about an arbitrary capped density in §2 for entropy does not by itself extend this site comparison to such a density at cost $o(1)$.

## 4. The actual raw integral at the original parent

Let $T$ be the exponential continued by its tangent at $\log L_c$ for an arbitrary cap $L_c>0$, write $t=T'=\min(e^z,L_c)$ and set
$$
 B_T(z,x)=T(z+x)-T(z)-t(z)x .
$$
Use the original $z$ of (124), including the actual preceding score. An initial shift or initial log mixture density is allowed and stays fixed throughout the word. At a fresh charged link condition on all preceding evidence. Use the original ordinary trial marginal $\mu$ and tilted marginal $\mu_1$, and
$$
 x(g)=\lambda w\big(P_{h,g}X-P_hX-\log(Z_{h,g}/Z_h)\big).
$$
Every expectation $E$ outside a trial integral below uses the original ordinary law, including the original marginal of $Y$ in the prior calculation. Put
$$
 R_i=\int [T(z+x(g))-T(z)]\,d\mu,\quad
 \mathcal P=E T(z_0)+\sum_i E R_i .
$$
Define $\widetilde{\mathcal P}_{\rm parent}$ using the **same** $z,z_0,\mu$ and substituting only $\widetilde m,\widetilde Z$ into $x$. This is a comparison at the actual parents, not a recursively changed history. Let $N_b$ count fresh charged blocks and $s$ be the minimum number of original independent rounds per component in those blocks. In the uncut physical experiment, for fixed $\lambda>0$ and $b,v\le1/2$,
$$
 |\widetilde{\mathcal P}_{\rm parent}-\mathcal P|
 \le C_\lambda\left[b\sqrt{1+N_b\beta^2/s}
 +b^2(1+N_b\beta^2/s)+v(1+N_b)\right]\mathcal P. \tag{C}
$$
For a sharp cut §4.4 specifies the replacement for $\beta^2/s$. All signs, even on short loops, use the same trial. There is no absolute decomposition of the two physical source terms. We only estimate the change caused by omitting the small branch.

### 4.1 The slope estimate

For $t_0=t(z)$, $t_1=t(z+x)$ and $B_0=B_T(z,x)$ one has
$$
 |t_1-t_0|\le 2B_0+\sqrt{2t_0 B_0}. \tag{D}
$$
Indeed $t$ is nondecreasing and its derivative on the intervening interval is at most $\max(t_0,t_1)$. The area between $t$ and the constant $t_0$ is at least the triangle of height $|t_1-t_0|$ and width $|t_1-t_0|/\max(t_0,t_1)$. Thus the squared difference is at most $2(t_0+|t_1-t_0|)B_0$. Solve the quadratic.

A bounded function of the slope useful at saturation is
$$
 s_0(z)=t(z)-t(z)^2/(2L_c).
$$
It lies between $t/2$ and $t$, and its changes are at most those of $t$ in magnitude. Also $s_0+T$ is nondecreasing and convex. Its second derivative below the joining point is $2t(1-t/L_c)$, and the first derivative agrees at the join. In particular
$$
 E_i[s_0(z')-s_0(z)]\ge -E_i[T(z')-T(z)]
$$
whenever $E_i(z'-z)\ge0$.

### 4.2 Conditional variation at the true word parents

Index the ordinary record by charged blocks and any intervening uncharged observations. At a charged word child, $z'-z$ equals the actual $\lambda\Delta$ of (123). Its conditional mean is nonnegative by the word KL. By (123), monotonicity and conditional Jensen,
$$
 0\le R_i^w=E_i[T(z')-T(z)]\le R_i .
$$
At uncharged observations $z'=z$ while $D$ is updated. Thus $T(z)$ is a submartingale with $E T(z_{\rm end})\le\mathcal P$, and $E_i B_T(z,z'-z)\le R_i^w$. Define $V_i=E_i[(D'-D)^2]$. Then
$$
 \sum_i E[t(z_i)V_i]\le C b^2\mathcal P, \tag{E}
$$
where $z_i$ denotes the parent, and all transitions can be included.

To see this expand the conditional change of $s_0(z)D^2$. The part with fixed $s_0$ is $s_0(z)V_i$ by the martingale property. The part with fixed $D^2$ is at least $-b^2R_i^w$. The cross term has magnitude at most
$$
 2b E_i[|t_1-t_0||D'-D|]
 \le 8b^2R_i^w+2b\sqrt{2t_0R_i^w V_i}
 \le 16 b^2 R_i^w+t_0V_i/4 .
$$
Use (D), $|D'-D|\le2b$, Cauchy and the scalar square inequality. The conditional change is therefore at least $t_0V_i/4-17b^2R_i^w$. Telescope and bound the terminal product by $b^2 T(z_{\rm end})$. This proves (E), including at parents above the tangent threshold. In particular it incurs no factor $\log L_c$.

### 4.3 From the existing word to a raw trial

Write $D(g)=P_{h,g}[X1_{\Gamma^c}]$ and $V_i^r=\int(D(g)-D_h)^2d\mu$. The actual word conditional mean of $D(g)$ is $D'$, by Bayes. Orthogonal decomposition gives
$$
 V_i^r=V_i+ E_i\operatorname{Var}(D(g)\mid\text{block word}).
$$
In the uncut law $D(g)$ has chord Lipschitz constant at most $C\beta b$. Indeed the integrand $X1_{\Gamma^c}$ is remote. The log weight derivative from the six faces has magnitude at most $12\beta$ per unit tangent. There is no earlier direct likelihood at this fresh link. Subtract the derivative of the normalizer and use $P_{h,g}|X1_{\Gamma^c}|\le b$ at every trial. A shortest spherical arc costs at most $\pi/2$ times its chord.

Given $g$, twice the four empirical sign means estimate its four components with total squared risk at most $16/s$. Conditional expectation minimizes squared error, so $E_i\operatorname{Var}(g\mid\text{block word})\le16/s$ with Euclidean variance. The independent conditional copy identity bounds the analogous variance of $D(g)$ by its squared Lipschitz constant times this variance. This works for an arbitrary incoming trial marginal. Hence (E) yields
$$
 \sum_i E[t(z_i)V_i^r]\le C b^2(1+N_b\beta^2/s)\mathcal P. \tag{F}
$$
If the block also observes other links, only the risk upper bound survives automatically. The identity for $D'$ uses that the new evidence in that block concerns this link alone. The charged blocks of (123) have precisely this form.

### 4.4 Sharp cut

There is a way to avoid differentiating a cut indicator in (F). Work on the original supported cut prefixes. Require the uncut ordinary posterior at every such charged parent to have cut failure at most $\varepsilon<1/2$. For each trial compare its cut mean of $X1_{\Gamma^c}$ with its uncut mean. Their difference has magnitude at most $2B P^{\rm uncut}_{h,g}(J_{\rm cut}^c)$. Under the cut trial marginal the integrated **square** of this difference is at most $4B^2\varepsilon/(1-\varepsilon)$ by the normalized Bayes factor. The uncut mean has the above Lipschitz constant when the uncut remote failure bound holds. Comparing to that function as a predictor under the cut marginal gives (F) with an additional $C N_b B^2\varepsilon\mathcal P$ on the right. This also covers possible zero conditional cut mass by ignoring null trials.

If the premise holds only until the original predictable stop, use (E) over all supported prefixes and this comparison only before stopping. At the other parents use $V_i^r\le4b^2$ and $t\le L_c$, adding $4N_b b^2 L_c P^o(\text{stop})$ to (F). In (C) the terms involving the square root and the first power of (F) then use this enlarged right hand side divided by $\mathcal P$. The uncut probability of a stop at a **charged parent** transfers to the cut law by division by the actual initial survival probability. In the setting of Grid Pressure §7.4 the charge box volume is of order $R^4$ and the crossing cost is $O(\beta R^3)$, so those ordinary errors absorb any fixed exponential cap in $R$. For relative error one must also check the size of $\mathcal P$. For the applications here the initial mean term has polynomial magnitude at a single start, which alone would be insufficient. Instead, at joint zero shift use $ET(z_{\rm end})\ge T(0)=1$ by the nonnegative ordinary mean. At the normalized joint optimizer the mean derivative is one, so again $ET(z_{\rm end})\ge1$. In a local mixture with a possibly very small initial price, keep the additive version or normalize by $1+\mathcal P$. This is sufficient for an upper test by a constant. No statement here bounds a surface density by interval mass. Differentiating a cut trial still needs the normalized flux difference (273).

### 4.5 Completing the comparison

The site change in the raw argument is $e=-\lambda w(D(g)-D_h)$ of mean zero given the parent. The change from the log quotient is bounded by $2\lambda v$ uniformly, using both tilted success factors. Moving that log argument after the site costs at most $C_\lambda v T(z+x)$ by $T(y+\delta)\le e^{|\delta|}T(y)$ and $|e|\le2\lambda b$. Summing costs at most $C_\lambda v(N_b+1)\mathcal P$ because the expected raw child is the expected parent plus $E R_i$.

For the site change subtract $t(z)e$ inside the integral. Taylor's formula with absolutely continuous slope gives
$$
 |T(z+x+e)-T(z+x)-t(z)e|
 \le |t(z+x)-t(z)|\,|e|+C_\lambda t(z+x)e^2 .
$$
Indeed $t(y+\delta)\le e^{|\delta|}t(y)$. Replace $t(z+x)$ on the right by $t(z)+|t(z+x)-t(z)|$. Since $|e|\le\lambda$, (D) bounds the integral by
$$
 C_\lambda\left(b R_i+\sqrt{R_i t(z)V_i^r}+t(z)V_i^r\right).
$$
Here $\int B_T(z,x)\,d\mu\le R_i$ follows from the exact ordinary-to-tilted KL of this link. Sum, use Cauchy over parents and blocks and insert (F). This proves (C). The comparison uses the true preceding argument even when the optimizer is saturated. In particular it does not replace the optimizer's conditional density by the tangent slope. An optional change of the initial prediction alone costs $O_\lambda(b+v)ET(z_0)$ with the same fixed shift. The proof does not allow recomputing every preceding score inside (C).

## 5. A direct entropy comparison to the exact inner pressures

This section is independent of the remote-staple estimate. Work first on the uncut one-origin law at $W$. Let $F=e^{S-b_*}$, $E=Q_W$, $a=-\log EF\ge0$. Write $A_j=Q_{2R-j}F$ for the smaller-ball ratio at the actual exterior. For the full joint field and sign experiment,
$$
 E\exp\left(H/10-L_{\rm ex}/2\right)\le e^{-2a/5},
 \qquad L_{\rm ex}=-R^{-1}\sum_{j=1}^R\log A_j. \tag{G}
$$
Here $E$ includes the sign channel when needed. The inequality charges the original entropy, not an entropy on exact observations.

For either binary atom with ordinary and tilted masses $p,q$, $0<p\le4q$, put $x=\sqrt{p/q}$. From $\log x\le x-1$ obtain
$$
 p\log(p/q)\le p-q+5(\sqrt p-\sqrt q)^2.
$$
After division by $q$ the spare term is $2(2-x)(x-1)^2$. Sum over the two atoms. With affinity $A=\sqrt{pq}+\sqrt{(1-p)(1-q)}$ this yields $k\le10(1-A)$, so $e^{wk/10}A\le1$ for each $w\in[0,1]$. For the prefix ending at the early endpoint of layer $j$, charge one for each early bit through $j$ and zero on the intervening late bits. Write $K_j$ for this entropy sum. If $L_h$ is a terminal word likelihood then
$$
 E[L_h\sqrt{A_j}]\le\sqrt{E L_h}\sqrt{E[L_h F]} .
$$
Use Cauchy and $E[L_h A_j]=E[L_h F]$ by the actual Wilson tower, since the word likelihood is exterior to that smaller ball. Multiply by $e^{K_j/10}$, sum over the leaves, and collapse siblings by the binary inequality. The result is at most $\sqrt{EF}$. Equivalently
$$
 E[e^{(a+K_j)/10}\sqrt{A_j}]\le e^{-2a/5}.
$$
Future signs integrate to one. Taking the geometric mean over $j$ inside the same joint experiment and using arithmetic-geometric mean proves (G) since $a+R^{-1}\sum K_j=H$. Nothing grows with the number of readings. Starting instead at likelihood $L_0$ gives the unnormalized bound $\sqrt{E L_0}\sqrt{E[L_0F]}$ on the future tree when the incoming evidence is exterior to the inserted ball.

On any joint event $G$ with $E[1_G e^{\lambda L_{\rm ex}}]\le C$ for $\lambda>0$, Hölder gives
$$
 E[1_G e^{\eta H}]\le C^{1/(1+2\lambda)}e^{-(2a/5)2\lambda/(1+2\lambda)},
 \qquad \eta=\frac{2\lambda}{10(1+2\lambda)} .
$$
The same works from a moment of $D_{\rm hit}$ with $C$ enlarged by $e^\lambda$ because $L_{\rm ex}\le D_{\rm hit}+1$. If $G$ depends only on $Y$ and the inner exact layers, select records $(Y,h)$ where its conditional probability is at least half. That conditional probability is common to all $W$ by the ordinary layer separation and the same sign likelihood. For each $W$ the original $H$ is measurable at the word with that parameter fixed. Thus restricted moments cost a factor two, and the ordinary loss at most doubles. The argument uses neither a posterior regularity event nor a bound on $Q_W(G^c)$ for each $W$. It does require the stated selection space. The original likelihoods remain those with $Y$ integrated out. At a cut, a smaller-ball insertion requires its own cut conditional kernel or the stopped uncut comparison of Grid Pressure §7.4.

## 6. Application and what remains

For clarity, the input needed from the patch is the following uniform bound at a **single link** in a fixed free window. For $\rho$ the norm of the sum of its six staple detours, the probability of $\rho\le1/10$ is at most
$$
 C e^{-g\beta},\qquad
 g=1089/50-2/10-(26/25)/100-1/100=21.5596 .
$$
This is the (285)–(286) use of the unrounded octahedral estimate, the filling theorem and the pressure lower bound. It is a paper input here. One must not substitute a rounded theorem at a smaller threshold. In the source arithmetic $k_0=(19/12)(152/465)$ gives $2k_0<26/25$ and $k_0/2>1/6$. The rim constant $24(2(19/12)-5/4-(19/12)(437/465))-12/45-6/25$ exceeds $9.78$. Adding $12-2\rho$ and subtracting the $0.01$ pressure allowance gives the displayed value.

Take the same $k$ shells at $\lfloor3R/5\rfloor-jD$, $0\le j<k$, with fixed spacing greater than twice the free window radius plus eight. Require all links on at least one shell per site to have $\rho>1/10$. At a remote prefix or fresh trial, the source, word likelihood and any original charge cut are exterior to the free window once $R$ is large. For a selected bad link on one shell, all other shell failure flags at this site are also exterior to its window. Condition off the window, apply the single-link bound and sum over the at most $640R^3$ links on that shell. Repeat and take the union over sites. Thus one may take $v=n(640 C R^3 e^{-g\beta})^k$ at all those nodes. The flags must not be used to condition inside a window in this argument.

Since $\beta=(11/(6\pi^2))(\log R+(51/121)\log\log R)+O_\delta(1)$, the exponent $\alpha=11g/(6\pi^2)$ exceeds $4$ (even $\pi<22/7$ suffices). More precisely $\alpha\approx4.004814$. Therefore $Rv=o(1)$ already for $k=1$. For $k=5$, $Bv=o(1)$ and $(1+N_b)v=o(1)$ since $N_b=O(nR^4)$, while $N_b\beta^2/s=O(nR^{-4})$. This proves the announced comparisons. The margin is small. A deterioration that brings $\alpha$ below four invalidates this five-layer deduction.

The remaining estimates are for the **retained** signed mean and positive pressure, for both heads and signs on the physical schedule. One still needs the ordinary exterior tail for $|\Pi_W X_5|$ at a constant threshold with exponentially small loss in $R$, and a fixed positive rate for the restricted predictable entropy, equivalently under the paper transfers the clipped mixture test (272) with the true exterior laws. Formula (291) keeps the reference density in the product integral. It supplies no lower bound of order one by itself. Theorems (A) and (C) control changes, so they would hold even if both old and new prices diverged. Equation (G) is compensated, so it can coexist with very small $A_j$. A signed raw bound at the true parents remains necessary for using (126) directly.

The martingale algebra and tangent argument are independent of dimension and would also apply to observations of 4D U(1), Z₂, Q₈, SO(3), SU(5), 5D SU(2), or a massless Gaussian field whenever the displayed boundedness and channel assumptions hold. They cannot distinguish massive from massless behavior. The patch, number of layers, risk of the actual four-component channel and power counting are specific to this calculation. No step establishes a physical-depth anisotropy invariant, the cold schedule, continuum reconstruction or a mass gap.

## 7. A single retained shell suffices as a test at every separation

Here is a further reduction which uses the order of the physical quantifiers. It would not follow from a hypothesis only at a single separation.

### 7.1 The signed exterior part

For one site at radius parameter $R$, let $G_R$ denote acceptability of the **one** shell at $\lfloor3R/5\rfloor$. Let $\mathcal F_R$ be the exterior of the radius $2R+1$ ball. Use the uncut ordinary periodic law. Set
$$
 f_R=E[X_R\mid\mathcal F_R],\qquad g_R=E[X_R1_{G_R}\mid\mathcal F_R],
 \qquad X_R=(32R d_R\epsilon/c_h)\psi_h(z).
$$
The exterior test (284) is equivalent, with strict slack in the deletion exponent, to
$$
 P(|g_R|>C)\le C_{h,\delta}e^{-\gamma R} \tag{H}
$$
for all the same fixed separations. In particular (H) does not condition the exterior on success. It is a signed integral and takes the absolute value only after the exterior projection.

To prove it, set $R_i=\lfloor\delta/(16\cdot4^i a_m)\rfloor$ for $0\le i\le5$. Then $R_i=\lfloor R/4^i\rfloor$, and all the smaller separations are admissible. Eventually $G_{R_i}$ is measurable off the next interior since its innermost base radius is at least $\lfloor3R_i/5\rfloor-1>2R_{i+1}+1$. There is an absolute $K_0$ with $R_i d_{R_i}/(R_{i+1}d_{R_{i+1}})\le K_0$. The tower identity gives
$$
 f_{R_i}-g_{R_i}=
 \frac{R_i d_{R_i}}{R_{i+1}d_{R_{i+1}}}
 E[1_{G_{R_i}^c} f_{R_{i+1}}\mid\mathcal F_{R_i}]. \tag{I}
$$
For the forward implication bound $f_{R_1}$ by the assumed constant off its exceptional set. Its contribution there is at most $K_0 C v_R$, where $v_R$ is the one-shell bound in §6. The exceptional contribution has ordinary absolute first moment at most $O_c(R^5)C_{h,\delta/4}e^{-\gamma R_1}$. Markov at one and (284) at $R$ prove (H) with any exponent below $\gamma/4$.

Conversely expand (I) five times. At step $i$ the coefficient is at most $K_0^i$ and the indicator is the product of all earlier failures. These indicators are measurable off each next interior. Repeated conditioning gives their conditional probability at the original exterior at most $\prod_{l<i}v_{R_l}$. Thus the terminal $f_{R_5}$ costs at most $O_c(R^5)\prod_{l<5}v_{R_l}=o(1)$ **at every original exterior**. The bounded parts of the five $g_{R_i}$ cost at most $C\sum_{i<5}K_0^i\prod_{l<i}v_{R_l}=C+o(1)$. For the others, the ordinary first moment of their total absolute contribution is bounded by
$$
 O_c(R^5)\sum_{i<5} K_0^i C_{h,\delta/4^i} e^{-\gamma R_i}.
$$
Use Markov at one. This proves (284) with threshold $C+2$ and any exponent below $\gamma/256$. The argument needs no independence between shells or conditioning on a small surviving probability. Its use of five scales is distinct from placing five equally spaced shells inside a single prediction.

### 7.2 One shell for the tilted factor even in the raw price

Keep the true site for now. In (C) change just the tilted integrand by retaining one shell with failure at most $v$ under the tilted posterior, including every raw trial. Then the log contribution in (C) can be replaced by
$$
 C_\lambda v\left(1+\sqrt{1+J+N_b\beta^2/s}
                       +v(1+J+N_b\beta^2/s)\right)\mathcal P . \tag{J}
$$
In particular this is $o(\mathcal P)$ for a single shell. We prove this in the uncut law. The cut qualification follows below.

Write $M_h=Q_h(G_R^c)/v\in[0,1]$ or use the simultaneous flag at the joint start. This is a tilted martingale. At a charged block use $K_i$ for the ordinary-to-tilted **raw** KL, $k_i$ for the corresponding block word KL and $\delta M=M'-M$ for the word change. Thus $k_i\le K_i$ by the common sign channel, and $\lambda w t(z)K_i\le R_i$. For any two laws $p,q$ and $|d|\le1$ of $q$-mean zero,
$$
 |E_p d|\le 2\sqrt{D(p\Vert q)E_p d^2}+D(p\Vert q).
$$
Indeed write $p-q=2\sqrt p(\sqrt p-\sqrt q)-(\sqrt p-\sqrt q)^2$ in common densities, and use $\int(\sqrt p-\sqrt q)^2\le D(p\Vert q)$ by $-\log x\ge1-x$ applied to $\sqrt{q/p}$. Hence, with $V_i=E_i(\delta M)^2$ denoting the ordinary second moment of the change,
$$
 E_i[(M')^2-M^2]\ge V_i-4\sqrt{k_iV_i}-2k_i\ge V_i/2-10k_i .
$$
Repeat §4.2 for $s_0(z)M^2$. The fixed-slope contribution is at least $t(z)V_i/4-10t(z)k_i$. The other two terms lose at most $C R_i^w+t(z)V_i/8$ by (D) and Young's inequality. Multiply by $w$, telescope within each early interval and discard its nonnegative initial product. Each terminal term costs at most $\mathcal P$. Thus
$$
 \sum_i E[w t(z_i)V_i]\le C_\lambda(1+J)\mathcal P .
$$
Zero-weight transitions need no comparison between the two sampling laws.

For the raw change $d(g)=M(g)-M$ put $V_i^r=\int d(g)^2d\mu$. Compare $M(g)$ with its tilted block prediction $M'$. Under the tilted law its squared residual risk is at most $C\beta^2/s$ by the six-face derivative and the four-component estimator of §4.3. To change the risk to the ordinary law use $E_p f^2\le2E_q f^2+2D(p\Vert q)$ for $|f|\le1$, by splitting $\sqrt p=\sqrt q+(\sqrt p-\sqrt q)$. The joint trial and word KL is exactly $K_i$ since the channel is unchanged. Therefore
$$
 V_i^r\le 2V_i+C\beta^2/s+4K_i,\qquad
 \sum_i E[w t(z_i)V_i^r]\le C_\lambda(1+J+N_b\beta^2/s)\mathcal P .
$$
The raw log change $e=-\lambda w\log[(1-vM(g))/(1-vM)]$ satisfies $|e|\le2\lambda wv|d(g)|$. Its ordinary mean has magnitude at most
$$
 C_\lambda w\left[v(\sqrt{K_i V_i^r}+K_i)+v^2 V_i^r\right].
$$
Expand the logarithm at $M$ and apply the preceding mean comparison to the tilted-centered $d$. This pays the linear term $t(z)e$ after summing by Cauchy. The other terms are bounded exactly as in §4.5, now using $\int e^2d\mu\le4\lambda^2 w v^2 V_i^r$. This proves (J). The two changes may also be made together. Add the linear terms and use $(e_1+e_2)^2\le2e_1^2+2e_2^2$ only for the **replacement errors**. The original $x(g)$ inside (D) is still the signed integrated contrast.

For the cut version, apply §4.4 under the tilted law to $1_{G_R^c}/v$. Its range costs $1/v$ and its uncut conditional mean lies in $[0,1]$. Thus the tilted risk bound before stopping has an additional $C\varepsilon/v^2$, and the same Hellinger comparison then applies. After stopping use $V_i^r\le1$ and $t\le L_c$, adding at most $N_b L_c P^o(\text{stop})$ to the weighted second moment bound. Use these explicit additions before the Cauchy step. The estimates are negligible with the stated §4.4 stop and the polynomial choice of $1/v$ from §6. This invokes no differentiation through the cut.

### 7.3 Conditional use of one shell for the site in (126)

Assume (H). By §7.1 the smaller-scale $f_{R_1}$ already satisfies the full exterior bound. For a single site split the omitted prediction using (I) at the **integrand** level. Replace $X_R1_{G_R^c}$ inside every ordinary expectation by
$$
 \frac{R d_R}{R_1d_{R_1}}\,1_{G_R^c}
       \operatorname{clip}_{[-C',C']}(f_{R_1}),
$$
where $C'$ is the bound for the smaller full projection. Without clipping this is exact by the tower law, including at every trial, since the record, flag, current trial and any physical charge cut are exterior to the smaller inner ball. The clipped prediction has magnitude at most $K_0C'v$ at every node, including raw trials. The predictor depends only on the smaller first exterior collar, which misses the trial, so the same derivative and risk proof applies to this omitted integrand. Use $b=K_0C'v$ in §§4.2–4.5. In a joint calculation use the union of the failures as the omitted flag for each summand. All flags remain exterior to each smaller ball by separation. Sum the bounded clipped predictions and use a constant depending on the fixed list.

The ordinary first moment of the clipping error, averaged over true parents and trials, is $O_{n,c,\delta}(R^5 e^{-\gamma' R})$ for some fixed $\gamma'>0$ by (284) at the smaller separation. This uses the original ordinary law after integrating $Y$ in the local price. With a cut, use its ordinary survival denominator, or the conditional denominator at $Y$ on supported good starts and the stop estimate for the others. More explicitly for a conditional cut reset drop $Y$ with uncut survival below half. Its ordinary mass is at most twice the uncut failure probability by Markov. On the rest the change of law costs at most two. At a joint reset the same argument uses just the initial survival. The polynomial ceiling suffices on the dropped starts. Since $T$ is globally $L_c$-Lipschitz, the total added error is at most $O_{n,c,\delta,\lambda}(L_c N_b R^5 e^{-\gamma' R})=o(1)$ for $\kappa<\gamma'$ and $L_c=e^{\kappa R}$. This argument is for the price averaged on its correct base. It does not give this small clipping error under an arbitrary individual $W$.

Thus at the fixed-rate target with strict deletion slack, one can work with the one-shell signed test (H) and the one-shell retained entropy of §2. Under (H) the same single shell also suffices to replace the fresh integrands in the actual joint and local mixture price, with error $o(1)(1+\mathcal P)$ at the true parents. This is conditional on (H). The unconditional five-layer comparison of §4 requires no signed exterior input. Neither comparison supplies a bound for the remaining signed integral.
