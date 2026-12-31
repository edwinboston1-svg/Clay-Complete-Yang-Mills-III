# Two shifted Wilson weights and the actual hidden subtraction

27 December 2026. Source cut 660bfe9bf2. The comparison below strengthens the shifted lower bound in [root 3039](Aperanton/SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D.lean#L541) and identifies a limitation of its use on wall tests. The finite-step estimate in §4 is on paper. It quantifies the required accuracy of the hidden term.

## 1. A positive remainder using the same middle probability

Use the domain of 3039. Take continuous real energies $E_i$ on a compact space under a probability $\nu$, with all continuous functions measurable, continuous $\nu$-preserving shifts $\sigma_0,\sigma_2$ and the middle shift the identity. Set $Z_i=\nu(e^{-E_i})$, $\ell_i=\log Z_i$ and $dP=e^{-E_1}d\nu/Z_1$. For $i=0,2$ put
$$
 r_i(x)=E_1(x)-E_i(\sigma_i x)+\ell_1-\ell_i .
$$
Thus $P e^{r_i}=1$ separately. The improved floor is
$$
 \ell_0+\ell_2-2\ell_1
 \ \ge\ -P[E_0\circ\sigma_0+E_2\circ\sigma_2-2E_1]
       +2P\log\cosh((r_0-r_2)/2).                                      \tag{1}
$$
Indeed
$$
 \frac{r_0+r_2}2+\log\cosh\frac{r_0-r_2}2
       =\log\frac{e^{r_0}+e^{r_2}}2
       \le\frac{e^{r_0}+e^{r_2}}2-1.
$$
The added term is nonnegative and is strictly positive if the two normalized shifted weights differ on a set of positive middle probability. The exact remaining slack is twice the relative entropy of $P$ with respect to the equally weighted mixture of these two shifted probabilities. Neither endpoint has been normalized by the other's divisor. The ordinary shifted Gibbs inequality follows by dropping the contrast. The contrast is a consequence of the same scalar Gibbs method applied to the **mixture**, stronger than the displayed conclusion for the original triple.

## 2. Opposite tilts

Set $E_0=E_1-tX$, $E_2=E_1+tX$, both shifts the identity. Put $M_\pm=P e^{\pm tX}$,
$$
 D=\log M_+ + \log M_-,\quad c=\tfrac12(\log M_+-\log M_-),\quad a=PX .
$$
The next calculation only requires the two finite moments at nonzero $t$, which imply all polynomial moments. At $t=0$ use it for a square integrable $X$. Independent $X'$ gives $e^D=P\otimes P[\cosh(t(X-X'))]\ge1+t^2\operatorname{Var}_P X$ as suggested. The shifted bound in 3039 with these identity shifts just gives $D\ge0$. The exact balance
$$
             e^{D/2}=P\cosh(tX-c)
$$
and $\cosh x\ge1+x^2/2$ give
$$
 2(e^{D/2}-1)\ge t^2\operatorname{Var}_P X+(ta-c)^2.                 \tag{2}
$$
In particular $D\ge 2\log(1+t^2\operatorname{Var}_P X/2)$, strictly stronger than the independent-pair floor for positive $t^2\operatorname{Var}_P X$. The true sharp variance-only comparison follows by Jensen on $y\mapsto\cosh\sqrt y$ on $y\ge0$ (its power series has nonnegative coefficients). Thus $D\ge2\log\cosh(|t|\sqrt{\operatorname{Var}_P X})$. Equality holds for the symmetric two-point law about any center with the prescribed variance. No asymptotic approximation is needed for these inequalities. With arbitrary shifts the contrast of §1 need not be $tX-c$.

## 3. Which square and which law

Use $X=T-P_u T$ in [the normalized finite Wilson experiments](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L19) and $P=P_u$. On the torus $T$ is the sum over all slots of the ordinarily centered F112 and F123 core sums multiplied by $\epsilon_i32R/c_{h_i}$. For the product fillings at fixed exteriors also subtract the two-end crossing difference $\sum_i\Delta_i$ as there. Keep all signs, both ends, the same physical cutoff and the same prescribed exteriors. At any $u\in[0,1]$ the two perturbations are over one middle law, with centered score held fixed at $u$. Writing $Z(v)=P_0 e^{vT}$,
$$
 M_\pm=e^{\mp t P_u T} Z(u\pm t)/Z(u),\qquad
 c=\tfrac12\log[Z(u+t)/Z(u-t)]-tP_u T .
$$
The compact integral extends to all real $v$ at this finite cutoff. There is no invocation of a physical hypothesis beyond the unit interval. If an input is known only there, use $|t|\le\min(u,1-u)$ in the interior and integrate. The endpoint set has Lebesgue measure zero. For the full interval formula one may also use the exact finite integrals beyond the endpoints. No limit or differentiation of a stopping decision is involved.

Fix one observation $\mathcal H$ and put $M=E_P[X\mid\mathcal H]$, $v=E_P[(X-M)^2\mid\mathcal H]$. Use the complete joint near wall of that reference for the six lists, or the exact stopped record including coins at this fixed $u$ for the martingale identity. In the latter case keep the observation map at $u$ fixed across the two perturbations. For the complete wall the conditional mean has a continuous version, the quotient of two continuous compact integrals with strictly positive divisor. No continuity of a general stopped selection is required on paper. Since $P[(X-M)(M-a)]=0$,
$$
 t^2 P[(M-a)^2] \le 2(e^{D/2}-1)-(ta-c)^2-t^2 Pv.                    \tag{3}
$$
More sharply, conditioning the cosh identity and using the same convex series gives
$$
 e^{D/2}\ge P\cosh\sqrt{t^2 v+(tM-c)^2}
 \ge P\cosh(|t|\sqrt v)+\tfrac12 P[(tM-c)^2] .
$$
The slope of the series in the squared argument is at least one half. The divisor of each conditional mean is that of the middle law. Both $v$ and the outer expectation of $v$ use this law. The hidden square is subtracted only once. Hidden pair tests give lower bounds on it, whereas the total via (2) is bounded from above only after an upper bound on the pressure price. For a nested list the martingale energy is the difference between terminal and initial projected squares, never the sum of such differences over overlapping lists. For the original clean parts use the full predictive denominator and the separately priced flags as in [the two orders of the resolvent](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L144).

## 4. Absolute scale of the possible saving

For $|X|\le H$, $0<|t|H\le1$, define the right side of (3) divided by $t^2$ as $B(t)$. Then
$$
 0\le B(t)-P[(M-a)^2]
   =t^{-2}P[2\cosh(tX-c)-2-(tX-c)^2]
   \le10 t^2 H^4 .                                                    \tag{4}
$$
Indeed $|c|\le|t|H$, the fourth derivative of cosh on $[-2,2]$ is at most $\cosh 2<4$, and the remainder is at most $2\cdot4(2|t|H)^4/24$ before division. This even gives $16/3$ in place of 10. Using $H=(1024/\min c_h+10^6)nR^5$ at the same fixed-tuple onset yields an additive error at most $n$ for
$|t|\le\min(H^{-1},\sqrt{n/10}/H^2)$.
This price is for the entire signed vector sum, without splitting by supports. It is pointwise in the middle parameter and thus also valid after integration. In particular, choosing tiny $t$ does **not** produce the missing saving. At this step size the exact expression is already within $n$ of the desired squared norm. A loss of $L$ in a lower certificate for $Pv$ simply adds $L$ to the upper bound. At fixed ordinary radius the analogous estimate for a different observation includes its own hidden square.

There is an exact check using positive **linear** weights which avoids any Taylor remainder and locates the same missing information. Take $PX=0$, $|t|H<1$, $dQ_\pm=(1\pm tX)dP$ and $Q_\pm^{\mathcal H}$ their restrictions. Now the full weights have unit integral and
$$
 D(P^{\mathcal H}\Vert Q_+^{\mathcal H})+
 D(P^{\mathcal H}\Vert Q_-^{\mathcal H})
 = -P\log(1-t^2M^2)
 \in [t^2 PM^2,\ t^2 PM^2/(1-t^2 H^2)] .
$$
The interval follows by integrating $1/(1-x)$ from zero to $t^2 M^2$. These are auxiliary laws, not the two physical exponential endpoints. If shifts are used to reduce the entropy cost on the hidden links, they must preserve the observation fiber including the stopping likelihood and its pins. For instance on a compact wall fiber take the two energies $E_\pm=E_1-\log(1\pm tX)$ in (1), with the unnormalized middle restriction to that fiber as the middle Gibbs weight against its original Haar reference. Its two normalizer ratios are $1\pm t M$. Integrating (1) under the actual wall marginal bounds the entropy sum **above** by the mean of the shifted energy second difference minus the contrast. A global measure-preserving shift that changes the record need not have this property. Optimizing via knowledge of the two conditional partition ratios would reintroduce the projected score.

This yields a concrete budget for any proposed construction of shifts. For $|t|=1/(2H)$ one needs a remaining integrated cost $O(n/H^2)$ on those fibers, with $H$ depending on all the slots. Identity shifts without the contrast pay $P[-\log(1-t^2X^2)]$, of order $t^2 P X^2$ up to a factor $4/3$. Identity shifts *with* the exact conditional contrast already read $M$ through their balancing center. Neither computation proves a uniform bound on the projected force or the two common-event tails.
