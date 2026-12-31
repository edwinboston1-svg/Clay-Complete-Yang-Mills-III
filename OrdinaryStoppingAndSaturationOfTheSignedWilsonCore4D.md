# Ordinary stopping and saturation of the signed Wilson core

27 December 2026. This supplies the law check for [Free buffer](FreeBufferAndLocalSignedEvidenceInTheWilsonTrial4D.md) (B), proves a physical tail bound for **each of the two tilted cores** with arbitrary exterior held, and prices the error of restricting the comparison to the favored core configurations. The bulk change of measure can cost exponentially in the volume. The remaining question is what the **ordinary wall** can predict about that sector.

## 1. Which law controls the maximum

Fix the placement and ordered list of CG418, RC327 and LF274. All site centers, frames, signs and input coefficients are as in B §3. Work on one finite periodic field with the ordinary normalized Wilson law $P_0$, extended by the stipulated auxiliary randomness. Define $P_\sigma$ by $dP_\sigma/dP_0=T^\sigma/E_0T^\sigma$ for $T^\sigma=\prod_j T_{j,\sigma_j}$ of B (5). Use the full sigma field $\mathcal H_i$ of the data disclosed up to and including step $i$, including any preliminary evidence and any earlier solves and randomization available by that time. Start with trivial data and insert all preliminary steps. Deterministic functions of disclosed data add no information. Keep all missing data integrated. Stop using only these fields, so the next step is active by a decision in $\mathcal H_{i-1}$. One can equivalently use the stopped sigma fields $\mathcal H_{i\wedge\tau}$, padded to a finite length. Restrict to the exterior disclosures of F §5 in [Forecast increments](ForecastIncrementsAndRareTrialsInTheSignedWilsonPrice4D.md), before any conditioning on future survival.

For a fixed bounded terminal observable $X$ the three processes
$$
 E_0[X\mid\mathcal H_i],\qquad
 E_0[T^\sigma X\mid\mathcal H_i],\qquad
 M_i^\sigma=E_0[T^\sigma\mid\mathcal H_i]
$$
are $P_0$ martingales by the ordinary tower identity. The quotient of the second by the third is $E_\sigma[X\mid\mathcal H_i]$ by Bayes, hence a $P_\sigma$ martingale. Its next ordinary drift from time $i-1$ equals
$$
 -\frac{\operatorname{Cov}_0(M_i^\sigma,E_\sigma[X\mid\mathcal H_i]
                                 \mid\mathcal H_{i-1})}{M_{i-1}^\sigma}.
$$
Multiply the quotient by $M_i^\sigma$ and use the tower identity on the product to obtain this formula. In particular the drift need not be zero. The same statements hold on the stopped fields by their nesting. The density of $P_\sigma$ on any such field is $M_i^\sigma/E_0 T^\sigma$, including at a bounded stopping time, by testing against events in that field.

Let $Z$ be **one** nonnegative integrable observable of the radius $s$ walls, for example the simultaneous excess of B §3.1. It is fixed before all disclosures. For $b>0$ let $A_i$ be the event that $E_0[Z\mid\mathcal H_i]\ge b$ for the first time at $i$. Earlier hits are measurable at $i$, so $A_i\in\mathcal H_i$. The disjoint partition gives
$$
 bP_0\left(\max_{i\le k}E_0[Z\mid\mathcal H_i]\ge b\right)
 \le\sum_i E_0[1_{A_i}E_0[Z\mid\mathcal H_i]]
 =E_0[Z1_{\cup_i A_i}]\le E_0 Z.                                 \tag{1}
$$
No tilted prediction occurs in this maximum. When the mean is zero all the forecasts vanish almost surely. For positive mean take $b=e^{\gamma R}E_0 Z$. The exceptional event is one ordinary event for all signs and prefixes. In particular, starting after the initial disclosures with a *deterministic* bound on the conditional mean would require a separate estimate. Starting before them avoids that step.

At a fresh trial let $(a,b_z,x)=\int w(1,T^\sigma,X)dU$ and $(A_0,B_0,X_0)=\int(a,b_z,x)dz$, with all held plaquettes in $w$. The incoming and child laws are respectively $w/A_0,wT^\sigma/B_0$ and $w/a,wT^\sigma/b_z$, using product probability Haar in their own free variables. At the same physical link $z$ in the prescribed frame the likelihood change is $\ell=\log(b_z/a)-\log(B_0/A_0)$ and the site change is $g=x/a-X_0/A_0$. The actual posterior walls use $\pi^-,\pi$ and $V/N^-,V/N$ of B §3. In particular the two ordinary forecasts of $Z$ are $E_{\pi^-}Z,E_\pi Z$. The cap integration B (8) gives on the event of success
$$
                E_\pi Z\le K_\beta e^{\gamma R} E_0 Z,\qquad
 K_\beta=(24\beta)^3e^{1+24\beta}/c,\qquad c=8/(3\pi^3).          \tag{2}
$$
The estimate at a zero-probability choice of $z$ uses the explicit continuous positive conditional integrals, not a choice of conditional version at an individual null event. All earlier history formulas are required only off a single ordinary null set at the finitely many steps. Fubini with the pinned reference gives the cap argument there for all $z$.

There is another conversion when an exponential $L^1$ tail is unavailable. For $p=\lceil R\rceil$ apply (1) to $Z^p$ and then (2) to its forecast. Conditional Jensen under the **ordinary child** gives
$$
 E_\pi Z\le (K_\beta e^{\gamma R})^{1/p}\|Z\|_{L^p(P_0)}
           \le 2e^\gamma\|Z\|_{L^p(P_0)}                         \tag{3}
$$
eventually, since $\log K_\beta=O_\delta(\log R)$. This uses a different single event. For instance, with the variables of B (7), if
$\max_j(\|a_j\|_{np},\|c_j\|_p)\le u$ in the individual ordinary wall marginals, then the norm on the right is at most $nu(2+e^{A+nu})$. Expand the nonempty subsets of $W$ and apply Hölder to their $p$th powers under the joint law followed by Minkowski. Thus $u=t^2/(16ne^\gamma)$ suffices to have $\zeta\le t^2$ in B (9)–(10) for $t=\min(1,\sqrt{C_*})/(2^{16}\beta R^2)$ and $\alpha_j=\xi_j=t/n$ eventually. The hypotheses on these **moments** are unproved. Equations (1)–(3) do not imply them. Below we avoid applying these bounds to the raw bulk density.

## 2. Simultaneous maximizers for the actual insertions

Use $H=\lfloor R/2\rfloor$, $d=(H+1)^4$, $a_j=|u_j|>0$ and $\epsilon=\operatorname{sgn}u_j$ for the selected coefficient $u_j=\pm32R/c_{h_j}$. In this section $a_j$ is the coupling magnitude, distinct from the excess in B (7). Translate the box origin to zero in a lift. For $x$ in $[0,H]^4$ let
$$
 W_h(x)=8\,\mathrm{Im}(A_x)\cdot\mathrm{Im}(B'_x-B_x),\qquad
 K_j=\sum_x(16-\epsilon W_h(x)).
$$
Here $A$ is $01$, $B$ is $12$ or $23$, and $B'$ is the head's transport of the next time square. This identity follows by the skew trace pairing, see [the raw identity](Aperanton/ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D.lean) and [the two source definitions](Aperanton/WilsonAngularCurrentsAtOnePinnedTrial4D.lean). Thus $K_j\ge0$ and $T_j$ is a constant times $e^{-a_j K_j}$. The constant is $\exp(16a_jd-u_jd\,E_0 W_h(0))$. It cancels only with the matching normalization.

In the cube of vertices $[0,H+1]^4$ choose a unit imaginary quaternion $I$. Take $U_0=1$, $U_1(t)=g_t$ on the first spatial direction with $g_0=1$, $g_{t+1}=-\epsilon(-1)^t I g_t$. For pair $(k,l)=(1,2)$ or $(2,3)$ take $U_l(t,\mathbf x)=((-1)^t I)^{x_k}$. Set all remaining directions to the identity. These prescriptions are compatible on the whole finite cube and commute. In the second pair the direction 2 links are identity. In the first pair the direction 1 links are constant in the spatial coordinates. Therefore at all the required bases $A_x=-\epsilon(-1)^t I$, $B_x=(-1)^t I$, $B'_x=-B_x$. This gives $\epsilon W_h(x)=16$ at every site. There is no periodic seam inside the lifted cube. All external links, including a held record, may remain unchanged.

If all internal links are within angle $\rho\le1$ of this configuration, the three quaternion errors are at most $4\rho,4\rho,6\rho$ for $A,B,B'$ respectively by telescoping unit products and using invariance under inversion. For two unit quaternions $P,Q$,
$$
 1-\mathrm{Im}P\cdot\mathrm{Im}Q
       =(|P-Q|^2+(\mathrm{Re}P)^2+(\mathrm{Re}Q)^2)/2 .
$$
Compare $\epsilon A$ with $B'$ and with $-B$, in each case against the same pure imaginary target. The two losses are bounded by $76\rho^2$ and $48\rho^2$, respectively. Hence $K_j\le1024d\rho^2$ throughout the product cap.

### 2.1 Uniform conditional tail under the tilt

Hold every link outside the internal links of this small cube. The number $m$ of free links satisfies $m\le4(H+2)^4\le64d$. There are at most $6m$ incident plaquettes, so the log oscillation of the Wilson factor is at most $24\beta m$. All other sources are constant in these variables. For $a_j\ge1$ use $\rho=a_j^{-1/2}$. In the denominator integrate the cap of Haar mass at least $(c a_j^{-3/2})^m$. In the numerator use the maximum weight times the tail exponential. Uniformly in the exterior, including after all ordinary or tilted compatibility pins, this gives
$$
 \begin{aligned}
 C_j&=1024d+m(24\beta+\log(1/c)+(3/2)\log a_j),\\
 P_\sigma(K_j\ge(C_j+s')/a_j\mid\text{exterior})&\le e^{-s'}
                 \qquad (s'\ge0).                               \tag{4}
 \end{aligned}
$$
This treats the tilt in its own denominator. Integrate this **conditional** inequality with its own exterior law to obtain it at any coarser exterior conditioning, in particular under each incoming kernel, at every child value and with the radius $s$ wall fixed. All additional data must still miss the small cube. For fixed $n$ and head constants use $s'=d$ and put $B_j=\{K_j\le(C_j+d)/a_j\}$. The threshold is $O_{h_j,\delta}(d\log R/R)$, eventually below $4d$. The complement of $B=\cap_j B_j$ has probability at most $\eta=ne^{-d}$ under the corresponding full tilt, uniformly at those pins. This is a deterministic kernel error at each sign. No ordinary exceptional probability is charged.

### 2.2 Ordinary rarity and a lower bound on bulk conversion cost

If $B_j$ occurs, $\sum_x\epsilon W_h(x)\ge12d$. Since $|W_h(x)|\le16|\mathrm{Im} A_x|$, one has
$$
 \sum_x |1-A_x|^2\ge\sum_x|\mathrm{Im} A_x|^2\ge9d/16.
$$
For the ordinary child take the larger cube of vertices $[-q,H+q]^4$, $q=\lfloor H/8\rfloor$. It contains the electric faces and lies strictly inside the separating wall eventually. Condition on the complement of its internal links. With $b'=H+2q+1$ use the exponential moment bound in B §1.1 for the internal deficit $E$. That proof works for **any** integer side at least two, before specializing the side to $\lceil\beta\rceil+1$. It gives
$$
 P_0(B_j\mid\text{exterior})\le
 \exp\left[-9\beta d/32+768\beta(b')^3+
                  (96+3\log(16/c))(b')^4\right]\le e^{-\beta d/4}
                                                                    \tag{5}
$$
eventually, because $b'=O(H)$ and $\beta\to\infty$. The result holds after fixing the actual wall and stopped prefix or just the trial and prefix. It remains true with arbitrary tilts on **other** boxes outside the larger cube. Under an ordinary joint kernel, applying (5) successively with the other events held gives $P_0(B)\le e^{-n\beta d/4}$ without marginal independence.

In particular for $P,Q$ the true ordinary and tilted probabilities at one such pin on the full free-link space, and $p>1$, Hölder implies
$$
 \left\|\frac{dQ}{dP}\right\|_{L^p(P)}
   \ge (1-\eta)\exp\big((1-1/p)n\beta d/4\big).                   \tag{6}
$$
The same conclusion holds for the incoming pair. This is an actual sign-specific cost, present even for one head. A generic Hölder conversion on the bulk cannot supply an $e^{-\gamma R}$ ordinary budget at fixed $p$ from a comparable tilted rate. Inverting the roles also costs a large factor, since $P(B^c)\ge 1-e^{-n\beta d/4}$ and $Q(B^c)\le\eta$. For $n>0$ this gives $\|dP/dQ\|_{L^p(Q)}\ge(1-e^{-n\beta d/4})\eta^{-(1-1/p)}$. Neither conclusion transfers to the **marginal** density on the exterior wall by a lower bound. Coarsening can remove the distinction completely. There is no counterexample to (51) here.

## 3. Removing the bulk tails at the same trial

Replace $T^\sigma$ by $T^\sigma 1_B$ and use $Q^B$ for its normalized law at the given conditioning. The event $B$ depends on the selected signs and interior links, independently of the fresh trial variable. It has positive conditional probability by (4) when $\eta<1$. The incoming and child masses become $B_0 Q^-(B)$ and $b_z Q_z(B)$ respectively. Thus
$$
 \ell^B=\ell+\log Q_z(B)-\log Q^-(B),\quad
 |\ell^B-\ell|\le-\log(1-\eta),\quad g^B=g .
$$
There is no derivative of the cut indicator here. Differentiate the exterior Wilson weight at the same $z$ with $F=\nabla_z\log w$. This uses bounded derivatives and an integration region independent of $z$. Put $G=\operatorname{Cov}_{w/a}(F,X)$, $L=E_{Q_z}F-E_{w/a}F$, $C=G-L$, and define $L^B,C^B$ by using $Q_z^B$. The conditional mixture of the two sectors under $Q_z$ gives
$$
       \Delta=L-L^B,\qquad |\Delta|\le24\beta\eta,\qquad
       C=C^B-\Delta .                                            \tag{7}
$$
This estimates the complementary part of the **actual signed** current for each pin. It is uniform in the full exterior record and uses neither a lower bound on ordinary sector mass nor a change to the trial denominator.

For an ordinary-wall version of the comparison, use in B (5)
$$
 1+D_{j,\sigma_j}^B(y)=
   \frac{E_0[e^{-a_jK_j}1_{B_j}\mid Y_j=y]}
        {E_0[e^{-a_jK_j}1_{B_j}]}.
$$
The constants from centering cancel as in §2. The exact factorization is **conditional on all walls**, and $V^B=\prod_j(1+D_{j,\sigma_j}^B)$ still has to be divided by $E_\pi V^B$ at the child and by $E_{\pi^-}V^B$ at the parent. For example the former equals
$$
       \frac{b_z Q_z(B)}{a\prod_j E_0[T_j1_{B_j}]} .
$$
In $E_{j,\sigma_j}^B=M_{j,\sigma_j}-D_{j,\sigma_j}^B$ use the original ordinary prediction and center. The two normalized children give exactly B (6)–(9) with these replacements, with the changing-wall covariance and the full product excess $W$ included. In particular one can use the **ordinary** maximum in (1) for the new terminal excess. Neither the quotient under $Q^B$ nor one under $Q$ is used as an ordinary martingale.

There is also a direct comparison of the terminal variables. In the single-box law, (4) gives
$$
 \frac{1+D_{j,\sigma_j}^B(y)}{1+D_{j,\sigma_j}(y)}
 \in [1-e^{-d},(1-e^{-d})^{-1}].
$$
This follows by dividing the two conditional sector probabilities at $y$ and before pinning the wall. By B (1) in the **inner** buffer, $1+D_{j,\sigma_j}(y)\le e^{B_1}$ with $B_1=O(R^3\beta^{2/3})$. Thus uniformly even in the maximum over both signs,
$$
 |D_{j,\sigma_j}^B-D_{j,\sigma_j}|
 =|E_{j,\sigma_j}^B-E_{j,\sigma_j}|
 \le e^{B_1-d}/(1-e^{-d})\le e^{-d/2}                            \tag{8}
$$
eventually. This is one place where the wall cost can be paid. In (7) one does not need even this area allowance. None of the sector estimates restricts the allowed supports of a retained scalar.

### 3.1 Original square, residual list and moving cuts

Retain B §3.3 for the original Taylor tolerance, degree and $\widetilde H=\tilde a^2\tilde b$ computed with the **unrestricted** child. For $D=L,C$ put $U_D=\widetilde J_D/\widetilde H-D$, so $U_C=U_G-U_L$. The two integrated squares at $\rho=\phi^2\widetilde H^2 dz/\int\phi^2\widetilde H^2 dz$ use, respectively,
$$
 \begin{aligned}
 &|L^B|^2+2L^B\cdot(\Delta+U_L)+|\Delta|^2+2\Delta\cdot U_L+|U_L|^2,\\
 &|G|^2+|L^B|^2-2G\cdot L^B
    +2(G-L^B)\cdot(U_G-U_L-\Delta)\\
 &\qquad +|U_G|^2+|U_L|^2-2U_G\cdot U_L
                -2(U_G-U_L)\cdot\Delta+|\Delta|^2 .
 \end{aligned}                                                    \tag{9}
$$
This retains CG418 (11) including the outer shells. No part of $\Delta$ has an independent argument. For $l_*,c_*$ of B (9) with the restricted evidence, both Gram inequalities follow with respective prices $l_*+24\beta\eta+R^{-16}$ and $c_*+24\beta\eta+R^{-16}$ in square-root units. Multiply back by the original $\int\phi^2\widetilde H^2dz$, including the automatic null case. The suprema can differ from pivot to pivot and between channels.

For the original weights $\omega_i=(r_i-R)/R=(R+1-j(i))/R$ and $\omega_i^2$, $N_p\le2304nR^4$, use A (20),(24) as in B (10). For $n>0$,
$$
 \begin{aligned}
 T_* &=48R^2\sqrt{l_*^2+c_*^2}+1152\sqrt2\,\beta R^2ne^{-d},\\
 \mathcal T/\sqrt n&\le T_*+48\sqrt2 R^{-14},\\
 \mathcal P/\sqrt n&\le T_*+
        576\beta R^2\sqrt{4+(2+A_X/\sqrt2)^2}\,b_{\rm err}.
 \end{aligned}                                                    \tag{10}
$$
The empty list costs zero. The second term in $T_*$ is at most $R^{-16}$ eventually and the final term of the last line at most $R^{-14}$, with onset allowed to depend on the tuple and separation. Squaring adds twice the product of the error and the unaffected price as well as the error square. The constants $C_*,\gamma$ and the two head normalizations precede the ordered tuple with repetitions. In particular the tail conditions B (11) or (3) at the stated scales for the restricted evidence would pay $\mathcal P/\sqrt n\le\sqrt{C_*}-(48\sqrt2+1)R^{-14}$ eventually. No bound of that strength for $l_*,c_*$ is asserted.

Return to the unrestricted currents by (7) **before** applying CG418 (43)–(45). The likelihood motion uses $\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$ and the ordinary increment uses $(x-d_x)/(aR_0(h,z))-(X_0-d_{X_0})/(A_0R_0(h))$. Subtract the corrected likelihood. Keep the single ordinary lower failure $M_c e^{-4v_c}$ and the square-root motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$ with $M_c\le n(4R+1)^4$, $v_c=6\lfloor R/8\rfloor^4$. The ordinary event in §1 has cost at most $e^{-\gamma R}$ simultaneously for all signs. The deterministic removal and restoration in (7) use no part of this event.

**Remaining scalar.** One exact way to state what is left of the tilted term is to add an independent uniform random variable $U$ to the single-box ordinary law. Take the event $B_j\cap\{U\le e^{-a_jK_j}\}$. Its conditional probability given the wall, divided by its unconditional probability, is $1+D_{j,\sigma_j}^B$. The event is very rare by (5). That does not bound the variation of this *relative* prediction when the ordinary wall moves. Conversely even large bulk moments in (6) do not force that variation. The missing estimate in this approach concerns the two local relative predictions and their signed differences from the ordinary site predictions, with the simultaneous supports priced by B (7). The physical sector bounds remove only their tails in **core energy**, not their tails in **wall prediction**. No failure of Wilson persistence or continuum conclusion follows.
