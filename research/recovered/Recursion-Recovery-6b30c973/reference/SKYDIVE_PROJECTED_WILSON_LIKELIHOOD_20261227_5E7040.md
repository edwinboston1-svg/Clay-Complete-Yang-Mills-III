# III/master · Projected Wilson likelihoods for the two electric–magnetic heads

**2026-12-27 UTC. Additive paper analysis at master source pin `5e7040d8ae8044bde37dc08cda7834367deaab93`.** This continues [6C4C54](SKYDIVE_WILSON_E112_E123_TILTS_20261227_6C4C54.md) §§2, 4–7 and [D7269D](SKYDIVE_WIRED_JOINT_ANNULUS_20261227_D7269D.md) §§1–5. The file 6C4C54 is at the III root. Its SHA-256 is `4553ABDD2B774EE7930F92D8C98AA97D410538ED713F795AADEEE3EC38B2CD59`. Source locations below are relative to `LEAN/aperanton/Aperanton/` unless qualified.

**Result in brief.** At a fixed positive fraction, the signed test is equivalent, up to fixed changes of constants, to a test of projected means and relative entropies on events of probability down to $e^{-\kappa R}$. This gives a bounded range of log probabilities to test even though the sign-dependent tilt itself grows with $R$. There is an exact outer-boundary factor for separated tuples. The signed test forces linear exponential control at $R^5$ and an additional inverse-likelihood bound. A Wilson calculation with two free links shows why a comparison that keeps a source link visible can fail exponentially. The required annulus hides both links.

**Status.** S denotes source inspection. P denotes a proof here on finite probability spaces or finite boxes with continuous link variables, including implications with stated hypotheses. O marks missing Wilson estimates. There was no new Lean check. The event test, the shell comparison and the two-link example are paper arguments.

## 1. S · Observable, schedule and exact target of the comparison

| Key | File and lines | Use |
|---|---|---|
| End | `EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean` 1216–1218, 1610–1615, 1655–1667, 1732–1741 | `su2_complete_of_cold_schedule_on_scalar_loop_rows` selects the binary choices before the specified $T,T'$. It assumes the joint hypothesis on the wired $T'$ with its wired exponent. |
| Rows | `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` 220–224, 249–255, 309–316, 329–335, 369–381, 714–757 | Head selection, `wiredExponent` and `idcRawField_loopChannel`. |
| Head | `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` 162–178, 209–223, 456–464, 4696–4708 and `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758 | Transport, subtraction, loop list, multiplier and power. |
| Law | `LatticeGaugeModel4D.lean` 469–472, 499–503, 566–571, 604–611, 1412–1413 and `EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D.lean` 107–111 | Fundamental character, orientations, links and positive sign of the action. |
| UV | `UVCompositeOperatorLocalization4D.lean` 369–374, 501–508, 522–527, 925–944, 2424–2444 | `ballLinkPred`, normalized patched conditional, `annulusCondCentred` and floor. |
| Box | `MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean` 342–352, 367–375, 507–511 | `coreSum`, `coreOsc`, `card_mul_annulusCondCentred`, core size. |
| Joint | `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` 124–137, 174–185, 235–251, 461–482, 704–716, 766–794 | `jointExcessVar`, normalization and derivative signs, locality, `coreBoxAt`, `boxTilt`, `JointExcessVarianceHyp`. |
| Tower | `FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean` 312–358, 826–846 and `SubExpMGFFourLayerMasterWeld4D.lean` 1646–1723 | Existential annulus clause, pointwise route to it, and `mcJointWeibull_shell_and_e0prime_of_annulus_mgf`. |

Write $P$ for the probability and also for expectation. On the periodic four-dimensional box the law is
$$
 P(dU)=\frac{\exp(\beta\sum_p\operatorname{Re\,tr} U_p)}
 {\int\exp(\beta\sum_p\operatorname{Re\,tr} U_p)\prod_e dU_e}\prod_e dU_e
$$
with probability Haar on SU(2) at each link and six positive faces per site. The trace of the identity is **2**. For $(1,k,l)=(1,1,2),(1,2,3)$ take $A=U_{01}(x)$, $B=U_{kl}(x)$ and $C=U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}$. With imaginary quaternion coordinates in bold, the head field is
$$
 E(x)=-\operatorname{Re\,tr}[(A-A^{-1})(C-C^{-1}-B+B^{-1})]
     =8\mathbf a\cdot(\mathbf c-\mathbf b).
$$
See also `ClayCompleteJaffeWittenTarget4D.lean` 307–309, 539–543. Thus $|E|\le16$. At late cutoffs the wired $a^5$ cancels $a^{-5}$ and the switched-on field is $\psi(x)=E(x)-\mu$, $\mu=P E(0)$. Translation invariance centers every site. Do not assume $\mu=0$ or recenter it separately in each ball.

Fix the schedule, $\ell>0$, $M\ge1$, $K(m)\ge m$, and the other End inputs. At level $m$ use
$$
 a=\ell/(2^m M),\quad N=2^{1+K(m)+m}M,\quad R=\lfloor\delta/(16a)\rfloor,\quad
 \beta=b+c_1m\log 2+c_1(51/121)\log(b/c_1+m\log 2)+e_m .
$$
Here $c_1>0$, $b\ge2c_1$, $e_m\ge-c_1$, $e_m\to0$. See `SignedWilsonIntervals4D.lean` 125–128, `TwoLoopRescaledSchedule4D.lean` 144–153, 246–264, 439–456 and `EndTheoremOfSU2WithThreeTowerCarriesAndTheRemainingConjunctsOfTheNamedTower4D.lean` 240–251. The swap condition of `ColdSchedule` is a separate hypothesis. For **each fixed** $\delta>0$, eventually $R\ge4$, $N>8R+8$, $4\mid N$, $0<\beta\le N$, $\beta=\Theta_\delta(\log R)$ and $\beta/R\to0$. Nothing takes $\delta$ to zero before this onset.

For an ordered tuple of the two heads allow arbitrary length, repetitions and mixtures. Write $z_i$ for its sites. Require $a\,d_\infty(z_i,z_j)\ge\delta/3$ for distinct slots, hence $d_\infty\ge16R/3\ge4R+5$ eventually. With integer $0\le r<R$, let $Q_{ir,W}$ integrate links based at distance at most $R+r$ from $z_i$, patching the exterior from $W$. A bar denotes **exactly** $R^{-1}\sum_{r=0}^{R-1}$, with the same radius index for all slots. Define
$$
\begin{aligned}
 Y_i&=z_i+\{0,\dots,\lfloor R/2\rfloor\}^4,& d&=(\lfloor R/2\rfloor+1)^4,\\
 C_i&=\sum_{y\in Y_i}\psi_i(y),& A_i&=\overline{Q_{ir,W}\psi_i(z_i)},&
 O_i&=d A_i-\overline{Q_{ir,W} C_i},\\
 u_i&=\varepsilon_i\sigma_i,\quad \sigma_i=32R/c_{h_i},&
 S&=\sum_i u_i C_i,& X&=d\sum_i u_i\psi_i(z_i).
\end{aligned}
$$
Here $C_i$ is called $H_i$ in 6C4C54. We reserve $H$ for the linear response. The field at $y$ reads bases in $y+\{0,1\}^4$, including the transported face. The entire core is inside the smallest ball. Under
$$
 dP_t=e^{tS}dP/(P e^{tS}),\qquad
 dQ_{ir,W;t}= e^{tu_i C_i}dQ_{ir,W}/(Q_{ir,W}e^{tu_i C_i})
$$
write
$$
 J_r(t)=\sum_i u_i^2\operatorname{Var}_{Q_{ir,W;t}} C_i-\operatorname{Var}_{P_t} S,\qquad
 B_\varepsilon=\sum_i u_i O_i-\overline{\int_0^1(1-t)J_r(t)\,dt}.
 \tag{1}
$$
The second variance includes the signed cross terms under the simultaneous tilt.

**Fractional test, a paper hypothesis.** Choose $c_{112},c_{123},\lambda,\gamma,r_*>0$, $D\ge1$ before all lists and separations. For every $n\ge1$, list $h$ and $0<\delta\le r_*$ there exist $C_{n,h,\delta}\ge0$ and $m_0$ such that for every $m\ge m_0$ and every separated placement there exists one measurable $G$ with
$$
 P(G^c)\le C_{n,h,\delta}e^{-\gamma R},\qquad
 P[1_G e^{\lambda B_\varepsilon}]\le D^n\quad\text{for every }\varepsilon\in\{-1,1\}^n .
 \tag{2}
$$
$G$ can depend on the placement and level. It is common across signs, radii and $t$. Multiplication by $\lambda$ is **outside** (1). In particular the physical source at $t=1$ is still $u_i$. Joint 766–794 assumes $J_r(t)\ge-n C_v$ pointwise on the event at every allowed source, radius and $t$, plus a bound on the exponential of $\sum_i\sigma_i|O_i|$ and the exceptional probability, for **all** tower labels. Integration gives (2) in this sector with $\lambda=1$ and per-slot constant at most $\max(1,e^{C_v/2}D_{\rm Joint})$. No reverse implication is used.

## 2. P · Common base, actual derivative and normalization

Let $\mathcal F_r$ be the exterior of the **union** of the radius $R+r$ balls. The algebras decrease with $r$. No plaquette meets two interiors, so the conditional given $\mathcal F_r$ factors by the product Haar density. Put
$$
 h_r=P[X\mid\mathcal F_r],\quad H=\bar h=d\sum_i u_i A_i,\quad
 F_r(t)=\log P[e^{tS}\mid\mathcal F_r]-\log P e^{tS}.
$$
The first logarithm is $\sum_i\log Q_{ir,W}e^{tu_i C_i}$. At finite cutoff all variables are bounded and conditional denominators positive. Differentiation gives $F'_r(0)=P[S\mid\mathcal F_r]$, $F''_r(t)=J_r(t)$, $F_r(0)=0$. In particular
$$
 H-\overline{F'_r(0)}=\sum_i u_i O_i,\qquad B_\varepsilon=H-\overline{F_r(1)} .
 \tag{3}
$$
$H$ is the linear response of a **site** source $X$, generally different from the derivative for the **core** source $S$. Joint 235–251 differentiates the opposite difference and obtains $-J_r$. `MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D.lean` 339–349, `torusTiltMean_jointExcessVar`, averages under $P_t$. Its negative variance identity alone gives no exponential estimate under $P$ on $G$.

Set $P_r=P|_{\mathcal F_r}$ and $Q_r=P_1|_{\mathcal F_r}$. The density $f_r=e^{F_r(1)}=dQ_r/dP_r$ can be lifted to the whole configuration space by setting $d\widehat Q_r=f_r\,dP$. This keeps the base conditional inside the balls. The lift agrees with $P_1$ on $\mathcal F_r$. It generally differs from $P_1$ on interior tests. All lifted densities are $\mathcal F_0$ measurable. In particular $P f_r=1$ and $P[f_r\mid\mathcal F_s]=f_s$ for $s\ge r$. One may integrate on the full space even for a $G$ that is not exterior measurable. Projection of the indicator would then require its conditional weight.

For nonnegative weights summing to one write $W_f=\prod f_r^{\alpha_r}$, $\bar F=\log W_f$, $Z=P W_f$. For (3) use $\alpha_r=1/R$. Hölder and Jensen give
$$
 0<Z\le1,\qquad
 -\log Z\le -P\bar F=\sum_r\alpha_r D_{\rm KL}(P_r\Vert Q_r).
$$
With $d\bar Q=W_f\,dP/Z$, the **exact** slack is $D_{\rm KL}(P\Vert\bar Q)$. More generally for any probability $\rho\ll P$ of finite entropy,
$$
 \sum_r\alpha_r D_{\rm KL}(\rho\Vert\widehat Q_r)
 =D_{\rm KL}(\rho\Vert\bar Q)-\log Z.
$$
These follow by inserting the densities. Thus $-\log Z$ is the minimum average divergence to the **lifts**. For $\rho=P$ the lift divergence equals the marginal one. The reverse orientation is essential. At these finite Wilson cutoffs the entropies of the displayed reference pairs are finite. Section 7 gives a crude $O(n\beta R^3)$ price. That can grow.

Write $M_H=P e^H$ and $dQ_H=e^H dP/M_H$. Then
$$
 \bar F=\log(d\bar Q/dP)+\log Z,\qquad
 P[1_G e^{\lambda B_\varepsilon}]
  =(M_H/Z)^\lambda P[1_G(dQ_H/d\bar Q)^\lambda].
 \tag{4}
$$
For one normalized exterior log-density $F$ the same formula has $Z=1$, as proposed. It is an identity of expectations under **$P$**. Changing the expectation on the right to $\bar Q$ requires the weight $Z/W_f$. Changing to $Q_H$ requires $M_H e^{-H}$. A Rényi divergence between $Q_H$ and $\bar Q$ alone does not supply this weighted integral. The exact price allowed for the last expectation is $D^n(Z/M_H)^\lambda$. The quantities $M_H,Z$ use the full space even on a restricted event. Truncating the reference laws changes those constants.

**Checks on $Z$.** With uniform $P$ on two points and the two interchanged probabilities $(1-\epsilon,\epsilon)$, equal weights give $Z=2\sqrt{\epsilon(1-\epsilon)}$, as stated. Generally those two densities cannot be successive projections of one normalized source on nested algebras. Here is a nested check. Let $P(A)=e^{-R}$, $S=R^2 1_A$, $X=S-P S$, reveal $A$ at $r=0$ and reveal no information for $1\le r<R$. Then $f_0=e^S/P e^S$ and $f_r=1$ thereafter. Hence
$$
 Z=(1-e^{-R}+1)(1-e^{-R}+e^{R^2-R})^{-1/R}\sim 2e^{1-R}.
$$
On $A^c$, $W_f/Z\to1/2$ although $W_f^{-s}\to\infty$ for every fixed $s>0$. The averaged score $H=X/R$ has bounded two-sided exponential moments at fixed exponents below 1. Thus even nesting and these precise weights allow a large normalization loss. This is a finite toy, with an immaterial constant shift available to center $S$.

## 3. P · What two signs force and what separate Hölder estimates spend

For each vector $\varepsilon$ use its actual $W_\varepsilon=W_f$. Inverting the signs changes $H$ to $-H$ and uses $P_{-1}$ in place of $P_1$. In general $W_{-\varepsilon}\ne W_\varepsilon^{-1}$. Under (2) put $q=\lambda/(1+\lambda)$, $s=\lambda/(2+\lambda)$. Then
$$
 P[1_G e^{qH}]\le D^{n/(1+\lambda)},\qquad
 P[1_G W_\varepsilon^{-s}]\le D^{2n/(2+\lambda)} .
 \tag{5}
$$
For the first, apply Hölder to $(e^{\lambda B_\varepsilon})^{q/\lambda}W_\varepsilon^q$ using $P W_\varepsilon\le1$. For the second use
$$
 W_\varepsilon^{-s}=(e^{\lambda B_\varepsilon}e^{\lambda B_{-\varepsilon}})^{s/\lambda} W_{-\varepsilon}^s,\qquad 2s/\lambda+s=1 .
$$
Conversely bounds $A_0^n,B_0^n$ on the two expressions on the left of (5) for some fixed $q,s>0$, for all signs on the same event, suffice by Hölder at $\lambda'=qs/(q+s)$ with $D'=A_0^{\lambda'/q}B_0^{\lambda'/s}$. This equivalence allows a **fixed** change of fraction. It keeps the original source strengths. It also gives $Z\ge P(G)^{1+1/s}B_0^{-n/s}$ by Hölder.

Maximize the first exponential in (5) over signs **after** taking the individual estimates and sum over the $2^n$ possible signs. Since $d\sigma_i\ge 2R^5/c_{h_i}$,
$$
 P\left[1_G\exp\left(\sum_i 2qR^5 |A_i|/c_{h_i}\right)\right]\le (2D^{1/(1+\lambda)})^n.
 \tag{6}
$$
This gives the witnesses $Y_i^{\rm Tower}=2qR^5 |A_i|/c_{h_i}$, $L_i=1$, $c'_i=c_{h_i}/(2q)$ for these lists. Integrability follows from finite-cutoff continuity and boundedness before the measurable restriction. Thus any proof of (2) already pays the projected $R^5$ scale, plus the second bound in (5). An arbitrary higher Weibull order in Tower need not imply these bounds.

For $0<\lambda<1$ the proposed sufficient test is valid, including with the event retained. For $v=\lambda/(1-\lambda)$ it reads
$$
 P[1_G e^{\lambda B_\varepsilon}]\le
 (P[1_G e^H])^\lambda(P[1_G W_\varepsilon^{-v}])^{1-\lambda}
 \le (P[1_G e^H])^\lambda
 \left(\sum_r\alpha_r P[1_G f_r^{-v}]\right)^{1-\lambda}.
$$
The second step is pointwise weighted AM–GM. The unrestricted last expectations are $\exp(v D_{1+v}(P_r\Vert Q_r))$ with the usual Rényi convention. Two costs can be unnecessary.

* Take $S=X=\pm R$ equally, only the first radius revealing $X$. Then $H=X/R$, $\bar F=(X-\log\cosh R)/R$ and $B=\log\cosh R/R$ for either sign. The term $P f_0^{-v}/R=(\cosh R)^v\cosh(vR)/R$ diverges. No exceptional set of exponentially small mass removes a half-space.
* Let every exterior see $X=\pm\sqrt R$ with probability $e^{-a_0\sqrt R}/2$ each and zero otherwise, $0<\lambda<a_0<1$. Take a separate centered core source independent of the exterior, hence $W_f=1$. Both fractional moments stay bounded whereas $P e^H$ diverges. This distinguishes a site score from a core score and shows why the strength-one factor in (4) cannot be assumed bounded separately.

## 4. P · One origin, the outer price and exact transfer to every tuple length

Fix one head and the origin. For $\omega$ outside the ball of radius $2R+1$ let $P_*^\omega$ be the normalized conditional on that ball. Evaluate the functions below on patched configurations. Write $P_*$ when $\omega$ is fixed, and define for **each** $u=\pm32R/c_h$
$$
\begin{aligned}
 Z_r(W)&=Q_{r,W}e^{uC},& \ell_u&=\overline{\log Z_r},\\
 a_u(\omega)&=\log P_*^\omega e^{uC},& b_u&=\sup_{\omega'}a_u(\omega'),\\
 H_u&=ud\,\overline{Q_{r,W}\psi(0)},&
 D_u&=H_u+b_u-\ell_u .
\end{aligned}
\tag{7}
$$
Here $C$ denotes the centered core sum. Its deterministic centering shifts $a,b,\ell$ equally. The global centering in $H_u$ remains. By `NestedBallConditionalTowerLaw4D.lean` 145–153, `ballCondExpect_tower`, $P_*Z_r=e^{a_u}$ at every exterior for this continuous input. Thus $f_{r,*}=Z_r e^{-a_u}$ is the lifted density of the restriction of $e^{uC-a_u}P_*$ to the revealed part of the outer ball. It uses the **conditional base** $P_*$ and all the inner radii. Putting $W_*=\prod_r f_{r,*}^{1/R}$ gives
$$
 D_u=H_u-\log W_*+b_u-a_u,\quad
 P_*[1_g e^{\lambda D_u}]
 =e^{\lambda(b_u-a_u)}(M_{H,*}/Z_*)^\lambda
 P_*[1_g(dQ_{H,*}/d\bar Q_*)^\lambda].
 \tag{8}
$$
Here $Z_*=P_*W_*$, $M_{H,*}=P_*e^{H_u}$, and the two densities relative to $P_*$ are $e^{H_u}/M_{H,*}$ and $W_*/Z_*$. If one centers $H_u$ at $P_*H_u=ud\,P_*\psi(0)$ in a shell argument, one must add this value back. It need not vanish.

**One-origin test.** Choose $c_h,\lambda,\gamma,r_*,D$ with the same restrictions as (2). For each $h$ and each fixed $0<\delta\le r_*$ choose $C_{h,\delta}\ge0$ and an onset. At every later level require a measurable origin event $g=g_{h,\delta,m}$ reading only links in the outer ball, common to both signs, with
$$
 P(g^c)\le C_{h,\delta}e^{-\gamma R},\qquad
 \forall\omega,\ \forall u=\pm32R/c_h,\quad P_*^\omega[1_g e^{\lambda D_u}]\le D .
 \tag{9}
$$
The complement is measured under the original $P$. A bound almost surely in $\omega$ suffices. For the stated local indicator and explicit kernel the integrand apart from that indicator is continuous and bounded at each cutoff, and the indicator reads only integration variables. Dominated convergence and the positive denominator give continuity of the integral in $\omega$. Full support gives the upgrade for this version. Arbitrary conditional versions have only an almost sure meaning.

**Why (9) works.** Joint 461–474 gives a padding of two for a plaquette reading the ball. Since $R+r\le2R-1$, all dependence of $Z_r$ and the site expectation lies inside radius $2R+1$ after canceling exterior-only terms. See also `DisjointAnnulusJointWeibullMGF4D.lean` 330–342. Translate the events to get $g_i$. For disjoint outer balls the product expectation of nonnegative local factors is bounded by the product of their uniform conditional bounds by successive conditioning. The other factors are exterior measurable at each step. This is the mechanism in the same file 243–263, `ymExpect4D_disjoint_balls_measurable_bdd_prod_le`. Apply it first to $e^{u_i C_i-b_i}$ to get $\log P e^S\le\sum_i b_i$, then to $1_{g_i}e^{\lambda D_i}$. Equation (3) implies $B_\varepsilon\le\sum_i D_i$. Take $G=\cap_i g_i$, $C_{n,h,\delta}=\sum_i C_{h_i,\delta}$ and the maximum of the finitely many onsets and the geometry onset. This proves (2) with no loss depending on $n$ in $\lambda$.

**Exact alternative avoiding a worst exterior.** The stronger separation $d_\infty\ge4R+5$ ensures that no plaquette meets two outer balls. Given the exterior of their union, with marginal $\nu$, the interiors are then conditionally independent. Write $a_i=a_{u_i}(\omega)$ and $K_i(\omega)=P_{*,i}^\omega[1_{g_i}\exp(\lambda(H_i-\ell_i+a_i))]$, using $H_i=u_i d A_i$. Then
$$
 \frac{d\nu_S}{d\nu}=\exp F_{\rm out}
 =\frac{\exp(\sum_i a_i)}{\nu\exp(\sum_i a_i)},\qquad
 P[1_G e^{\lambda B_\varepsilon}]=
 \nu\left[e^{-\lambda F_{\rm out}}\prod_i K_i\right].
 \tag{10}
$$
Indeed $\nu\exp(\sum a_i)=P e^S$, and the remaining factors separate on the fibers. $\nu_S$ is the exterior marginal of the **same** $P_1$. This is an exact test for translated product events. A uniform $K_i\le D_1$ together with $D_{1+\lambda}(\nu\Vert\nu_S)\le C n$ gives $D=D_1 e^{\lambda C}$. The weighted product in (10) is the weaker sufficient input. Dropping $b-a$ from (8) without paying for $F_{\rm out}$ misses this factor. Under (9), $K_i\le D e^{-\lambda(b_i-a_i)}$, and (10) agrees with the product proof.

## 5. P · A finite range of entropy tests for the signed object

All logarithms are natural. Write $\rho_r=\rho|_{\mathcal F_r}$. At fixed cutoff, for $P(G)>0$,
$$
 \log P[1_G e^{\lambda B_\varepsilon}]
 =\sup_{\rho\ll P,\ \rho(G)=1}
 \left\{\lambda\rho H+
 \lambda\overline{D_{\rm KL}(\rho_r\Vert Q_r)-D_{\rm KL}(\rho_r\Vert P_r)}
 -D_{\rm KL}(\rho\Vert P)\right\}.
 \tag{11}
$$
Take finite-entropy trials. This follows by subtracting the nonnegative divergence to the density proportional to $1_G e^{\lambda B_\varepsilon}$, which attains equality, and inserting (3). The base and the tilt have not been interchanged. On a fiber replace $P,Q_r,H$ by $P_*,Q_{r,*},H_u$ and add $\lambda(b_u-a_u)$, where $Q_{r,*}$ is the marginal with density $f_{r,*}$.

### A smaller family of trials with a fixed loss in exponent

The following **global test is equivalent to (2) for some fixed positive constants** at the same $c_h,r_*$. There is no good set to construct in the hypothesis of this test. Choose $A_0\ge0$, $L,\kappa>0$ before the lists and separations. At all sufficiently late levels for each $n,h,\delta$, uniformly over separated placements and signs, for every event $T\in\mathcal F_0$ with $p=P(T)\ge e^{-\kappa R}$ and $\rho=P(\cdot\mid T)$, require
$$
 \rho H+\overline{D_{\rm KL}(\rho_r\Vert Q_r)}
 \le A_0 n+L\log(1/p).
 \tag{12}
$$
It suffices to check the upper level events of $B_\varepsilon$ of those probabilities. On the left an equivalent signed version subtracts $\overline{D_{\rm KL}(\rho_r\Vert P_r)}$, giving precisely $\rho B_\varepsilon$. This subtraction costs at most $\log(1/p)$ by conditional Jensen applied to the density $1_T/p$. In both versions the radius average is outside the marginal divergences.

**Necessity.** From $|E|\le16$, $|\psi|\le32$ one gets $|H|\le32V$, $|F_r(1)|\le64V$ and $|B_\varepsilon|\le96V$ with $V=d\sum_i|u_i|=O_c(nR^5)$. Let $0<\kappa<\gamma$. Conditional on $T$, the contribution to the upper mean from $G^c$ is at most $96V C_{n,h,\delta}e^{-(\gamma-\kappa)R}$, eventually $\le n$ in exactly the allowed order. On $G$,
$$
 \rho(1_G B_\varepsilon)
 \le \lambda^{-1}\log\rho e^{\lambda 1_G B_\varepsilon}
 \le \lambda^{-1}\log(1+D^n/p).
$$
Thus one can use $A_0=1+\log(2D)/\lambda$, $L=1+1/\lambda$. No regularity of $G$ beyond measurability is needed.

**Sufficiency.** For $T=\{B_\varepsilon>A_0 n+t\}$, $0\le t\le L\kappa R$, if $p\ge e^{-\kappa R}$ then (12) forces $p\le e^{-t/L}$. For smaller $p$ this upper bound already holds. Delete the events with $t=L\kappa R$ for all $2^n$ signs. Their union costs at most $2^n e^{-\kappa R}$ and the remaining $G$ is common. Integrating the upper tail gives
$$
 P[1_G e^{\lambda' B_\varepsilon}]\le e^{\lambda' A_0 n}/(1-\lambda' L)
 \quad(0<\lambda'<1/L).
$$
Absorb the last factor into the per-slot constant. This proof permits a smaller $\gamma$ and a smaller fixed fraction. It requires simultaneous tests down to the indicated probability at each cutoff. A fixed event followed by a cutoff limit does not suffice.

**Fiber version.** In the order of (9), with the same allowed initial local event $g$, take all $T\subseteq g$ on the patched ball with $p=P_*^\omega(T)\ge e^{-\kappa R}$, $\rho=P_*^\omega(\cdot\mid T)$. Require
$$
 \rho H_u+b_u-a_u(\omega)+\overline{D_{\rm KL}(\rho_r\Vert Q_{r,*})}
 \le A_0+L\log(1/p) .
 \tag{13}
$$
Use restrictions to the parts revealed at each radius. From (9) Jensen on $T$ and data processing give (13) with $A_0=\log D/\lambda$, $L=1+1/\lambda$, even without the probability floor. Conversely apply the preceding tail proof to $g\cap\{D_u>A_0+t\}$. Shrink $g$ by removing both tails above $A_0+L\kappa R$. The new event is still local since $D_u$ in (7) depends only on the ball. The extra probability is at most $2e^{-\kappa R}$ after averaging over $\omega$. This gives (9) at $\lambda'<1/L$ with $D'=e^{\lambda'A_0}/(1-\lambda'L)$, $\gamma'=\min(\gamma,\kappa)$ and coefficient $C_{h,\delta}+2$. A choice $g=\Omega$ is sufficient but stronger. A globally small exceptional probability alone would not permit dropping $g$ in the necessity direction on every fiber.

**Cost of this reduction.** In (12) the trial $T=\Omega$ reads the mean reverse KL, since $P H=0$. Requiring (12) for the indicated rarer events is materially stronger. Using both signs on the same $T$ forces $|\rho H|\le A_0 n+L\log(1/p)$, since both divergences are nonnegative. The same holds locally for $|\rho H_u|$ in (13), where also $b_u-a_u\ge0$. These are bounds on the conditional **site** response of order $(1+\log(1/p))/R^5$ at one origin. The tail reduction does not remove that price. Event conditionings of mass at least $e^{-\kappa R}$ are a restricted family of laws. General densities of entropy $\le\kappa R$ can still place some mass on vastly rarer sets.

### Exceptional sets and a finite test of the entropy direction

The original Tower witness and (2) only control the integral **on $G$** under the original torus law, with $P(G^c)$ separately bounded. In the proof of (12) the deleted region is exactly where at least one $B_\varepsilon>A_0 n+L\kappa R$. On its complement all signs have the integrated bound just proved. This constructs an admissible event for (2) and hence (6). It does not construct the pointwise variance event of Joint. For (13) the fiber tests use the actual conditional laws and the final exclusion is costed under $P$. Coefficients depending on $n,h,\delta$ and the choice of a smaller common positive decay exponent are allowed for Tower. A theorem with a prescribed exponent or prescribed constants needs its own comparison.

The rare-atom diagnostic is correct for $0<p_0\le1$. Mass $p_0\epsilon$ at height $a/\epsilon$, zero elsewhere, has every conditional average on mass $\ge p_0$ at most $a$, but contributes $p_0\epsilon e^{sa/\epsilon}$ to the full exponential. Even with a polynomial cutoff envelope one can put mass $e^{-2\kappa R}$ at height $R^2$. Its averages above the probability floor $e^{-\kappa R}$ tend to zero and its unrestricted exponential diverges. No estimate here integrates the deleted tail at the target exponent.

Similarly, set $p=n^{-2}$ and let $f=e^{-n}$ on an atom of mass $p$, $(1-p e^{-n})/(1-p)$ elsewhere. Then $0\le D_{\rm KL}(P\Vert fP)\le pn$, while $P f^{-s}\ge p e^{sn}$. A stronger nested example tests **both signs under one interior law**. Let every exterior reveal the same rare bit $A$ with $p=e^{-\sqrt R}$. Given $A$ choose a symmetric interior variable $S=\pm1$. Given $A^c$ choose $\pm R$ each with probability $1/(2R^2)$ and zero otherwise. Set $X=S$. Both conditional means vanish and both variances are 1. The zero-tilt variance difference vanishes. The conditional partitions for either sign are $\cosh 1$ and $1+(\cosh R-1)/R^2$. After division by their $P$ mean, $f_r$ on $A$ is of order $R^2 e^{-R}$ and on $A^c$ tends to 1. All $f_r$ coincide, so $Z=1$. Both KL orientations tend to zero, bounded respectively by $O(pR)$ and $O(p)$, and $H=0$. Every allowed deletion leaves at least $p/2$ on $A$ eventually. The restricted signed exponential diverges at every fixed positive fraction. This is a probability model, with no inference of failure for the Wilson annulus.

## 6. P · The smallest radius and the joint projected increments

**Smallest-radius reduction.** At fixed $\varepsilon$ write $B_r=h_r-\log f_r$. The same tilt and nested observations give
$$
 B_r\le P[B_0\mid\mathcal F_r],\qquad
 e^{\lambda B_\varepsilon}\le\overline{P[e^{\lambda B_0}\mid\mathcal F_r]} .
 \tag{14}
$$
Use convexity of $-\log$, then of the exponential. This keeps the signed response together. It also gives $P f_r^{-v}\le P f_0^{-v}$ and $D_{\rm KL}(P_r\Vert Q_r)\le D_{\rm KL}(P_0\Vert Q_0)$. Neither comparison reverses. The first toy in §3 has $B_0=\log\cosh R$ on every configuration, while $B_\varepsilon=(\log\cosh R)/R$. The smallest-radius route is a valid, strictly stronger sufficient test even without splitting Hölder factors.

**Repair with an exceptional set.** A restricted estimate at radius zero cannot simply be inserted on the right of (14). Suppose its common event is $G_0$, $P(G_0^c)\le C e^{-\gamma R}$ and $P[1_{G_0} e^{\lambda B_0}]\le D^n$ for each sign. Put $p_r=P[1_{G_0^c}\mid\mathcal F_r]$ and $G'=\{\bar p\le e^{-\gamma R/2}\}$. Markov gives $P((G')^c)\le C e^{-\gamma R/2}$. On $G'$,
$$
 B_\varepsilon\le \overline{P[1_{G_0}B_0\mid\mathcal F_r]}+96V e^{-\gamma R/2}.
$$
Thus by Jensen on the **truncated score**, $P[1_{G'}e^{\lambda B_\varepsilon}]\le e^{96\lambda V e^{-\gamma R/2}}(D^n+1)$, at most $(2e^\lambda D)^n$ eventually. Intersecting with $G_0$ if desired only adds its exceptional probability. This gives no unrestricted estimate.

The same proof works in (9) with $B_0$ replaced by $u d Q_{0,W}\psi(0)+b_u-\log Z_0$ and conditional base $P_*^\omega$. The deterministic envelope is $96d|u|$. Use the inner kernel to compute $p_r=Q_{r,W}1_{g_0^c}$ for a common **local** $g_0$. These functions remain local by cancellation of exterior-only plaquettes. They are the conditional probabilities on the patched ball and integrate globally to $P(g_0^c)$ by disintegration. Therefore the exceptional estimate is needed only globally. Jensen on each fiber gives the uniform conditional bound on the new event. The tower property for measurable indicators here follows by finite product integration, extending the continuous version cited in §4.

**A shell test preserving the cancellation.** Adjoin $\mathcal F_R$ equal to the exterior of the radius $2R+1$ balls, and $\mathcal F_{R+1}$ trivial. Define $h_r,f_r$ there by the same conditional prescriptions, $h_{R+1}=0$, $f_{R+1}=1$. Expose information in the order $R,R-1,\ldots,0$. Put
$$
 w_r=\min(1,(r+1)/R),\quad
 U_r=h_r-h_{r+1}-\log(f_r/f_{r+1}),\quad
 k_r=\log P[e^{\lambda w_r U_r}\mid\mathcal F_{r+1}] .
$$
Counting contributions gives $B_\varepsilon=\sum_{r=0}^R w_r U_r$ and successive conditioning gives
$$
 P\exp\left(\lambda B_\varepsilon-\sum_r k_r\right)=1.
$$
Indeed each factor $\exp(\lambda w_r U_r-k_r)$ has conditional mean 1 given $\mathcal F_{r+1}$, and all earlier exposed factors are measurable there. There is no independence assumption. For the one-step conditional laws $p_r^0,p_r^1$ of the newly revealed links given the preceding observations under $P,P_1$, the likelihood is $f_r/f_{r+1}$. The $h$ increment has conditional mean zero. Writing $p_{r,v}$ for $p_r^0$ reweighted and normalized by $e^{vU_r}$ gives the exact price
$$
 k_r=\lambda w_r D_{\rm KL}(p_r^0\Vert p_r^1)+
 \int_0^{\lambda w_r}(\lambda w_r-v)\operatorname{Var}_{p_{r,v}}(U_r)\,dv .
 \tag{15}
$$
This follows by differentiating the conditional log moment. The variance contains the covariance of the score with the **log likelihood increment** with coefficient $-2$. No absolute sum of the two bulk variances is used. On a common $G$ a pathwise $\sum k_r\le Cn$ suffices. More weakly $P[1_G e^{a_0\sum k_r}]\le e^{Cn}$ for a fixed $a_0>0$ suffices at fraction $\lambda a_0/(1+a_0)$ by Hölder with the compensated exponential.

For (9) start at the fixed exterior, omit the global step $r=R$ and use $f_{r,*}$ with $f_{R,*}=1$, $h_R=ud\,P_*\psi(0)$. The price to upper bound is
$\lambda(h_R+b_u-a_u)+\sum_{r<R} k_{r,*}$.
This endpoint contains the outer mean and the outer loss. The shell KL alone controls only drift. The residual variance integral under its own biased step law is open.

**S · Related estimates.** `AnnulusMeanIncrementDecomposition4D.lean` 175–186 uses an outer mean at $2R$ and weights $(r+1)/R$. Here the last jump to $2R+1$ simply groups the outer part. `ReverseMartingaleShellMGF4D.lean` 486–499, 537–554 takes a covering radius, all real sources and exteriors and a conditional sub-Gaussian hypothesis on the **linear** increments. Lines 947–971 specialize the cutoff test to `plaqCubeCellField`. Neither statement estimates (15). `LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D.lean` 195–204, 314–332, 495–513 uses positive normalized bounded trial densities against the Gibbs base with KL below $c_{\rm low} R^4$ and a hypothesized $R^{-4}$ pairing. It does not give (12) for these sources. `RelativeCovarianceTestsAndInformationOfSeparatedWilsonPins4D.lean` 37–49, 229–241 tests nonnegative functions of pins on a pair of three-dimensional configurations under weight $w$. There is no identification there with this four-dimensional projected tilt.

## 7. P/O · A conditional cross-ratio route on the actual Wilson law

**New source during this audit.** Root 2880 on master, `2e9b5851c26239739e96b5b042df8ea6800d6760`, `TheMixedDifferenceOfAWeightPassesToTheNextLevelWithTheFactorOneAcrossARingOfBlocks4D.lean`, here called Ring, supplies a useful comparison structure. Lines 426–430, 458–464, 571–573, 631–638, 653–661, 678–688 define the ring integral and state the gauge, support and four-point requirements. Lines 812–817, 845–851 give `RingDensity.ratio` and `RingDensity.cov`. Lines 992–1002 retain cutoff errors, including weighted errors. Lines 1122–1139, `abs_log_integrals_fourPoint_le`, require retained fractions in **four** integrals and give $c+b+2\eta$. The held-weight and chart specializations at 1307–1319, 1529–1554 have extra hypotheses. The following is a paper use of the four-point structure. It does not assume that a held coarse field is the Wilson annulus law.

### 7.1 The two exterior tests

At one origin write $\mathcal E$ for all links outside radius $R$ and $\mathcal O\subseteq\mathcal E$ for those outside $2R+1$, using these names for the generated sigma fields. Choose a cutoff $0\le\chi\le1$, $P\chi>0$. Define $P^\chi=\chi P/P\chi$. Write $A_u=e^{uC}$ throughout this section. The following are sufficient tests under the **original** Wilson base, with possibly different cutoffs $\chi_s,\chi_t$ for the site and core.

1. For every bounded nonnegative $\mathcal E$-measurable $B$, require
$$
 |\operatorname{Cov}_{P^{\chi_s}}(\psi(0),B)|
 \le (e^{\eta_s}-1) P^{\chi_s}|\psi(0)|\,P^{\chi_s}B .
 \tag{16}
$$
2. For $B$ as above, bounded nonnegative $\mathcal O$-measurable $B'$ and **each** source $u$, require
$$
 P[\chi_t A_u B']\,P[\chi_t B]
 \le e^{\eta_t}P[\chi_t B']\,P[\chi_t A_u B].
 \tag{17}
$$
The direction is upper for the outer tested mean, lower for the inner tested mean. Only this orientation is needed.

To see the cross-ratio mechanism, integrate the collar of the cut weight and call the remaining mass $K(x,y)$ on inside and outside variables against their respective Haar measures. Assume $K(x,y)K(x',y')\le e^\eta K(x,y')K(x',y)$ at all arguments, or product almost everywhere. Multiply by $A_u(x)B'(y)B(y')$ and integrate to get (17) with **one** $\eta$. This avoids two separate comparisons with the unconditional mean. With one outside test set to 1, swapping the roles of the two inside copies gives the opposite bound. Apply the resulting two-sided product comparison to the positive and negative parts of $\psi$ and use $1-e^{-\eta}\le e^\eta-1$ for (16). There is no division by a possibly zero ring mass.

**Matching Ring.** For an ordinary link split this is just Fubini. To use Ring in tree coordinates take $N_f=N$, $N_c=N/2$, choose inside blocks containing the bases of all the source links, with inside plus ring contained in the radius $R$ ball. Such room exists eventually since those bases are within $\lfloor R/2\rfloor+1$, and two-site blocks enlarge this by at most one. See `LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D.lean` 757–770 and `OneRungTwoExteriorsClosedFormAtFlatRing4D.lean` 104–110. For the site use only its own support if desired. Use $D=$ Wilson Boltzmann weight times the cutoff, invariant under the gauge subgroup fixing the coarse corners. The trace observables and $A_u$ are gauge invariant and read the indicated blocks in tree gauge, since tree links there are fixed to identity. Arbitrary exterior testers need not be invariant. Average each tester over the subgroup using probability Haar. All integrals with the invariant inside functions and $D$ are unchanged by change of variables. The average is still a function only of the original exterior links since the transformation at fixed group elements uses only the transformed link itself and endpoint group elements. In tree gauge its value therefore depends only on non-tree links outside the chosen blocks. Ring 458–464 applied to each invariant integrand now gives the integral comparison above, with exterior oscillation allowance zero. This reasoning requires the **cut density itself** to have the stated invariance. No assumption that general exterior indicators are gauge invariant is permissible.

### 7.2 Quantitative sufficient prices

For both heads choose constants $K_s,K_t\ge0$, $0<\zeta\le1$, $\gamma,r_*,c_h>0$ before $\delta$ and the cutoff. For every allowed fixed $\delta$, at all sufficiently late levels assume (16)–(17) and
$$
\begin{aligned}
 q_j=P(1-\chi_j)&\le C_{h,\delta} e^{-\gamma R}\quad(j=s,t),\\
 e^{\eta_s}-1&\le K_s\beta/R^5,\qquad 0\le\eta_t\le K_t,\\
 \operatorname*{ess\,sup}_{\omega}P_*^\omega[\chi_t A_u]
 &\ge \zeta\, e^{b_u}\qquad (u=\pm32R/c_h).
\end{aligned}
\tag{18}
$$
Use $\eta_s\ge0$. The last condition only asks for the indicated supremum of a cut integral. Uniform retention $P_*^\omega[\chi_t A_u]/P_*^\omega A_u\ge\zeta$ for almost every exterior suffices because the uncut integral is continuous with full exterior support. It is a retention cost under the **actual growing tilted conditional law**. The two ordinary small-loss bounds can be relaxed as the proof indicates.

**Proof of (9) under (16)–(18).** Put $p_j=P[\chi_j\mid\mathcal E]$. Testing (16) on events gives the bound on the cut conditional mean $P[\chi_s\psi\mid\mathcal E]/p_s$ wherever $p_s>0$. Since $P\psi=0$,
$$
 |Q_{0,W}\psi(0)|
 \le\frac{(e^{\eta_s}-1) P|\psi(0)|+32q_s}{1-q_s}+32(1-p_s)
 \quad P\text{-a.s.}
 \tag{19}
$$
Indeed the removed part has magnitude at most $32(1-p_s)$ and $|P^{\chi_s}\psi|\le32q_s/(1-q_s)$. The formula also bounds the case $p_s=0$. Below we check $P|\psi|\le384 C_*/\beta$ with $C_*=8+6\log50$. On $1-p_s\le R^{-5}$, $q_s\le\min(1/2,R^{-5})$, the right side is at most $(768 C_* K_s+96)R^{-5}$. The exceptional probability is at most $R^5q_s$ once the deterministic bound holds.

For (17), test first against arbitrary $B'$ and then $B$. Equivalently take the essential supremum of the outer **cut normalized** conditional mean
$$
 L_*=\operatorname*{ess\,sup}_{P[\chi_t\mid\mathcal O]>0}
       \frac{P[\chi_t A_u\mid\mathcal O]}{P[\chi_t\mid\mathcal O]} .
$$
It is at least $\zeta e^{b_u}$ by (18), since each denominator is at most 1. Approximate this supremum by testing its upper level sets, which have positive cut mass. Then (17) for all $B$ gives
$$
 Z_0\ge P[\chi_t A_u\mid\mathcal E]\ge e^{-\eta_t} L_* p_t
 \quad P\text{-a.s.}
$$
Consequently $b_u-\log Z_0\le K_t+\log(2/\zeta)$ on $p_t\ge1/2$, losing at most $2q_t$ probability. This comparison keeps the same large partition in numerator and denominator. It requires no uniform control of the unprojected likelihood moment.

Since $d|u|\le32R^5/c_h$, take $g_0$ to be the event that for both signs
$$
 ud\,Q_{0,W}\psi(0)+b_u-\log Z_0
 \le (32/c_h)(768C_*K_s+96)+K_t+\log(2/\zeta).
 \tag{20}
$$
This event reads only the outer ball even if the proof cutoffs were global. Its complement has $P$ mass at most $R^5q_s+2q_t$ for shared cutoffs, eventually bounded by a constant times $e^{-\gamma R/2}$. For separate sign cutoffs sum their costs. Equation (20) holds by definition on $g_0$ at every patched field. The exceptional-set repair in §6 gives (9), for instance with $\lambda=1$ and final decay exponent $\gamma/4$. Sections 4 and 3 give all separated lists. The proof only used control of the two displayed bad probabilities and the deterministic $q_s$ in (19). No positivity assertion at a null conditioning point was used to construct the event.

**O · Actual price.** Taking both cutoffs equal to 1 pays retention exactly. The unsupplied estimates are $O(\beta R^{-5})$ relative error for the centered site test and an $O(1)$ log comparison for the whole core at both source signs. A single uncut cross-ratio of order $\beta/R^5$ for a ring around the whole core suffices for both tests, but is stronger. Neither an ordinary averaged KL estimate nor a cross-ratio only for a different pinned or held law gives these tests. With cutoffs the final line of (18) is a separate risk quantified in §8. These conditions are sufficient. The event tests (12)–(13) state a less restrictive target.

## 8. P · Independent checks on the Wilson constants and a cost of cutting

### Bulk bounds and the source window

For $D_p=2-\operatorname{Re\,tr}U_p$ we have $|\mathbf q|^2\le D_p$ for the face quaternion. Hence $|E|\le8D_{01}+4D_{kl}+4D_{kl,+0}$. Magnetic faces appear at most twice in the cores, electric faces at most once. At $4\mid N$, $0\le\beta\le N$, `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` 61, 75–79, 109, 146–160, 440–444, `joint_moment`, bounds the log moment of a sum of distinct deficits at $\beta/48$ by $C_*/6$ times their number. Taking up to three faces per site gives
$$
 \log P e^{b_0 U}\le C_* nd/2,\quad b_0=\beta/384,\quad
 U=\sum_i\sum_{y\in Y_i}|E_i(y)| .
$$
The single-site version and centering give $P|\psi|\le 384 C_*/\beta$. This pays the absolute factor in (19). It alone gives no such relative covariance.

For $s=R+r$ at most $6[(2s+3)^4-(2s-1)^4]$ crossing plaquettes have bases in the shell from $s-1$ excluded to $s+1$ included. Each action term changes by at most $4\beta$ under an exterior change. Normalizing doubles the cost. Consequently
$$
 |F_r(t)|\le n w_R,\qquad
 w_R=48\beta[(4R+1)^4-(4R-3)^4]
$$
uniformly in real $t$. Indeed compare inner densities at any two exteriors and then average one exterior. The source is interior and the inequality is for positive integrands. This also bounds $|b_u-\log Z_r|$ for one slot by nesting. For the larger radius $2R+1$ itself use $48\beta[(4R+5)^4-(4R+1)^4]$ per ball. No use of the smaller shell count for the larger ball is necessary.

Set $T=\sum_i u_i\sum_{Y_i}E_i$, $K_\nu(t)=\log\nu e^{tT}$ for $\nu=P$ or the product of the inner conditionals at any frozen exterior. The same bounds apply to products of the outer conditionals with the larger shell count. For the inner ones,
$$
 |K_\nu'(0)|\le \sigma_{\max}L_0/b_0,\quad
 L_0=n(C_*d/2+w_R),\quad
 |K_\nu'(0)|/V=O_c(1/\beta+1/R).
$$
This follows by Jensen and the comparison for $e^{b_0 U}$. The constants use only the two fixed head prices. Subtracting the deterministic centering in $S$ changes the first derivative but leaves the likelihood and curvature unchanged.

For an explicit extremizer on the one-step enlargement of each core use diagonal angles
$$
 \theta_0=0,\quad \theta_1=-(-1)^{x_0}\pi/4,\quad
 \theta_l=-\varepsilon_i(-1)^{x_0}\pi x_k/2
$$
and zero elsewhere in direction space. Use lifted local lattice coordinates. Electric, magnetic and next-time magnetic angles are $(-1)^{x_0}(\pi/2)(1,-\varepsilon_i,\varepsilon_i)$, including $k=1$. Thus $E_i=16\varepsilon_i$. Disjoint cores allow independent choices of the pattern, without assuming probabilistic independence. For $t<0$ flip all pattern signs.

The support count in 6C4C54 §5.2 can be stated more precisely. There are **three** four-link faces per summand, one electric and two magnetic. The transport link is already in the electric face. The bound of 12 distinct links per site stands. Under operator perturbations $\le\rho\le1$ one real trace of length $k$ changes by at most $2k\rho$, hence the four length-ten and four length-eight traces cost at most $144\rho$. Haar mass of such a ball is at least $b_H\rho^3$ with $b_H=8/(3\pi^3)$ by integrating $(2/\pi)\sin^2 x$ from 0 to $\rho$ and using $\sin x\ge 2x/\pi$. Each one-link density is at least $e^{-24\beta}$ against Haar, since six faces contribute in $[-12\beta,12\beta]$. Iterated conditioning therefore gives the uniform estimate
$$
 (16-144\rho)|t|V-12nd[24\beta+\log(1/b_H)+3\log(1/\rho)]
 \le K_\nu(t)\le16|t|V .
 \tag{21}
$$
In particular $\rho=1/R$ gives $K_\nu(t)/V\to16|t|$ for each fixed $t$, uniformly on compact $t$ intervals in value. The slopes at zero tend to zero after division by $V$. Differentiating the limiting cusp at zero is invalid. For fixed $t>0$ the slopes divided by $V$ tend to 16 by convex secants. The integrated positive curvature is $K_\nu(1)-K'_\nu(0)=(16+o(1))V$ for both conditional and global laws. It is the **difference** in (1) that needs control.

More precisely, put $t_0=b_0/(2\sigma_{\max})$. The interval $[0,t_0]$ contributes at most $2L_0/t_0=o(V)$ to $\int(1-t)K_\nu''(t)dt$ by the secant between $t_0,2t_0$ and $|K_\nu'(0)|$ above. For $t_1=L(1+\beta+\log R)/\sigma_{\min}<1$, (21) and the secant from zero bound the contribution on $[t_1,1]$ by
$$
 144V/R+12nd[24\beta+\log(1/b_H)+3\log R]/t_1 .
$$
Choose $L$ large first and then $m$ large at fixed $\delta$. This is $O(1/R+1/L)V$. Fixed bounded sources and pointwise limits at fixed $t>0$ both miss the moving window. The calculation concerns integrated curvature, with no assertion about pointwise convergence of $K''_\nu$.

**An obstruction on the actual Wilson ball fibers.** Before projection onto the exterior, let $L_\nu=e^S/\nu e^S$ on the interior. Then for each fixed $v>0$
$$
 \log\nu L_\nu^{-v}=v K_\nu(1)+K_\nu(-v)=(32v+o(1))V .
$$
Even on a set of $\nu$ mass tending to one, the log inverse moment is at least $(16v-o(1))V$ since $\nu|T|/V=o(1)$ by the same bound on $U$. This shows the cost of replacing an exterior inverse moment by a full one, including for every $Q_{r,W}$. It is consistent with the much smaller boundary estimate for the projected ratio.

**Which cutoff can retain a fixed amount?** If a one-head cutoff $\chi$ vanishes unless $\varepsilon\sum_Y E\le(16-\Delta)d$ with fixed $\Delta>0$, then uniformly in the outer exterior,
$$
 \log\frac{P_*[\chi e^{uC}]}{P_*e^{uC}}
 \le -(\Delta-144/R)d|u|+12d[24\beta+\log(1/b_H)+3\log R].
 \tag{22}
$$
Use (21) for the denominator and the support bound above for the numerator. Zero numerator has log $-\infty$. The right side is eventually $\le-\Delta d|u|/2$. Hence even the supremum retention in (18) fails for this design. For example $\chi=1_{\{|\sum_Y E|\le 8d\}}$ costs at most $\exp(C_*d/2-8b_0d)$ in removed **base** probability by the charge bound, yet loses almost the entire tilted integral for both signs. A single event of overwhelming ordinary probability can have tilted probability tending to zero. Under an exterior-only exclusion $T\in\mathcal F_0$ the crude estimate is $P_1(T)\le\min(1,e^{nw_R}P(T))$, also insufficient at $P(T)\asymp e^{-\gamma R}$. For arbitrary full events the analogous envelope is $e^{64V}P(T)$. Neither Tower nor (2) asks for tilted smallness of the complement. Any ratio proof using such smallness must derive it for its own tests.

### Two-link fluctuation at zero source

Recheck $e=(x+\hat1,0)$ and $f=(x+\hat0+\hat l,k)$. Their $l$ coordinates differ, so no $(0,k)$ face sees both. Given all others, $A,C$ are independent rotations or inversions of the free quaternions and $B$ is fixed. Each of their densities on $S^3$ is proportional to $\exp(v\cdot q)$ with $|v|\le12\beta$ from six traces. Take a spatial quaternion direction perpendicular to both spatial coefficients. Each corresponding coordinate $s$ has even slice density proportional to $\sqrt{1-s^2}\int_{S^2}e^{\sqrt{1-s^2}v\cdot y}dy$ in the perpendicular space. The maximum is at 0 by pairing opposite $y$. The ratio to the maximum is at least $\sqrt{1-s^2} e^{-|v|s^2}$, at least $1/2$ for $|s|\le1/(2\sqrt{1+|v|})$. Thus its density is bounded by $2\sqrt{1+12\beta}$. Each magnitude exceeds $b_*=1/(8\sqrt{1+12\beta})$ with probability at least $1/2$.

Given magnitudes and perpendicular components the signs are independent fair bits. Their product has coefficient $8|s_1s_2|$. Holding the first bit fixed, the two values differ by $16|s_1s_2|$. Thus for any shift fixed by the complement of the pair,
$$
 h_*=8b_*^2=\frac1{8(1+12\beta)},\quad
 P(|E(x)-\text{shift}|\ge h_*\mid\text{others})\ge1/8,\qquad
 \operatorname{Var}(E(x)\mid\text{others})\ge h_*^2/4 .
$$
For the variance use orthogonality of the product bit and the probability $1/4$ of both magnitudes reaching $b_*$. Only the translate at $x$ reads both links. The other possible base reading $e$ is $x+\hat1$ and misses $f$, even at $k=1$. A maximal packing at mutual sup distance at least 4 covers the core by radius-three cubes, giving at least $d/7^4$ pairs. No face or head hits two pairs. The product-bit contributions add in variance after freezing the other links. This recovers the core lower bound $d h_*^2/(4\cdot7^4)$ at **zero source**. It makes no lower bound on the projected conditional mean.

## 9. P · A projected Wilson fiber on which the wrong observation fails

There is an explicit microscopic example with a nontrivial projection, in addition to the full-fiber test in §8. Use one head at $x=0$, freeze all links except
$$
 e=(\hat1,0),\qquad f'=(\hat0,l),
$$
and first set the frozen ones to identity. This uses the **other** inverse leg of the upper magnetic face. A common $(0,l)$ plaquette is impossible because the 1 coordinates differ. Let the quaternions of $e,f'$ be $X_e=(x_0,\mathbf x)$ and $Y=(y_0,\mathbf y)$. The pair law is a product with each density $e^{z q_0}/\mathcal W(z)$ against probability Haar, $z=12\beta$ and $\mathcal W(v)=\int e^{v q_0}dq$. All six staples of each are identity.

At the origin $A=X_e^{-1}$, $B=1$, $C=Y^{-1}$. At $\hat1$ the electric face uses $e$ but both magnetic faces are identity. All other electric faces are identity because $l\ne1$. Thus the uncentered core sum for **either** head on this fiber is exactly $8\mathbf x\cdot\mathbf y$. Any global centering cancels from a normalized likelihood. Reveal $Y$ and integrate $X_e$. The uncentered conditional site mean is zero and the projected likelihood is
$$
 L(Y)=\frac{J(Y)}{E_Y J(Y)},\qquad
 J(Y)=\frac{\mathcal W(\sqrt{z^2+64u^2|\mathbf y|^2})}{\mathcal W(z)} .
 \tag{23}
$$
This follows by rotating the four-dimensional linear coefficient. Both signs give the same $L$.

For $v\ge0$, $\mathcal W(v)\asymp e^v(1+v)^{-3/2}$ with absolute constants. Use the angular integral $(2/\pi)\int_0^\pi e^{v\cos t}\sin^2t\,dt$, the upper bounds $\sin t\le t$, $1-\cos t\ge 2t^2/\pi^2$, and the interval $0\le t\le (1+v)^{-1/2}$ for the lower bound. Along the actual schedule $z\to\infty$, $z=o(|u|)$, so
$$
 \frac{\log J(Y)}{|u|}=8|\mathbf y|+o(1)\ \text{uniformly},\qquad
 \frac{\log E_Y J(Y)}{|u|}\longrightarrow 8.
$$
For the second equality the upper bound is immediate. Every fixed band $|\mathbf y|>1-\epsilon$ costs at worst $e^{-2z}$ times its positive Haar mass. Take $m\to\infty$ before $\epsilon\downarrow0$. Under the base, $|\mathbf y|\to0$ in probability by concentration at $y_0=1$. Thus $\log L/|u|\to-8$ in base probability and
$$
 \lim_{m\to\infty}\frac{\log E_Y L^{-v}}{|u|}=8v\qquad(v>0).
$$
For the upper bound use $J\ge1$ by symmetry of $\mathbf x$. For the lower bound restrict to typical $Y$. Forward moments $E_Y L^p$ for $p>1$ also diverge. The tilted law puts probability tending to one on $|\mathbf y|>1/2$ by the exponential comparison, while the base probability there tends to zero. Apply Hölder to that event. On the other hand every **fixed** source in place of $u$ gives $\log J\to0$ uniformly by the Lipschitz bound $|(\log\mathcal W)'|\le1$ and $z\to\infty$. This directly tests the source/cutoff interchange.

**Neighborhoods and signs.** The exact identity exterior can have zero probability. Constrain only the frozen links in faces touching the pair and in head summands reading the pair to operator distance $\rho=R^{-2}$ of identity. There are at most $36+24\cdot12=324$ such links, since each link can occur at at most 12 translates of a fixed head. Terms independent of the pair cancel from the likelihood. For a frozen background in this cylinder the unnormalized action of the pair changes by at most $12\cdot6\beta\rho=72\beta\rho$, by telescoping the other three links per face. The log normalized density, and also the conditional density of $X_e$ given $Y$, change by at most $144\beta\rho$ each. The uncentered source involving the pair changes by at most $24\cdot144|u|\rho$. Hence the projected log likelihood differs from (23) by at most
$$
 2(144\beta+3456|u|)\rho=o(1)
$$
for each sign, by comparing numerator and denominator separately after dropping the constant terms. The cylinder has original Wilson mass at least $(b_H\rho^3 e^{-24\beta})^{324}$ by successive conditioning. At fixed $\delta$ this lower bound decays at worst polynomially in $R$. On it the conditional mass of $|\mathbf y|\le1/4$ tends to one uniformly. Both log likelihoods there are $\le-(6-o(1))|u|$. Whatever the global centering or small perturbation of the projected site mean, one of the two signed linear terms is nonnegative. Summing the two restricted signed exponentials therefore costs at least the surviving cylinder-and-band mass times $e^{(6-o(1))\lambda|u|}$, divergent even after deletion of $C e^{-\gamma R}$ mass. This last statement compares the **fiber-normalized** likelihoods for the observation just specified.

**Scope of the obstruction.** Revealing the upper magnetic link while integrating its electric partner is an actual Wilson conditional calculation. Both are hidden at every admissible annulus radius. The example rules out a general projection-insensitive inference, including a claimed bound uniform over such microscopic observations. It supplies no bad annulus exterior. In particular a one-link identity with a fixed magnetic marker cannot be promoted to a typical macroscopic boundary without a conditioning argument.

## 10. Handoff, source evidence and remaining verification

**Half-Bit comparison.** The reported smallest-radius idea has the precise sufficient form (14) for the simultaneous tilt and all signs. The two-state check at $R=2$ has $f_0=e^{\pm2}/\cosh 2$, $f_1=1$, $H=\pm1$, $Z=\cosh(1)/\sqrt{\cosh 2}$ and signed cost $\frac12\log\cosh 2$. At the first radius alone the cost is $\log\cosh 2$. The family in §3 proves the gap between the two tests can grow without bound. The truncation in §6 is needed if the smallest-radius hypothesis holds only off an exceptional set.

The exact cutoff in (22) with $\Delta=8$ reads **interior** data. On every exterior there are neighborhoods of the identity field and of the extremizing pattern of positive conditional probability, giving opposite indicator values. Thus this cutoff cannot agree almost surely with an $\mathcal F_0$ event. If a proposed good event only measures exterior data, use $P_1(G^c)=P[1_{G^c} f_0]$ for $G\in\mathcal F_0$, or its fiber analogue. For any nonnegative cutoff $\chi$ the exact upper-law check is $P_*^\omega[\chi e^{uC}]/P_*^\omega e^{uC}$. Ordinary small loss does not imply fixed retention. Even for an exterior event, a sufficient extra condition for tilted smallness would be $P f_0^p\le e^{C n}$ for a fixed $p>1$, giving $P_1(G^c)\le e^{Cn/p}P(G^c)^{1-1/p}$. This is a forward moment, distinct from the inverse moment in (5). The proof of (14) with truncation spends only ordinary mass. A four-point comparison after cutting may require retention, as in (18). I could verify the reported reduction independently but had no matching specification of Half-Bit's event or numerical cross-ratio bound to certify a transfer. The obstruction and matching formulas were sent directly for comparison. No identification of the two events is assumed.

**S · Verification record.** The base Lean modules are at the first pin. Ring and its records are at the second. The second pin added Ring as the only change under `LEAN/aperanton/Aperanton/` between those pins. In `LEAN/aperanton/Aperanton.lean` see imports 625, 641, 643, 694, 829, 1690, 1824, 2314 and the new line 2880. In `LEAN/aperanton/Probes/<stem>/Axioms_<stem>.out`, using each cited module stem, the archived reports for Joint 16–18, Charge (the local exponential control module) 28–30, Disjoint 10–12, Nested 8–10, Reverse 20–22, End 41–43, FourLayer 22–24 and Ring 55–57, 112–117, 136–138, 142–144 list `propext`, `Classical.choice` and `Quot.sound` for the corresponding declarations. The archived `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/build_set1224jb.verdict.txt` 1–7 records a successful module build, import elaboration and probe. These are records of checks of the Lean declarations with their hypotheses. I did not run a build or a probe.

**P · Controls.** I independently enumerated plaquette and head supports on the offset stencil $[-2,2]^4$ for both heads and both pairs $(e,f),(e,f')$. Each chosen link occurs in six faces, no face contains the pair and only the translate at zero reads both. For $(e,f')$ the electric terms can occur only at $0,\hat1$. On that stencil the diagonal angles in units of $\pi/4$ yielded the two parity triples $\pm(2,-2\varepsilon,2\varepsilon)$ for both heads. As a numerical sanity check, the two sides of (4) in the first §3 example at $\lambda=1/2$, $R=2,4,8,16,32$ agreed to within $3\cdot10^{-16}$ in absolute value. The identities and bounds above are analytic. These small controls are not Wilson simulations.

| Status | Decision for III/master |
|---|---|
| P | (12) is an event test equivalent to the fractional goal up to fixed constant changes. (13) does the same for the stronger local version with allowed local events. Equations (8) and (10) specify which normalized measures to compare. |
| P, conditional | For the one-origin route it suffices to verify (16)–(18) at the smallest radius, or to control the single signed budget (15) with its endpoint. A tilted-retention proof is only needed for routes using it. The $2R+1$ labels and $4R+5$ separation give the explicit tuple extension. |
| O | For the proposed ring route, first test the **uncut** full Wilson core-to-exterior ratio (17) at both $u=\pm32R/c_h$ and the site covariance (16) with $e^{\eta_s}-1=O(\beta/R^5)$. If a cutoff is needed, measure both losses using (18). Equation (22) excludes a cutoff forcing a fixed shortfall from the maximizing core. Neither the sign-aware event test nor these uniform ring prices have been proved here for the actual annulus. |
| O | End 800–805, 852–864 accepts the full Tower bound on $T'$ lower in the proof. These two representatives leave the other labels and their mixed lists to be supplied or reduced with the separate tower hypotheses. End 1662–1667 still assumes the pointwise Joint input. A new assembly would require a separate checked implication with the owners. No conclusion about a continuum gap follows from this note. |
