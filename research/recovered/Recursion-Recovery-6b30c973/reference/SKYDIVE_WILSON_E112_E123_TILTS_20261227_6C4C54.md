# III/master · The Wilson electric–magnetic heads at growing source

**2026-12-27 UTC · Additive paper note following `SKYDIVE_WIRED_JOINT_ANNULUS_20261227_D7269D.md`.** Source pin `6c4c545e25164cce46b03d97f9df0d40daef19b7` on master. S means inspected Lean statement or definition. P means proved on paper below. O marks a remaining estimate. All module filenames below are relative to `LEAN/aperanton/Aperanton/`.

## 1. Findings and decision for integration

* **P · Actual joint bound.** For every separated tuple drawn from $E_{112},E_{123}$, including repetitions and mixtures, the centered annulus means $A_i$ satisfy
$$
 P\exp\!\left(\frac{\beta}{384}\sum_i |A_i|\right)
 \le \exp\!\left[(8+6\log 50)n\right].
 \tag{1}
$$
The schedule and eventual finite-volume conditions are in §2. Here $P$ is expectation under the actual unmodified finite-volume SU(2) Wilson law. The constants are independent of volume, order and placement. This controls the scale $\beta$, leaving a factor of order $R^5/\beta$ for the required linear exponential scale. The notation $P f$ always means integration of $f$.
* **P · A sharp obstruction to losing the projection.** Already at one slot the microscopic field has absolute fluctuation at least $1/[8(1+12\beta)]$ with probability at least $1/8$, even conditional on the complement of two particular links. This rules out taking absolute moments of the microscopic field in place of those of the conditional mean. It leaves cancellation inside the conditional mean open.
* **P · The positive terms of the actual signed test are large.** For $u_i=\pm32R/c_i$ with fixed $c_i>0$, put $d=(\lfloor R/2\rfloor+1)^4$ and $V=d\sum_i|u_i|$. Each of the two nonnegative integrated variances in the signed comparison equals $(16+o(1))V$, uniformly in the conditioning field and radius. The part at bounded source magnitude is $o(V)$. The exterior log likelihood ratio has an unconditional boundary bound of order $n\beta R^3$. These statements do not estimate the signed remainder by a constant per slot.
* **O · What would suffice.** Section 7 gives an exact identity and a one-origin conditional test for the signed estimate. Only a fixed positive fraction of the signed exponent is needed for the existential linear annulus clause. I obtain a vanishing fraction of order $\beta/R^5$. End still requires its original pointwise hypothesis. No proof of either full Wilson input is claimed.

### Source key

| Key | Module |
|---|---|
| End | `EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean` |
| Rows | `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` |
| Heads | `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` |
| Raw | `ClayCompleteJaffeWittenTarget4D.lean` |
| Lat | `LatticeGaugeModel4D.lean` |
| Charge | `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` |
| UV | `UVCompositeOperatorLocalization4D.lean` |
| Box | `MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean` |
| Joint | `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` |
| Mean | `MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D.lean` |
| Collars | `DisjointAnnulusJointWeibullMGF4D.lean` |

## 2. S · The actual observable, laws and binders

**Carrier and normalization.** End 1216–1218, `ClayYangMillsDefs.lean` 988–994, Lat 334–342, 469–472, 1412–1413 and `EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D.lean` 107–111 identify the representation and character. There is no factor $1/2$ in $\chi=\operatorname{Re}\operatorname{tr}$ (`SU2StapledNormalizer4D.lean` 378, Charge 61, 75–79). Lat 499–503, 566–571, 604–611 uses six positive plaquettes per site and
$$
 dP=Z^{-1}\exp\!\left(\beta\sum_p\chi(U_p)\right)\prod_e dU_e,
 \qquad dU_e=\text{probability Haar}.
$$
For $(j,k,l)=(1,1,2)$ or $(1,2,3)$ write $A=U_{0j}(x)$, $B=U_{kl}(x)$ and $C=U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}$, with the orientation of Raw 307–309, 539–543. Write an SU(2) matrix as $q_0 I+i\mathbf q\cdot\boldsymbol{\sigma}$ with real unit quaternion coordinates. The actual field is
$$
 E(x)=-\operatorname{Re}\operatorname{tr}[(A-A^{-1})(C-C^{-1}-B+B^{-1})]
     =8\mathbf a\cdot(\mathbf c-\mathbf b),\qquad |E|\le16.
 \tag{2}
$$
Only the magnetic plaquette moves. Heads 162–178, 209–223, 456–471 identifies the transported remainder with the loop combination and gives reflection **evenness**. The head has one trace, ten directed steps and switch at most 16. Rows 220–224, 249–255, 309–316, 329–335, 369–381, 714–757, Heads 4696–4708 and `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758 give power 5 and multiplier $a^{-5}$. Thus after the switch the raw variable is exactly $\psi(x)=E(x)-\mu$ with $\mu=P E(0)$. The extra $a^5$ in `idcRawField` has canceled. Translation invariance gives $P\psi(x)=0$. No assertion $\mu=0$ is used. The exponent 4 from engineering dimension would miss one power.

**Cutoff.** Fix the schedule and wired rows of End 1610–1667, 1732–1741. In this note only the following geometry and coupling properties are needed. For $\ell>0$, $M\in\mathbb N_{>0}$, $K(m)\ge m$, use
$$
 a=\ell/(2^m M),\quad N=2^{1+K(m)+m}M,\quad
 \beta=\beta_m=\mathrm{twoLoopBetaSchedule}(\mathrm{SU2Group},L_2,b,e,m).
$$
At each fixed $0<\delta\le r_*$ let $R=\lfloor\delta/(16a)\rfloor$. The cold schedule implies $\beta_m\to\infty$, $\beta_m=O(m+1)$ by its linear plus logarithmic formula and $e_m\to0$. In particular $\beta/R\to0$. See `SignedWilsonIntervals4D.lean` 125–128, `TwoLoopRescaledSchedule4D.lean` 144–153, 246–264, 439–461 and `EndTheoremOfSU2WithThreeTowerCarriesAndTheRemainingConjunctsOfTheNamedTower4D.lean` 240–251. Eventually $4\mid N$, $0<\beta\le N$, $N>8R+8$, $R\ge4$. No limiting passage at fixed $N$, or identification of two choices of $K$, is used.

**Balls and averages.** For $n\ge1$ and any ordered list $h_i$ of the two heads choose sites with $a\,d_\infty(z_i,z_k)\ge\delta/3$ for $i\ne k$. Eventually distances are at least $4R+3$ by UV 2424–2444. Write $Q_{ir,W}$ for the Wilson conditional on links based within periodic sup distance $R+r$ of $z_i$, $0\le r<R$ integer, all directions, exterior fixed at $W$. The numerator uses patched links and the denominator the full conditional partition (UV 369–374, 385–397, 501–508, 522–527). Bars denote the arithmetic average of the $R$ radii. Set
$$
 A_i=\overline{Q_{ir,W}\psi_i(z_i)},\quad
 Y_i=z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4,\quad
 H_i^0=\sum_{y\in Y_i}E_i(y),\quad H_i=H_i^0-d\mu_i,\quad
 O_i=d A_i-\overline{Q_{ir,W}H_i}.
$$
Here $Y_i$ denotes the core set only. By UV 925–944, Box 342–352, 367–375, 507–511 and Joint 477–482 these are `annulusCondCentred`, `coreBoxAt`, `coreSum` and `coreOsc`. Each $E_i(y)$ reads link bases in $y+\{0,1\}^4$. Thus each full core observable is inside even the smallest ball. In particular each field used below is local at the required scale.

**Signed contract from D7269D §5.** Fix $c_h>0$ for each representative. Put $u_i=\varepsilon_i\sigma_i$, $\varepsilon_i=\pm1$, $\sigma_i=32R/c_{h_i}$, $S=\sum_i u_iH_i$. At $0\le t\le1$ use exactly
$$
 dQ_{ir,W;t}=\frac{e^{tu_iH_i}}{Q_{ir,W}e^{tu_iH_i}}dQ_{ir,W},\qquad
 dP_t=\frac{e^{tS}}{P e^{tS}}dP,\qquad
 J_r(t,W)=\sum_i u_i^2\operatorname{Var}_{Q_{ir,W;t}} H_i-
                      \operatorname{Var}_{P_t}S .
$$
Joint 124–137, 704–716 and `ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D.lean` 174–194, 219–229 give these conventions. In particular the last term includes all signed cross covariances under **one simultaneous tilt**. The exponent under test is
$$
 B_u(W)=\sum_i u_i O_i(W)-
       \frac1R\sum_{r=0}^{R-1}\int_0^1(1-t)J_r(t,W)\,dt .
 \tag{3}
$$
The requested sufficient test is that there exist $c_h>0$, $r_*,\gamma>0$, $D_0\ge1$ **before all tuples**, such that for every $n\ge1$, list $h$ and $0<\delta\le r_*$ there exist $C_{n,h,\delta}\ge0$ and $m_0$ such that for all $m\ge m_0$ and all separated placements there is one measurable $G$ with
$$
 P(G^c)\le C_{n,h,\delta}e^{-\gamma R},\qquad
 \forall\varepsilon\in\{\pm1\}^n,\quad P[1_G e^{B_u}]\le D_0^n .
 \tag{4}
$$
The outer probability is the original $P$. The event may depend on placement, never on sign, radius index or interpolation parameter. Joint 766–794 instead asks, for its supplied constants and **all tower labels**, for $J_r(t,W)\ge-nC_v$ on $G$ pointwise in all these variables, plus $P[1_G e^{\sum_i\sigma_i|O_i|}]\le D^n$ and the same type of exception. This implies (4) on these heads with $D_0=\max(1,e^{C_v/2}D)$. All new results below concern the two-head sector.

## 3. P · A joint Wilson bound that survives arbitrary tuple length

Write $D_p=2-\chi(U_p)$, $C_*=8+6\log 50$. Charge 109, 146–160, 440–444, `joint_moment`, gives for **any finite set of distinct faces** $\mathcal P$ under the isotropic law with $4\mid N$ and $0\le\beta\le N$
$$
 P\exp\!\left((\beta/48)\sum_{p\in\mathcal P}D_p\right)
 \le e^{C_*|\mathcal P|/6}.
 \tag{5}
$$
The source takes sides twice an even positive half-side in all directions. Its bound is uniform in the chosen set. This is the estimate used here from the archive.

For a unit quaternion $|\mathbf q|^2=1-q_0^2\le2(1-q_0)=D_q$. Conjugation preserves this quantity. Thus (2) and $2xy\le x^2+y^2$ give
$$
 |E(x)|\le8 D_{0j}(x)+4D_{kl}(x)+4D_{kl}(x+\hat0).
 \tag{6}
$$
For one site per separated ball each face appears with coefficient at most 8. For **all** sites in all cores the same assertion holds. Each magnetic face can occur at its own base and one time step earlier, at cost 4 each. Electric and magnetic faces differ, and separated cores have disjoint face sets. Hence with $b_0=\beta/384$,
$$
 P e^{b_0 \sum_i |E_i(z_i)|}\le e^{C_* n/2},\qquad
 P e^{b_0 \sum_i\sum_{y\in Y_i}|E_i(y)|}\le e^{C_* nd/2}.
 \tag{7}
$$
In particular $b_0|\mu_i|\le C_*/2$. Centering the first estimate costs at most another $C_* n/2$ in the logarithm.

For each **common** $r$ apply conditional Jensen inside each ball and Jensen to the average in $r$. This gives
$$
 P e^{b_0\sum_i|A_i|}
 \le \overline{P\prod_i Q_{ir,W}\!\left[e^{b_0|\psi_i(z_i)|}\right]}
 =P e^{b_0\sum_i|\psi_i(z_i)|}\le e^{C_* n}.
$$
The equality is UV 771–783, `ymExpect4D_disjoint_balls_prod_eq`, applied to the positive continuous transformed local fields. The largest sum of two radii plus three is $4R+1$. This proves (1) without spending an $n$ in the source. It avoids any claim that taking absolute values commutes with conditional averaging.

For every multiorder $k_i\ge0$ at the same cutoff this gives $P\prod_i |A_i|^{k_i}\le e^{C_*n}\prod_i k_i!(384/\beta)^{k_i}$. For the normalized variables $X_i=R^5|A_i|$ the per-power cost becomes $384R^5/\beta$. This is an upper price. Its growth alone says nothing about the size of the actual $X_i$.

## 4. P · A microscopic lower bound for both heads

Here is a reason that increasing the source in the last Jensen step of §3 cannot solve the problem.

**Two independent integration variables.** At a fixed $x$ choose the directed links
$$
 e=(x+\hat1,0),\qquad f=(x+\hat0+\hat l,k).
$$
Their directions differ. A common plaquette would lie in the $(0,k)$ plane, but their $l$ coordinates differ and $l\ne1,k$. No such plaquette exists. Conditional on every other link under $P$, the two densities therefore multiply. The electric matrix $A$ depends on $e$ by fixed left and right multiplications and inversion. The transported matrix $C$ depends on $f$ in the same manner. Neither uses the other's variable, and $B$ is fixed. These assertions hold also for $j=k=1$. Each selected link is read by six plaquettes. Haar on SU(2) is uniform surface measure on $S^3$ since quaternion multiplication acts orthogonally and transitively. Each plaquette trace involving the selected link is a linear form in its four real coordinates with coefficient norm 2. Thus $A,C$ are independently distributed on $S^3$ with densities proportional to $\exp(v\cdot q)$ for possibly different $v$, each with $|v|\le12\beta$. This follows directly from Lat 499–503, 566–571, 604–611. It holds also inside a Wilson conditional containing the two links after fixing the other links.

Choose one unit spatial quaternion direction $w\in\mathbb R^3$ perpendicular to both imaginary parts of the two coefficient vectors. Write $\xi=\mathbf a\cdot w$, $\eta=\mathbf c\cdot w$. For either coordinate the density $f_v$ on $[-1,1]$ is proportional to
$$
 \sqrt{1-s^2}\int_{S^2} \exp(\sqrt{1-s^2}\,v\cdot y)\,d\omega(y)
$$
in the three-dimensional hyperplane orthogonal to $(0,w)$. This is the sphere slice formula, obtained from $(s,\sqrt{1-s^2}\,y)$ and its surface element. Symmetry replaces the exponential by cosh, so $f_v(s)\le f_v(0)$. Conversely $f_v(s)/f_v(0)\ge\sqrt{1-s^2}e^{-|v|s^2}$ by the pointwise comparison of the exponentials. On $|s|\le 1/(2\sqrt{1+|v|})$ this is at least $1/2$. Integration gives $f_v(0)\le2\sqrt{1+|v|}$. With
$$
 b_*=\frac1{8\sqrt{1+12\beta}},\qquad
 h_*=8b_*^2=\frac1{8(1+12\beta)},
$$
each coordinate has probability at least $1/2$ of magnitude $\ge b_*$. Given the other components and the magnitudes, the two signs are independent fair bits. These arguments can be applied for each fixed exterior without choosing a measurable frame across exteriors.

In (2) the coefficient of the product of these bits is $8|\xi\eta|$. No subtraction of a constant fixed by the complement of the pair changes that coefficient. Among the four sign choices at least one absolute value must reach the coefficient magnitude by the four-term signed average. In fact at least **half** the choices do here. Fixing the sign of $\xi$ leaves two values separated by $16|\xi\eta|$ because the only $\eta$-dependence in (2) is $8\xi\eta$. Therefore for every shift $a_0$ fixed given the other links,
$$
 P\big(|E(x)-a_0|\ge h_*\mid U_{\{e,f\}^c}\big)\ge1/8,\qquad
 \operatorname{Var}(E(x)\mid U_{\{e,f\}^c})\ge h_*^2/4 .
 \tag{8}
$$
The variance uses orthogonality of the product bit and the event that both magnitudes reach $b_*$, of probability at least $1/4$.

**Consequence for raw moments.** Take $a_0=\mu$. Even deleting $C e^{-\gamma R}$ mass, for any fixed $c,L>0$ the raw one-slot exponential has lower bound
$$
 (1/8-C e^{-\gamma R})\exp[(R^5h_*/c)^{1/L}]\ \longrightarrow\ \infty .
$$
In fact $Q_{ir,W}|\psi_i(z_i)|\ge h_*/8$ for every $W$, by averaging the remaining links in (8). Replacing $|A_i|$ by $\overline{Q_{ir,W}|\psi_i(z_i)|}$ therefore also fails even for a Weibull order chosen arbitrarily large but fixed. The absolute value **after** conditional expectation in $A_i$ can erase the fluctuations in (8). This is why the test on the actual annulus remains open.

**Core variance.** The same pair isolates a unique mixed term in the entire core sum. The temporal link $e$ is read only by terms based at $x$ or $x+\hat1$. For the latter base the $k$-link $f$ occurs in neither the magnetic nor electric plaquette. Indeed magnetic $k$-links there have bases $x+\hat1+\nu\hat0+\lambda\hat l$, $\nu,\lambda\in\{0,1\}$, and an electric $k$-link can occur only when $k=1$, at $x+\hat1$ or $x+\hat1+\hat0$. Thus only the summand at $x$ uses both. All other summands have zero product-bit coefficient, regardless of their individual dependence on a selected link.

Pack a maximal set of core sites at mutual sup distance $\ge4$. It has at least $d/7^4$ sites by covering with radius-three cubes. No plaquette or summand can touch two pairs since each summand reads bases within one unit cube. Freeze the remaining links. The selected pairs are independent, giving orthogonal product bits, so for the zero-source law and each $Q_{ir,W}$,
$$
 \operatorname{Var} H_i\ge \frac{d\,h_*^2}{4\cdot7^4},\qquad
 \operatorname{Var}_P S\ge\frac{d\,h_*^2}{4\cdot7^4}\sum_i u_i^2 .
 \tag{9}
$$
For the second inequality pack all cores simultaneously. This proof uses the original conditionals at $t=0$. A nonzero core tilt can couple the two links and the proof is not applied there. Already at zero tilt either positive side of $J_r$ has size at least a constant times $nR^6/(1+\beta)^2$ for fixed head constants. Discarding the conditional variance in a lower estimate for $J_r$ therefore incurs a divergent cost even when the actual difference could be small.

## 5. P · What the growing tilt actually does

### 5.1 A boundary comparison valid for all source strengths

Let $s=R+r$. Given exteriors $W,W'$ the log ratio of the two normalized conditional densities for a ball is bounded in absolute value by
$$
 w_R=48\beta\big[(4R+1)^4-(4R-3)^4\big]=O(\beta R^3).
 \tag{10}
$$
Only plaquettes with both inside and outside links can contribute. Their bases are in the sup shell between radii $s-1$ (excluded) and $s+1$ (included), since a plaquette reads bases $x,x+\hat\mu,x+\hat\nu$. At most $6[(2s+3)^4-(2s-1)^4]$ such plaquettes occur. Each term can change by $4\beta$, and normalizing doubles this bound. The largest radius is $2R-1$. The no-wrap size condition in §2 suffices for this count even if the center straddles the coordinate cut.

Let $Q_{r,W}=\prod_i Q_{ir,W}$ on the interiors, with exterior frozen. It is the joint conditional by separation and factorization of the plaquette weight. For any strictly positive function of these interiors, its $Q_{r,W}$ expectation is within a factor $e^{\pm nw_R}$ of its $P$ expectation, by comparison to every exterior followed by averaging. Apply this to $e^{tS}$, defining
$$
 F_r(t,W)=\sum_i\log Q_{ir,W}e^{tu_iH_i}-\log P e^{tS}.
$$
Then $|F_r(t,W)|\le nw_R$ at **every real $t$**, because the source itself is supported in the interior. Interior-only factors cancel in the density comparison. Also $P e^{F_r(t)}=1$ by disintegration or Joint 174–203. In particular no term of order $R$ times the whole volume appears in (10).

### 5.2 Sharp growth of each nonnegative integrated variance

Use $\nu=P$ or $Q_{r,W}$. Define $T=\sum_i u_i H_i^0$, $U=\sum_i\sum_{y\in Y_i}|E_i(y)|$, $K_\nu(t)=\log \nu e^{tT}$, $\sigma_{\max}=\max_i \sigma_i$, $\sigma_{\min}=\min_i \sigma_i$. Centering shifts $K_\nu$ by a linear function and changes neither second derivative nor $F_r$. Equations (7) and (10) give
$$
 \log\nu e^{b_0 U}\le L_0=n(C_*d/2+w_R),\qquad
 |K_\nu'(0)|\le\sigma_{\max} L_0/b_0=o(V).
 \tag{11}
$$
Here $V=d\sum_i\sigma_i$, and the relative bound is $O_c(1/\beta+1/R)$. Constants subscripted $c$ may use the minimum and maximum of the two fixed positive $c_h$. No volume or length dependence is hidden there.

**A simultaneous extremizer.** Work in integer coordinates $x$ relative to each core in its containing lifted cube. Set $U_\mu(x)=\operatorname{diag}(e^{i\theta_\mu(x)},e^{-i\theta_\mu(x)})$ and use in that cube
$$
 \theta_0=0,\qquad \theta_1=-(-1)^{x_0}\pi/4,\qquad
 \theta_l=-\varepsilon_i(-1)^{x_0}\pi x_k/2,
$$
with the other angle zero. In both representatives $l\ne1$ and $\Delta_l\theta_k=0$, including the case $k=1$. Hence the electric angle is $(-1)^{x_0}\pi/2$ and the magnetic angle is $-\varepsilon_i(-1)^{x_0}\pi/2$. Its forward time translate reverses sign. The transporter is identity. Formula (2) gives $E_i(x)=16\varepsilon_i$ at **every** core site. It suffices to prescribe the links actually read, with the same formulas on a one-step enlargement. Different cores use disjoint links. No periodic flux constraint is imposed on the unprescribed plaquettes.

For an explicit lower bound let $0<\rho\le1$ and constrain each prescribed link to operator distance $\rho$ or less from that pattern. At most $12nd$ links are needed, by counting the two plaquettes and the transport in one field (the time link at $x$ is already in the electric plaquette). A Haar ball has probability at least $b_H\rho^3$ with $b_H=8/(3\pi^3)$ since the geodesic ball of angle $\rho$ lies in it and $(2/\pi)\int_0^\rho\sin^2 x\,dx\ge b_H\rho^3$. Given all other links, every one-link Wilson density is at least $e^{-24\beta}$ relative to Haar by the six plaquettes. This also holds under $Q_{r,W}$ for the links prescribed here. Integrating one constraint at a time gives probability at least $(b_H\rho^3 e^{-24\beta})^{12nd}$, without independence. By Heads 209–223 and 456–464 the observable is a sum of four length-ten and four length-eight real traces with coefficients of magnitude one. Telescoping the unitary products bounds the perturbation by $2(4\cdot10+4\cdot8)\rho=144\rho$.

Consequently for $0\le t\le1$,
$$
 16tV-144\rho tV-12nd\big[24\beta+\log(1/b_H)+3\log(1/\rho)\big]
 \le K_\nu(t)\le16tV .
 \tag{12}
$$
Choose $\rho=1/R$. For fixed admissible $\delta$ the relative loss at $t=1$ is $O_c((1+\beta+\log R)/R)$. By differentiation on each compact finite system,
$$
 I_\nu=\int_0^1(1-t)K_\nu''(t)\,dt
 =K_\nu(1)-K_\nu'(0)=(16+o(1))V .
 \tag{13}
$$
The estimates apply to both signs at every slot, all placements and all $r,W$. $K_{Q_{r,W}}''$ is the sum of conditional tilted variances with coefficients $u_i^2$ because of conditional factorization. $K_P''$ is the full variance under $P_t$. Thus (13) measures exactly the two positive terms from (3) before subtraction. No assertion of a pointwise variance asymptotic at $t=1$ is needed.

### 5.3 Where the variance integral is spent

Put $t_0=b_0/(2\sigma_{\max})$, eventually less than $1/2$. Then $K_\nu(2t_0)\le L_0$, $K_\nu(t_0)\ge-L_0/2$ by (11) and Jensen. Convexity yields
$$
 0\le\int_0^{t_0}(1-t)K_\nu''(t)\,dt
 \le K_\nu'(t_0)-K_\nu'(0)\le 2L_0/t_0=o(V).
$$
This already covers all fixed bounded source ranges eventually. At the other end, for any $0<t_1<1$, convexity, $T\le16V$ and (12) give
$$
 \int_{t_1}^1(1-t)K_\nu''(t)\,dt
 \le16V-K_\nu'(t_1)\le144V/R+
 \frac{12nd}{t_1}\big[24\beta+\log(1/b_H)+3\log R\big].
$$
Taking $t_1=L(1+\beta+\log R)/\sigma_{\min}$ with large fixed $L$ first and then $m$ large makes this upper tail at most $O(1/L+1/R)V$. Thus for either positive term nearly all of (13) occurs in a window tending to $t=0$ with actual source magnitudes of order $\beta$ along the stated schedule. This uses $\log R=O_\delta(\beta)$ from §2. For equal magnitudes $\sigma$, the source change is $v=t\sigma$ with weight $\sigma-v$ against the variance of $\sum_i\varepsilon_iH_i$ tilted by $v$ times this sum. In mixed magnitudes there is one common ray. Fixed $t>0$ limits of the integrand cannot justify discarding this window.

## 6. P · Cancellation in the signed exponent and a necessary entropy test

For each $r$, $F_r=K_{Q_{r,W}}-K_P$, $F_r''=J_r$ and $F_r(0)=0$. Joint 235–251 differentiates the opposite difference and gets $-J_r$. In particular
$$
 |I_{Q_{r,W}}-I_P|\le nw_R+2\sigma_{\max}L_0/b_0=o(V).
$$
This is already cancellation of the leading term, uniform in $W$. The exact signed simplification is stronger for identifying the remaining input. Since $P H_i=0$ and $\overline{F'_r(0)}=\sum_i u_i(d A_i-O_i)$, Taylor's formula gives
$$
 B_u=d\sum_i u_i A_i-\overline{F_r(1)} .
 \tag{14}
$$
The sign of the last term matters. Only the logarithmic density ratio survives besides the centered annulus means. Equations (1), (10) and (14) prove an actual cutoff-dependent estimate
$$
 \lambda_m=\frac{\beta}{384d\sigma_{\max}},\qquad
 P e^{\lambda_m |B_u|}\le e^{n(C_*+\lambda_m w_R)}
                          \le e^{n(C_*+1)}
 \tag{15}
$$
eventually, because $\lambda_m w_R=O_c(\beta^2/R^2)$. It uses $G$ equal to the whole space and covers every sign vector. The multiplier tends to zero. Raising this bound to a power to reach $\lambda=1$ would use Jensen in the wrong direction.

**An exact necessary condition for (4).** Let $\mathcal F_r$ be the exterior of the union of the radius $R+r$ balls. Then $e^{F_r(1)}=d(P_1|_{\mathcal F_r})/d(P|_{\mathcal F_r})$ by disintegration, where $P_1$ uses all simultaneous sources. With $D_{\rm KL}$ the relative entropy,
$$
 P B_u=\overline{D_{\rm KL}(P|_{\mathcal F_r}\,\|\,P_1|_{\mathcal F_r})}.
 \tag{16}
$$
The linear term in (14) integrates to zero by the tower law. The untilted probability belongs in the **first** argument of the divergence. Under (4), Jensen on $G$ bounds $P[1_G B_u]$ by $p(n\log D_0-\log p)$ with $p=P(G)$. On the complement use $|B_u|\le32V+nw_R$. Thus for each fixed tuple and separation the average in (16) is at most $n\log D_0+o(1)$ uniformly over placements and signs. A divergence beyond any linear-in-$n$ budget after the permitted onsets would obstruct (4). The finite-volume estimate (10) only gives $nw_R$. For example, for a single fixed head and fixed $\delta$, an exterior event of $P$-mass at least $p_0>0$ but $P_1$-mass tending to zero at the **largest** radius would force divergence. The event is then measurable for every smaller radius. Grouping into the event and its complement by Jensen bounds every relative entropy below by $p_0\log(1/P_1(\text{event}))-\log 2$. I have no such Wilson event. Mean 339–349, `torusTiltMean_jointExcessVar`, integrates the signed variance at $t$ against **$P_t$**. Formula (16) uses $P$. A small exceptional probability under $P$ cannot silently be transferred to $P_t$.

## 7. P/O · A sufficient conditional repair with no separate bulk prices

### A fixed positive fraction suffices

Keep the exact quantifiers in (4) and suppose only that for some $\lambda>0$ chosen **before** $n,h,\delta$, $P[1_G e^{\lambda B_u}]\le D_0^n$ for all signs. The sources inside $B_u$, including the tilted laws, remain unchanged. Set $\theta=\lambda/(1+\lambda)$. Jensen in the radius index gives $P e^{\bar F(1)}\le1$. Hölder in (14), with powers $1/\theta$ and $1/(1-\theta)$, gives for each sign
$$
 P[1_G e^{\theta d\sum_i u_i A_i}]\le
 (P e^{\bar F(1)})^\theta (P[1_G e^{\lambda B_u}])^{1-\theta}
 \le D_0^{n/(1+\lambda)} .
$$
Only now maximize over signs and bound the maximum by the sum. Since $d\sigma_i\ge 2R^5/c_{h_i}$, this yields
$$
 P\left[1_G e^{\sum_i 2\theta R^5 |A_i|/c_{h_i}}\right]
 \le (2D_0^{1/(1+\lambda)})^n .
 \tag{17}
$$
This pays the two-head annulus estimate with Weibull order 1 and adjusted constant $c_h/(2\theta)$. Weighted integrability follows from continuity at finite cutoff and measurability of $G$. At $\lambda=1$ this recovers D7269D §5. In (15) the resulting adjusted constant grows with $m$ and is unusable for (17).

### One-origin test for that fraction

For one head at one site define the outer conditional $Q_*$ on the radius $2R+1$ ball. For a fixed sign and its full source $u$, set
$$
 Z_r(W)=Q_{r,W} e^{uH},\quad
 L_u(W)=\overline{\log Z_r(W)},\quad
 b_u=\log\sup_{W'} Q_{*,W'}e^{uH},\quad
 D_u(W)=u d A(W)+b_u-L_u(W).
 \tag{18}
$$
Here $Q_{r,W}$ denotes the **one** ball at radius $R+r$. The scalar $b_u$ is finite by compactness and positivity. For numerical or analytic comparison subtract any deterministic common scalar from $b_u$ and $L_u$ before subtracting them from one another. In particular the large $(16|u|-u\mu)d$ contribution cancels. The relevant ratio can be estimated directly. By nesting, $Q_* Z_r=Q_*e^{uH}$ at each exterior, and (10) also gives $|b_u-L_u(W)|\le w_R$.

**Remaining sufficient Wilson input.** Fix the two positive $c_h$, $\lambda>0$, $D_0\ge1$, $r_*,\gamma>0$ before choosing separation. For each of the two heads and every fixed $0<\delta\le r_*$ require some $C_{h,\delta}\ge0$ and onset beyond which, at each level, there is a measurable origin event $G_h$ local to the outer ball, common to both signs, satisfying
$$
 P(G_h^c)\le C_{h,\delta} e^{-\gamma R},\qquad
 \max_{u=\pm32R/c_h}\ \sup_W Q_{*,W}[1_{G_h}e^{\lambda D_u}]\le D_0 .
 \tag{19}
$$
The factor inside the outer conditional is evaluated on the patched configuration. In particular $A$ still uses the inner conditional means. One may instead estimate the displayed integral for the explicit version almost surely in the outer exterior. Locality makes the patched indicator independent of the exterior, and the remaining integrand is bounded and continuous at fixed cutoff. Dominated convergence and the positive partition give a continuous function of the exterior, which has full support under finite Wilson probability. This justifies the upgrade to every exterior for this version.

**Why it suffices for all lengths.** The outer balls are disjoint since $4R+2<d_\infty(z_i,z_k)$. The local conditional mean $A_i$ depends only on its outer ball by Collars 330–342. The same locality holds for $Z_{ir}$ since the exponent is fixed inside the inner ball and every crossing plaquette lies in its two-link padding (Joint 461–474). Terms independent of the interior cancel from the conditional quotient. For nonnegative bounded local factors on disjoint balls with a uniform conditional upper bound, successive conditioning multiplies those bounds. This is the principle of Collars 243–263, `ymExpect4D_disjoint_balls_measurable_bdd_prod_le`. It needs no joint independence of the outer fields.

First apply it to the factors $e^{u_iH_i-b_{u_i}}$. This gives $\log P e^S\le\sum_i b_{u_i}$ even when the torus has interactions between the outer balls. In (14), $B_u=d\sum_i u_i A_i+\log P e^S-\sum_i L_{u_i}$, so $B_u\le\sum_i D_{u_i}$. Apply the product bound again to the translated factors $1_{G_{h_i}}e^{\lambda D_{u_i}}$. Their conditional bounds are (19). The intersection $G$ of the translated events has exceptional coefficient $\sum_i C_{h_i,\delta}$, and a finite maximum of onsets suffices. This proves the fractional hypothesis for (17) with the same constants. Taking $\lambda=1$ pays (4). Each factor is finite at each cutoff even though the crude suprema diverge. This implication uses the signed local difference in (18), retaining the full growing source. It is sufficient and can be stronger than (4) because of the exterior supremum.

**A direct alternative.** If only the existential clause is wanted, one can bypass (19) by proving the local bound on $1_{G_h}\exp[(R^5|A|/c_h)^{1/L_h}]$ itself for some fixed positive integer $L_h$ and fixed constants, with the same local events. Successive conditioning then gives the joint bound directly. No claim here that a fixed positive fraction of the signed criterion is necessary for this more flexible clause.

## 8. Route comparison against D7269D §8

| Candidate source | Result of the comparison for these heads |
|---|---|
| Charge 440–444 with UV 771–783 | Pays (1) on the actual arbitrary-length tuples. The lower bound (8) excludes amplifying this approach to the target by replacing projected magnitudes with raw ones. |
| `IdentityCoverFullLayer3BWeldAndWeibullGram4D.lean` 1180–1188, 1196–1230, 1250–1268 | `idc_weibull_origin_and_joint_of_intrinsic_collar_mgf` matches power 5 with the correct base and schedule. It requires the direct alternative for all labels with a bad coefficient fixed per label before $\delta$. The two-head product argument above allows a coefficient depending on $\delta$. Collars 381–425 uses engineering dimension 4 for these one-trace heads. |
| `JointAnnulusMomentFromConditionalOrdersUpToAnExplicitCutoff4D.lean` 104–110, 154–192, 205–230 | `joint_moment_of_conditional_orders_up_to_cutoff` takes $K(m)=m$, a slope floor, sparse event, exterior stability, and simultaneous dyadic orders at the actual restricted density. Here $16\le\lVert\psi(0)\rVert_\infty\le32$ by the two signs of the extremizer. The cutoff for fixed $L,c,B$ grows as $R^{5/L}$, using $v_B=\log 2/(4B)$ and $\lceil(2R^5\lVert\psi(0)\rVert_\infty/c)^{1/L}/v_B\rceil$. See `JointAnnulusMomentFromFiniteConditionalOrdersOnTheSparseEvent4D.lean` 119, 131–139 and `DyadicMomentsToExponentialTailsAndIntegrals4D.lean` 22, 45–47. Neither the unconditional (1) nor order-dependent onsets give this conditional estimate. |
| `MomentsOfTheAnnulusMeanOfTheCellFieldBelowTheCrossoverForEveryCarrier4D.lean` 116–126, 170–181 and `All20SubtractedTowerWeibullAndLastColdMultiplierDischarge4D.lean` 423–476 | The cube and special displaced combo have different fields. The cube crossover requires $R^4\le c\beta$, the word crossover requires a power of $R^4$ to be paid by a power of $\beta/[4A_F(1+\log\beta)]$ with fixed coefficients. Both fail late at fixed separation. |
| `AnnulusMomentsOfThePairedWilsonElectricFieldAtEveryRadius4D.lean` 259–267, 294–301 | `annulus_square` applies to a squared frame readout with earlier dependence, $R^4\mathrm{power}(a)\le1$ and a specified even side and coupling window. Formula (2) has both signs. A polarization would have to preserve those frame and power restrictions and gain the required fifth power. |
| `MomentsOfTheAnnulusMeanFromWeightedPairingsOfTheFieldWithFunctionsOfTheOutside4D.lean` 526–544, `AnnulusMomentsInFixedOrdersFromThePinnedBlockAndTheLevelDifferencesOfALadder4D.lean` 966–991, `MomentsOfTheAnnulusMeanFromTheMixingOfEveryStepOfALadderWithAnyLinkKernels4D.lean` 2140–2176 | Weighted pairings, rung contractions with differences, or relative mixing could address the projection directly. For reflection alone it suffices to bound the final unconditional price after multiplication by $R^{5k}$ for each fixed moment $k\ge2$ and separation, retaining the ordinary tower clause, the magnetic head bounds and the other reflection hypotheses. This applies to the power of the **averaged conditional mean**. Equations (7)–(9) leave the needed exterior response open. |
| UV 3163–3201, `RescaledOffDiagShellBound4D.lean` 959–988, 1090–1125, `SubExpMGFFourLayerMasterWeld4D.lean` 1646–1723 | They consume suitable marginal powers, a separated product estimate, or the full joint exponential. These uses still require estimates at the intended fifth power or an independent product estimate. Fixed-order shell control can suffice separately for the reflection implication as described in D7269D §6. |
| Mean 339–349, 473–479 and `SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D.lean` 365–372 | The tilted total-variance identity and the split at a reference exterior preserve the subtraction. They provide no uniform price for (18) by themselves. At $t=0$, the pointwise premise would imply $\operatorname{Var}_P(Q_{ir,W}H_i)\le C_v/\sigma_i^2+\operatorname{Var}_P(H_i)P(G^c)$ in the one-slot case. This concerns the **conditional mean** and is compatible with the large conditional variances in (9). |

## 9. Verification and handoff

**S · Evidence inspected.** The cited module files in the worktree matched the source pin by Git blob ID when master had advanced to `5e7040d8ae8044bde37dc08cda7834367deaab93`. `LEAN/aperanton/Aperanton.lean` 552, 640, 1690, 2314, 2317 and 2769 imports UV, Collars, Charge, Joint, Mean and End. In `LEAN/aperanton/Probes/<stem>/Axioms_<stem>.out` use the module stem from §1. The archived reports at Charge 28–30, UV 44–46, Collars 10–12, Heads 23–25, Joint 16–18 and 85–87, Mean 40–42, End 41–43 name the corresponding declarations with `propext`, `Classical.choice` and `Quot.sound`. These are archived reports for the source implications with their hypotheses. No build, new kernel check, axiom probe or Wilson simulation was run.

**P · Independent checks.** As finite arithmetic controls I enumerated the link bases in $[-2,2]^4$ for both pivot pairs against the elementary plaquette formula and the three terms' supports (electric, transported magnetic, lower magnetic). Each link occurred in six plaquettes. None used both pivots. Only $E(0)$ used both among the translated head fields. I also checked the diagonal pattern on this stencil in units of $\pi/4$ for both signs and both heads. Its values were exactly $+16,-16$ as predicted. The arguments above establish the general cases. These controls are independent of the archived Lean probes. All new inequalities and implications in this note are paper results.

**O · Integration.** The first remaining estimate for the signed route is (19) or the weaker joint fractional condition of §7 with fixed $\lambda>0$. A test of necessity for (4) is (16) on actual exterior marginals. If pursuing the more flexible annulus clause directly, aim for the projected origin bound or the repeated-label orders of D7269D §4. Keep the ordinary tower and magnetic representatives as separate obligations. For the full existential clause see `FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D.lean` 312–358, 826–846 and End 800–805, 852–869. End 1662–1667 still asks for the original pointwise input. Any new implication would need a separate assembly and verification with the active proof owners. The coordinator reported no competing work on these two heads. Its signed seam returns concern a different observable. No inference to a continuum gap or a completed Wilson estimate is made.
