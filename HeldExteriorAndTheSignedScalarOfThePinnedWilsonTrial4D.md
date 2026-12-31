# Held exterior and the signed scalar of the pinned Wilson trial

27 December 2026. The estimate below improves the bound on the ordinary part of the untruncated scalar by a power of the inverse coupling, uniformly in every exterior. It also gives a smaller bound for the surviving positive energy interval in [Three walls](LowEnergyOnThreeWallsOfASignedWilsonTrial4D.md) and for the actual retained $\mathcal P$ in [Local angular loss](LocalAngularLossInTheInvariantWilsonTransfer4D.md) (A). The power is insufficient on the physical schedule. No rough-plaquette estimate under the tilted law is used to obtain that gain.

## 1. Which filling and which probability

Here are the specific source hypotheses. Use $\chi(g)=\operatorname{Re}\operatorname{tr}g$ for the defining representation of $SU(2)$. Use positive links on the four-dimensional periodic torus. In this section $d>0$ denotes a deficit threshold, unrelated to the physical separation $\delta$.

* [Root 2911, exists_filling_of_box](Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean#L2782), in the form [exists_filling_inner](Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L399), supplies **one** $C_0>0$ for all unit quaternion link fields on $\mathbb Z^4$ and every integer $k\ge0$. In the cube of radius $8r$, $r=2^k$, a new unit field agrees off the inner links of that cube and has energy at most $E(8r)-E(r)+C_0\min(D,D^{4/5})$, $D=E(8r)-E(r)$. Here $E$ sums the squared defects of the plaquettes in the closed cube. There is no assumption of a small initial shell in this version. By [charPlaq_eq_two_sub and norm_quat_fieldPlaq](Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L160), the squared defect is $2-\chi$. The quaternion correspondence is onto the unit sphere.
* For a base $x$, [BallLink](Aperanton/AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D.lean#L567) means precisely that a positive link in direction $\mu$ has base $x+y$ modulo the periods, with $-\ell\le y_\mu<\ell$ and $-\ell<y_\nu<\ell$ for every $\nu\ne\mu$. These are [InnerOf](Aperanton/AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D.lean#L506). In particular the tangential boundary links are held by the filling. All faces meeting any changed link are in the cube, including those on the first and last transverse steps.
* [Root 2927, su2_rough_chance_le](Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean#L419) asserts that for each $d>0$ there are $\ell$ and $C_d>0$ before the two nonzero period vectors, the plaquette $p$, the decidable set $T$ of free links, auxiliary coarse field, exterior, $\beta\ge0$, $b_*$ and multiplier $h_*$. Require $2\ell<N_f(\mu)$ for all directions, $\operatorname{BallLink}(p.1,\ell)\subseteq T$, and continuous strictly positive $h_*$ with $h_*(U_1)\le e^{b_*}h_*(U_2)$ whenever the fields agree **off that ball**. The probability of $2-\chi(U_p)\ge d$ in the resulting set conditional mean is at most $C_d e^{b_*-\beta d/4}$. In particular the theorem quantifies over **every** exterior. Its proof uses the filling, [canSave_torus](Aperanton/AnEventWhoseFieldsCanAllSaveEnergyIsRareAtEveryOutside4D.lean#L787) and the conditional saving-to-probability argument in root 2926. A periodic single-plaquette mean on its own does not imply this statement.

Specifically, let $U^u$ [patch](Aperanton/RegionConditionalExpectation4D.lean#L66) the actual held configuration $U$ by the coordinates $u$ on $T$. Put $w=\exp(\beta\sum_p\chi(U_p))$. By [stepSetCondExpectW_zero in root 2803](Aperanton/AStepWithAnyLinkKernelIsAStepOfSharpnessZeroWhoseFineWeightHoldsTheKernel4D.lean#L370) the mean in root 2927 is exactly
$$
 \frac{\int w(U^u)h_*(U^u) f(U^u)\,d\lambda_T(u)}
      {\int w(U^u)h_*(U^u)\,d\lambda_T(u)} .                     \tag{1}
$$
Here $\lambda_T$ is product **probability** Haar. There is no residual coarse factor. In [the definition](Aperanton/RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D.lean#L131) the step has zero sharpness and zero auxiliary potential, and the physical Wilson coupling is inside its supplied weight. Both auxiliary factors equal one. One may take $N_c=N_f$ and the identity coarse configuration. The denominator of (1) is strictly positive by compactness and positivity.

## 2. An explicit choice in terms of the filling constant

The existential $\ell,C_d$ cannot simply be kept fixed as $d$ decreases. Here is an independent quantitative choice using the displayed filling. Increase $C_0$ to at least one and take $0<d\le1$. Define
$$
 \begin{gathered}
 B=4096,\quad K=1944,\quad H_*=(2B)^4 C_0^5,\quad q_*=1+1/C_0,\\
 i_0=\lceil\log(2H_*/d)/\log q_*\rceil,\qquad
 j_0=1+\lceil\log(2K B^{i_0}/d)/\log 2\rceil,\qquad
 \ell=8^{i_0+j_0}.
 \end{gathered}
$$
At a configuration with the indicated rough face at the center, put $a_i=E(8^i)-d/2$. Then $a_0\ge d/2$, and $a_i\le K B^i$ by at most $6(2\cdot8^i+1)^4$ faces of deficit at most four. If no filling saves at least $d/2$ anywhere through this sequence, the filling with $k=3i$ gives $a_i\le C_0\min(D_i,D_i^{4/5})$, $D_i=a_{i+1}-a_i$. Thus $a_{i+1}\ge q_* a_i$ and $a_{i_0}\ge H_*$. Thereafter $D_i\ge a_i^{5/4}/C_0^{5/4}\ge2B a_i$, contradicting the upper bound by $i_0+j_0$. Lift the held torus configuration about that base and insert only the changed links. Periods greater than $2\ell$ keep the box injective, and every affected square is counted in the lifted box. This gives a competitor in the **same free ball** with log Wilson weight larger by at least $\beta d/2$.

For a direct integral bound, first fix everything off this ball, even when $T$ is larger. Let $M=324\ell^4$ bound its number of links. If the event is nonempty in the fiber, choose a maximizer of the Wilson action on the closed event there. About its improved competitor take a product of spherical balls of radius $r=d/(48M)$ on the free links. Each varied link changes at most six traces, each by at most twice its angular displacement, so the total action loss is at most $12Mr=d/4$. Each cap has probability at least $8r^3/(3\pi^3)$ by the polar formula and $\sin t\ge2t/\pi$ on $[0,\pi/2]$. In (1) bound the numerator by the maximal event weight times the supremum of $h_*$ on this fiber, and the denominator from below by this cap integral times the infimum of $h_*$. Thus the bound in §1 is valid with
$$
 C_d=\left[\frac{3\pi^3}{8}\left(\frac{48M}{d}\right)^3\right]^M. \tag{2}
$$
The empty fiber costs zero. For larger $T$, integrate the numerator inequality with its own fiber denominator by Fubini. This neither chooses a measurable filling nor discards the variation of the denominator.

For an explicit rate let $D_*=(\log B)(13/\log q_*+1/\log2)$ and $\kappa=1/[2(D_*+1)]$. Then $\ell^4\le B^{15}(2H_*)^{13\log B/\log q_*}(2K)^{12}d^{-D_*}$ by the ceiling bounds. Take $d=\beta^{-\kappa}$ for $\beta\ge1$. Eventually $\log C_d\le\beta d/8$ since $M=O_{C_0}(\beta^{\kappa D_*})$ and $1-\kappa-\kappa D_*=1/2$. The radius grows only as a power of $\beta$. This rate has an explicit dependence on the fixed filling witness. It does not assert that the witness supplied existentially in Lean has a particular numerical value.

## 3. Application to the stopped prefix

Use CG418 §1, (10)–(14), (51), RC327 and LF274 as in [Two free walls §§1–2](TwoFreeWallsOfThePinnedWilsonTrial4D.md). Fix the entire earlier history, frozen paths, disclosed raw links, tethers, solves and ancillary gauges. Use just the actual stopping prefix, integrating all undisclosed links, including at an incomplete first record. Work at the same isometrically framed trial $z$ of the fresh link. Before any moving cut, overwrite the pins in $w$, and write
$$
 \begin{gathered}
 u_j=32R\epsilon_j/c_{h_j},\qquad H=\lfloor R/2\rfloor,\qquad
 X=(H+1)^4\sum_j u_j\psi_{h_j}(z_j),\quad
 S_0=\sum_j u_j\sum_{y\in z_j+[0,H]^4}\psi_{h_j}(y),\\
 A_X=32(H+1)^4\sum_j|u_j|,\qquad
 (a,b,x)=\int w(1,e^{S_0},X)dU,\quad
 (A_0,B_0,X_0)=\int (a,b,x)dz .
 \end{gathered}
$$
The two incoming weights are $w/A_0,we^{S_0}/B_0$ and predict $a/A_0,b/B_0$. Use the two actual child densities $p=w/a,q=we^{S_0}/b$. No child is sampled at a different trial. The center of each head is the periodic ordinary mean. Keep $\ell_{\rm like}=\log(b/a)-\log(B_0/A_0)$ and $x/a-X_0/A_0-\ell_{\rm like}$.

In either head use its electric $01$ square and its two magnetic $12$ (F112) or $23$ (F123) squares at $z_j,z_j+\hat0$, with the prescribed transport. For every base on this list include its whole BallLink of §2 in $T$, taking their union. In sup base distance these links are within $\ell+1$ of a center. The magnetic transport and the three faces are covered for $\ell\ge2$. Since $\beta=O_\delta(\log R)$ and $\ell$ grows polynomially in $\beta$, eventually $\ell+3<H$. All these links are free. The held pivot, its incident faces and the previously disclosed links are outside, even allowing the last detour to reach radius $R$. The periods exceed $8R+8$ on the source schedule. No new boundary condition is imposed on the tangents or normals of the free patches. Set $\mathcal Z$ to be the sigma field of all coordinates off $T$ at this fixed prefix and trial. Any unobserved data in $\mathcal Z$ are averaged back with their true retained density.

At fixed $\mathcal Z=Z$ write
$$
 N_0=\int_T w,\qquad N_1=\int_T we^{S_0},\qquad
 m=\int_T wX/N_0,\qquad t=N_1/N_0,\qquad
 \pi_0=N_0/a,\quad\pi_1=N_1/b .                                \tag{3}
$$
Here the integrations are in the patch variable in (1). In particular $\int N_0\,dZ=a,\ \int N_1\,dZ=b,\ \int N_0 m\,dZ=x$ and $\pi_1/\pi_0=t/(b/a)$. Under $\mu=(p+q)dU/2$, the marginal of $Z$ is $\pi=(\pi_0+\pi_1)/2$. Conditioned there the two component weights are $\pi_i/(\pi_0+\pi_1)$. These facts follow by Fubini with probability Haar on each disjoint coordinate set. The same disintegration at the incoming end integrates the trial as well.

Apply (1) **only to $p$** with $h_*=1,b_*=0$, or equivalently apply the fiber argument of §2. Every one of the three ordinary rough probabilities is at most $C_d e^{-\beta d/4}$, uniformly in $Z$. For the tilted conditional one has exactly
$$
 q(E\mid Z)=\frac{E_p[1_E e^{S_0}\mid Z]}{t(Z)}.
$$
For example on a single ball with everything else fixed one can use
$b_*=32\sum_j |u_j|\,\#\{y\in z_j+[0,H]^4:\text{its stencil meets the ball}\}$.
This follows from the raw head bound $16$ and accounts for every change of the transport link. It supplies the upper estimate $\min(1,C_d e^{b_*-\beta d/4})$ on that fiber, then also after integrating other coordinates using their tilted weights. It need not be useful since the coefficients grow like $R$. No uniform tilted rarity is inferred.

Quaternion multiplication gives the raw head $8\,\mathrm{Im}(U_{01})\cdot\mathrm{Im}(B'-B)$ with $B'$ transported. On the three good faces its absolute value is at most $16d$ since the norm of the imaginary part is at most the square root of the trace deficit, also after conjugation. On the rest it is at most 16. Consequently define
$$
 \epsilon_\beta=\min(1,d+3 C_d e^{-\beta d/4}),\qquad
 |E_p[\mathrm{raw}_j\mid Z]|\le16\epsilon_\beta,\qquad
 \operatorname{osc}m\le A_X\epsilon_\beta .                     \tag{4}
$$
The periodic constants cancel **in the oscillation**, without changing their values in either source. With §2, $\epsilon_\beta\le\beta^{-\kappa}+3 e^{-\beta^{1-\kappa}/8}$ eventually. No simultaneous success of all the plaquettes at all the pivots is required. In particular (4) costs no ordinary history probability.

## 4. Exterior invariants, other energies and residual supports

Let $F=\nabla_z\log w-E_\mu\nabla_z\log w$ and take $b_G,b_L,b_C$ as in Three walls §1. These use $X-x/a$ and the normalized likelihood subtraction. The force is $\mathcal Z$-measurable. The projection onto exterior functions, i.e. the invariants of a complete conditional refresh of $T$, is $Q=E_\mu[\cdot\mid\mathcal Z]$. It keeps the full signed scalar
$$
 \bar b_G=\frac{2\pi_0(m-x/a)}{\pi_0+\pi_1},\qquad
 \bar b_L=\frac{2(\pi_1-\pi_0)}{\pi_0+\pi_1},\qquad
 \bar b_C=\bar b_G-\bar b_L .                                   \tag{5}
$$
Indeed $Q b_D=\bar b_D$ by (3). Thus $D=E_\mu[F b_D]=E_\pi[F\bar b_D]$ for $D=G,L,C$. Every positive spectral direction of $I-Q$ drops from this pairing exactly because $QF=F$. This is a projection at the core, not a statement about a different exterior generator. For refreshes of the exterior alone, the invariant subspace would instead be functions of the held interior. For instance, refreshing the complement of a full inner region leaves $b_D$ fixed if it contains both sources. The pairing then uses the prediction of $F$ on that region, not a zero mean by symmetry. For any finite group of full-support single-link heat baths, the common kernel of the sum of their complementary projections consists of functions of untouched coordinates. Each summand has nonnegative quadratic form, and equivalence with finite product Haar permits sequential elimination of the refreshed coordinates by Fubini.

In the retained norm one has
$$
 \begin{aligned}
 \|\bar b_G\|^2
   &=2\int\frac{\pi_0^2(m-x/a)^2}{\pi_0+\pi_1}\,dZ
     \le 2\operatorname{Var}_{\pi_0}m\le A_X^2\epsilon_\beta^2/2,\\
 \|\bar b_L\|^2&=2\int\frac{(\pi_1-\pi_0)^2}{\pi_0+\pi_1}\,dZ\le4,\\
 \|\bar b_C\|^2
   &=\|\bar b_G\|^2+\|\bar b_L\|^2
     -4\int\frac{\pi_0(m-x/a)(\pi_1-\pi_0)}{\pi_0+\pi_1}\,dZ .
 \end{aligned}                                                  \tag{6}
$$
The last term need not vanish. Use $\bar B_L=2$, $\bar B_G=A_X\epsilon_\beta/\sqrt2$ and $\bar B_C=2+\bar B_G$. In particular **any** retained sigma field $\mathcal V\subseteq\mathcal Z$ gives $\|E_\mu[b_D\mid\mathcal V]\|\le\bar B_D$. This covers scalar readings of all or part of a wall, all chord supports, and arbitrarily correlated coefficients on that retained set. It uses the original conditional inner product, with no harmonic degree restriction.

For small positive energies this applies simultaneously to every collar in Three walls (5). Each lifted orthonormal family consists of $\mathcal Z$-measurable functions. In fact
$$
 \sum_{j:\,0<\lambda_{s,j}\le\lambda}
    |E_\mu[b_D\psi_{s,j}]|^2
 =\sum_{j:\,0<\lambda_{s,j}\le\lambda}
    |E_\pi[\bar b_D\psi_{s,j}]|^2\le\bar B_D^2 .                 \tag{7}
$$
The constant mode is zero by centering. The positive interval is **not** declared empty. The proof is orthogonal projection in the actual collar marginal. It also applies to any disjoint union of spectral sets with the same total bound. It does not add the cost once per mode. If a different projection reads links in $T$ as well, one must keep its component of $(1-Q)b_D$. It is only the pairing with exterior functions which removes it. In particular (7) does not state any commutation of two redraws.

For all the support choices of A, prediction onto the first tangential wall is unchanged when $b_D$ is replaced by $(5)$ by the tower property. This applies to the common signed input before the angular corrections, including all of the subsequent coefficient sums with their retained scalar. The same observations give $H_{b_D}\le(1-r^m)\bar B_D^2$ in Three walls §5 by nonnegative geometric weights. The true full covariance can be bounded directly by $12\beta\bar B_D$. One may also use Three walls (9) with the improved projection cost, leaving its small unprojected error at its original value. Neither operation uses the off-shell rough estimate for an arbitrarily tilted patch.

## 5. The price in A and the original two matrices

Use the explicit $b_{\rm err}$ in A (20), (24), including the shell, angular and correction errors. With $\bar D_{\rm rest}$ exactly as in A and with $B_G=A_X/\sqrt2,\ B_L=2,\ B_C=2+B_G$, keep the original error estimate
$$
             |D-\bar D_{\rm rest}|\le12\beta B_D b_{\rm err}.
$$
This bounds the **sum with signs** over the entire residual family, not the individual unsigned branches. At every pivot use the original CG418 degree $l$, $\varepsilon=R^{-16}/[10^6(1+\beta)(1+A_X)]$ and Taylor cutoff $\lceil48e\beta+\log_2(4/\varepsilon)+2\rceil$. For nonnull squares use
$$
 \rho_{i,\phi}=\phi^2\widetilde H_i^2\,dz/Z_{i,\phi},\qquad
 Z_{i,\phi}=\int\phi^2\widetilde H_i^2\,dz,\qquad
 \widetilde H_i=\tilde a_i^2\tilde b_i .
$$
Neither (1) nor (3) modifies this measure. With $D'=\bar D_{\rm rest}$ and $u_D=\widetilde J_D/\widetilde H-D'$, use $\widetilde J_G=\widetilde J_C+\widetilde J_L$, $C'=G'-L'$ and $u_C=u_G-u_L$. The two numerator ratios are the expectations in this same trial weight of
$$
 \begin{aligned}
 L:\ &|L'|^2+2 L'\cdot u_L+|u_L|^2,\\
 C:\ &|G'|^2+|L'|^2-2G'\cdot L'\\
     &+2G'\cdot u_G-2G'\cdot u_L-2L'\cdot u_G+2L'\cdot u_L\\
     &+|u_G|^2+|u_L|^2-2u_G\cdot u_L .
 \end{aligned}
$$
These are the mixed and quadratic terms even in the outer shells $r_i\ge6R/5$. Thus for $p_{D,i}=\sup_\phi\|D'_i\|_{L^2(\rho_{i,\phi})}$ the two matrix inequalities hold at prices $p_{D,i}+12\beta B_D b_{\rm err}+R^{-16}$ in square-root units. The zero squares are null forms. Applying the same-trial triangle inequality with (6) gives
$$
          p_{D,i}\le12\beta(\bar B_D+B_D b_{\rm err}).
$$
Set $B_*=\sqrt{B_L^2+B_C^2}$ and $\bar B_*=\sqrt{\bar B_L^2+\bar B_C^2}$. Use the residual weights $\omega_i=(r_i-R)/R=(R+1-j(i))/R$ in $[0,1]$, $N_p\le2304nR^4$. For $\mathcal P$ of A (24) and the actual weighted matrix norm $\mathcal T$ this proves, for $n>0$,
$$
 \begin{aligned}
 \mathcal P/\sqrt n
 &=\left[\sum_i(\omega_i p_{L,i}^2+\omega_i^2 p_{C,i}^2)/n\right]^{1/2}
   \le576\beta R^2(\bar B_*+B_* b_{\rm err}),\\
 \mathcal T/\sqrt n
 &\le\mathcal P/\sqrt n +576\beta R^2 B_* b_{\rm err}+48\sqrt2R^{-14}.
 \end{aligned}                                                    \tag{8}
$$
The empty list costs zero. One may skip both residual errors in the direct bound $\mathcal T/\sqrt n\le576\beta R^2\bar B_*+48\sqrt2R^{-14}$ using (6) and CG418 (13) directly. No common test, history or conditional covariance across pivots was assumed. At any replacement the quadratic price of restoring a vector error of norm $e$ against a bound $u$ is at most $2ue+e^2$.

The head constants, desired leading $C_*$ and rate $\gamma>0$ precede the ordered tuple with repetitions and the separation. All the comparisons are uniform at the indicated prefixes and signs, with onsets allowed to depend on the fixed list and separation. Off one ordinary event per placement of mass at most $C_{n,h,\delta}e^{-\gamma R}$ for the whole sign family, the still-needed sufficient budget in A is
$$
                \mathcal P/\sqrt n\le\sqrt{C_*}-(48\sqrt2+1)R^{-14}.
$$
Compared to the full site scale, (8) gains a factor of order $\beta^{-\kappa}$ in the ordinary term. For $A_X=O_{n,h}(R^5)$ the bound still allows a term of order $R^7\beta^{1-\kappa}$ and the likelihood bound allows $R^2\beta$. The uncontrolled quantity in (5) is its **signed correlation with the exterior force**, including the small positive modes in (7). No smallness or lower bound on that correlation follows from the gain. A union of separate estimates would cost $2^n$ in the prefactor. No part of (2), (4) or (7) is charged to that event.

At the endpoints keep CG418 (43)–(45) as in Two free walls §6. Use the child and incoming retentions separately, adding $\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$ to the likelihood. Take $(x-d_x)/(aR_0(h,z))-(X_0-d_{X_0})/(A_0R_0(h))$ for the site difference and subtract the corrected likelihood. Retain the single lower failure $M_c e^{-4v_c}$ and the square-root motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$ with $M_c\le n(4R+1)^4$ and $v_c=6\lfloor R/8\rfloor^4$. These source costs have not been rolled into the free-patch laws. This is a finite paper estimate. The leading weighted bounds (51), a continuum limit and the mass gap do not follow.
