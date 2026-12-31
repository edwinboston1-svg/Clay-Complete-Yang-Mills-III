# Two scalar coordinates for the signed slow Wilson return

27 December 2026. Start from [S, equations (19)–(27)](SimultaneousLayerFluctuationsInThePinnedWilsonReturns4D.md) at c3d716b689. The [thick annulus](RetainedWilsonEvidenceAcrossAThickAnnulus4D.md) and [two scales](TwoScalesInTheLowSpectrumOfTheSignedWilsonBlock4D.md) estimates use positive spectral intervals of a block Laplacian. Here the projections are the **actual left and right singular projections of S (21)**. I keep the original tilt throughout. The later opposite-tilt comparison at the first variance loss does not give the probability estimate used below.

There are three results. First, for each force direction the entire retained polynomial sum has an exact two-coordinate recursion after the adjoints have been computed. There is a signed overlap loss with no factor counting modes or words. Second, there is a uniform strict bound for these overlaps from the mass removed by the prescribed masks. The bound is exponentially weak in area. Third, the remaining overlap requirement has an explicit threshold in the two original localized forms. The uniform estimate does **not** meet it.

## 1. One law, including the exterior

Use S §§1,4,6,8,9 and CG418 §§1,2,9. Fix a placement, signs, actual incoming history (possibly incomplete) and fresh argument $z$. Keep the held factors in $w$. Integrate all undisclosed links, without a future acceptance condition. For the periodically centered transported heads F112 and F123, set $H_0=\lfloor R/2\rfloor$, $u_j=32R\epsilon_j/c_{h_j}$,
$$
 X=(H_0+1)^4\sum_j u_j\psi_{h_j}(z_j),\qquad
 S_0=\sum_j u_j\sum_{v\in z_j+[0,H_0]^4}\psi_{h_j}(v).
$$
With $(a,b,x)=\int w(1,e^{S_0},X)$ and incoming $(A,B,X_0)=\int (a,b,x)\,dz$, the trial law is
$$
 p=w/a,\quad q=we^{S_0}/b,\quad d\mu=(p+q)dU/2,\quad
 F_0=\nabla_z\log w-E_\mu\nabla_z\log w .
$$
The inputs are
$$
 b_L=2(q-p)/(p+q),\quad b_G=2p(X-x/a)/(p+q),\quad b_C=b_G-b_L .
$$
Thus $D=E_\mu F_0 b_D$ for $D=L,C$. Write $B_F=12\beta$, $B_L=2$, $B_C=2+A_X/\sqrt2$, $A_X=32(H_0+1)^4\sum_j|u_j|$. These are the bounds of S (2). The two normalizations precede mixing. Neither a product over the boxes after exterior integration nor a change of evidence at a trial is used.

For $N=\lceil80\log R\rceil$ bands of S §4 let $l=\lceil N/2\rceil$. Work on the real centered invariant spaces of the full tangential walls. S §6 gives separation because every face has radial span at most one, and the multiplier of the Wilson law is interior. Free vertex gauges fix the trial frame. They preserve the masks and commute with the predictions, so both the operators below and their adjoints act within these spaces. At band $j=0,\ldots,N-1$ keep exactly
$$
 A_j=W_{\rm out}\,\mathsf{cen}\,E_\mu[1_{G_j^\circ}(W_{\rm in}\,\cdot)\mid Y_{\rm out}],
 \qquad P_j=1_{(1/4,1]}(A_j^*A_j),\quad Q_j=1_{(1/4,1]}(A_jA_j^*).
$$
Put $B_j=A_jP_j$, $E_j=A_j(1-P_j)$. Then $Q_j A_j=B_j$, the two outputs are orthogonal, and $\|E_j\|\le1/2$. This follows from the singular decomposition, with equality at the threshold allocated to the complement. No basis is fixed at a crossing.

## 2. Exact cancellation in the truncated polynomial

Fix $1<r<2$. Take $l$ orthogonal copies of each wall. On them define
$$
 (\mathcal B_j x)_a=B_j x_a,\qquad
 (\mathcal E_j x)_a=rE_j x_{a-1},\qquad 0\le a<l,\quad x_{-1}=0.
$$
Set $T_j=\mathcal B_j+\mathcal E_j$ and $\Pi_j=\operatorname{diag}(Q_j)$. These are auxiliary maps under the same marginal. For $k=4/r^2$,
$$
 \|\mathcal B_j x\|^2+k\|\mathcal E_j x\|^2\le\|x\|^2.                 \tag{1}
$$
Indeed sum the two input projection energies and drop the final overflowing fast slot. The ranges are in $\Pi_j$ and $1-\Pi_j$ respectively.

Let $t$ be a unit force direction, $g=E_\mu[t\cdot F_0\mid Y_{\rm last}]$, $x_0=(E_\mu[b_D\mid Y_{\rm first}],0,\ldots,0)$ and $y_N=(r^{-a}g)_{a<l}$. Compute **original** suffixes $y_j=T_j^* y_{j+1}$ backwards. Before compression, slot $a$ is $r^a$ times the coefficient of degree $a$ in the partial product of $B_j+\zeta E_j$, by induction. Dropped degrees never return. Consequently
$$
 t\cdot D_{\rm slow}=\langle x_0,y_0\rangle,\quad
 \|y_N\|^2\le C_r B_F^2,\qquad C_r=\sum_{a<l}r^{-2a}.                 \tag{2}
$$
Use $\widehat v=v/\|v\|$ with $\widehat 0=0$. Define
$$
 u_j'=\widehat{\Pi_j y_{j+1}},\qquad v_j'=\widehat{(1-\Pi_j)y_{j+1}} .
$$
In forward order replace the full update by
$$
 a_j=\langle\mathcal B_j x_j,u_j'\rangle,\quad
 c_j=\langle\mathcal E_j x_j,v_j'\rangle,\qquad
 x_{j+1}=a_j u_j'+c_j v_j'.                                      \tag{3}
$$
The discarded components are orthogonal to $y_{j+1}$, even in the zero cases. Hence $\langle x_{j+1},y_{j+1}\rangle=\langle x_j,y_j\rangle$. This is an exact cancellation for the **sum** in S (23). At each step, the scalar $a_j$ sums the signed singular coefficients over all retained degrees before squaring. For instance its numerator before normalizing the slow suffix is
$$
 \sum_{a<l}\sum_{\sigma_{j,h}>1/2}
 \sigma_{j,h}\langle x_{j,a},e_{j,h}\rangle
              \langle f_{j,h},y_{j+1,a}\rangle
$$
for any right and left singular pairs $(e_{j,h},f_{j,h})$. The same two lines work for $L,G,C$ at fixed $t$. In particular $(a_j,c_j)_C=(a_j,c_j)_G-(a_j,c_j)_L$ by linearity, including when the denominator of a line is zero.

After the first band (3) is multiplication by the two by two matrix with rows
$\big(\langle\mathcal B_j w,u_j'\rangle\big)_w$ and
$\big(\langle\mathcal E_j w,v_j'\rangle\big)_w$, where $w=u_{j-1}',v_{j-1}'$.
This reduces the forward coordinates. Obtaining the suffixes still requires the full adjoints. There is no rank assertion about $A_j$.

Set $d_j=1-a_j^2/\|x_j\|^2$ at nonzero $x_j$ and $d_j=1$ otherwise. By (1), $0\le d_j\le1$ and
$$
 \|x_{j+1}\|^2=a_j^2+c_j^2
 \le a_j^2+(\|x_j\|^2-\|\mathcal B_j x_j\|^2)/k
 \le [1-(1-1/k)d_j]\|x_j\|^2.                                \tag{4}
$$
In particular one can keep the sharper middle expression, saving the squared discarded slow component divided by $k$. Cauchy at the end gives
$$
 |t\cdot D_{\rm slow}|^2\le C_r B_F^2 B_D^2
 \prod_{j<N}[1-(1-r^2/4)d_j]
 \le C_r B_F^2 B_D^2\exp[-(1-r^2/4)\sum_{j<N}d_j].              \tag{5}
$$
One can replace $B_D^2$ by the actual initial prediction energy and $C_r B_F^2$ by $\|y_N\|^2$. The loss uses the **compressed** arrivals. Substituting independently computed full forward arrivals in (4) would change the recursion.

Use the three fixed frame directions and sum their bounds, using their individual $\|y_N\|^2$ (sum at most $C_r B_F^2$). Alternatively take $t$ in the direction of the result for a norm proof. The fixed frame calculation needs no such choice. Every operation is measurable by the kernel and spectral calculus argument of S §§4,8, followed by finite sums and normalization off zero.

A second version uses just one copy, $T_j=A_j$, **without** dropping the fast output. Then (1) holds with $k=4$, (2) has constant one and gives $D_{\rm reg}$. This version bypasses the polynomial tail in the comparison to the original current. More generally, for this version only, a threshold $\sigma>\alpha$ gives $k=\alpha^{-2}$ for any $0<\alpha<1$. A claim of decay from (1) alone fails on one perfectly aligned slow line with $A_j=1$, constant unit endpoints. This example addresses the abstract inference only.

## 3. An unconditional bound on the actual masked singular values

For sufficiently large $R$, $n>0$, put
$$
 b_0=\lceil1000\beta\rceil+1,\quad
 h=\left\lfloor m/(b_0+4)\right\rfloor,\quad
 \eta=\exp(-1200 R^3),\qquad \theta=(1-\eta)^h ,
$$
where $m$ is the number of internal levels per band in S §4. Then
$$
 \Pr_\mu(G_j^\circ\mid Y_{\rm in},Y_{\rm out})\le\theta,\qquad
 \|A_j\|\le\theta,\qquad d_j\ge1-\theta^2.                      \tag{6}
$$
The estimate uses one box and has no multiplier in the exponent for the number of boxes. It concerns the masks already present in S. It does not give this bound for the unmasked transfer.

**Energy inside a slab.** In one box choose $b_0$ consecutive positive 1-coordinate levels with two levels of clearance on both sides, inside the band. Only the central portion of this face is used. Take a rectangular prism on those levels with transverse interval
$[-\lfloor s_{\max}/2\rfloor-3b_0,\lfloor s_{\max}/2\rfloor+3b_0]$
in each other direction, where $s_{\max}$ is the last level of that slab. Its transverse absolute coordinates are strictly less than the first level eventually, since $b_0=O(\log R)$. Hold the complement of the internal links of this prism. This includes the two endpoint walls. All links used below are free of the original pins and the source.

For a cube of side $b_0$ vertices in this prism let $D_p=|1-U_p|^2$ and $E$ be the sum over internal faces. Uniformly in its exterior,
$$
 E_{\rm held} E \le 72 b_0^4/\beta.                              \tag{7}
$$
Here are constants for the argument of [Free buffer §1.1](FreeBufferAndLocalSignedEvidenceInTheWilsonTrial4D.md). Boundary energy is at most $768b_0^3$. Thus $E_{\rm held}\exp(\beta E/2)\le e^{768\beta b_0^3}Z(\beta/2)/Z(\beta)$ with free cube integrals. In the free integral fix the tree of positive links with preceding coordinates zero, translate its transports to one and retain $d\le3b_0^4$ independent Haar links. For each remaining $\mu$ link use the square one step back in the first earlier positive coordinate $\nu$. Both $\nu$ links lie in the tree, and the earlier $\mu$ link has smaller base coordinate sum. Integrating in decreasing order, dropping unused faces, and using $2-2\cos t\ge4t^2/\pi^2$ gives $Z(\beta/2)\le(16\beta^{-3/2})^d$. For the lower bound take angular radius $1/(5\sqrt\beta)$ on the remaining links, of individual mass at least $c/(125\beta^{3/2})$, $c=8/(3\pi^3)$. Each internal face then costs at most $16/(25\beta)$. Jensen gives (7) since $2(768/1000+96/25+3\log(2000/c))<72$. The tree change is only in the free partition functions.

At each of the $b_0-2$ interior levels $s$ take the $P_s$ patches of S §7, one per designated vertex $v$. In the $(0,2)$ square use the direction 2 link at $v+e_0$ on even levels and at $v$ on odd levels. Both are outside the $(0,3)$ square. Write $D_e$ for the sum of the six incident deficits. No face contains two selected links. On the same level their bases differ by at least four in a transverse coordinate. At adjacent levels a shared face would require the parallel links to differ just by $e_1$, excluded by the stagger in direction 0.

Tile the transverse coordinates by cubes of $b_0$ vertices with a uniform grid shift, keeping the normal interval fixed. Each counted face is internal to a tile with probability at least $(1-1/b_0)^2$, since its normal coordinates are already in range. All tiles meeting these faces fit the prism. At most $(R/b_0+5)^3$ tiles meet them. Sum (7), conditional on the prism exterior, and average the translations. Some internal level satisfies
$$
 \sum_{e\text{ selected at }s}\beta E_{\rm held}D_e
 \le\frac{72 b_0^4(R/b_0+5)^3}{(b_0-2)(1-1/b_0)^2}
 \le 74R^3                                                     \tag{8}
$$
eventually since $\beta\to\infty$ and $b_0/R\to0$. At this level take the $\lfloor P_s/2\rfloor+1$ smallest expected costs. Their sum is at most $38 R^3$ eventually. These choices depend only on the held data. Ties can be broken in lattice order.

**Forcing the designated failures.** Conditional on all other links the chosen links at this level have a product kernel since they share no face. At one such link the quaternion of its $(0,2)$ face has density $e^{tq\cdot U}/Z(t)$ against Haar with $0\le t\le12\beta$. For the old link the local exponent is $12\beta-\beta D_e$. Changing the face to angle at most $r_0=1/(32\sqrt{1+12\beta})$ changes the link in chord by at most $\sqrt{D_e}+r_0$. Each incident holonomy changes by that same chord. The new incident sum $D'_e$ satisfies
$$
 D'_e\le2D_e+12(\sqrt{D_e}+r_0)^2,\qquad
 \beta D'_e\le26\beta D_e+1.
$$
For $t\ge6\beta$ the polar integral gives $Z(t)\le16 e^t t^{-3/2}$ using $1-\cos v\ge2v^2/\pi^2$. Thus the cap probability is at least
$c r_0^3 t^{3/2}e^{-26\beta D_e-1}/16$.
For $t<6\beta$ use $Z(t)\le e^t$ and $\beta D_e\ge12\beta-t>6\beta$. Then $(3/2)\log(1+12\beta)\le18\beta\le3\beta D_e$. In both cases the conditional probability is at least
$$
                  \exp(-24-29\beta D_e).                        \tag{9}
$$
This inequality holds at **every old value**. In the cap the imaginary part has length at most $r_0$, hence that patch fails regardless of the other square. Multiply (9), integrate the old values and the other prism links and use Jensen. The chosen majority fails with conditional probability at least $\exp[-(24+29\cdot38)R^3]\ge\eta$, since $P_s\le R^3$. This lower bound on a subset of the bad event is compatible with the upper bound of S (19).

Pack $h$ disjoint slabs with their clearance. For each prism the event that all its internal levels pass the patch count in this box is measurable on its internal links. Its conditional probability given all other links is at most $1-\eta$. Successive conditioning proves the first part of (6) without independence. For centered projected unit-ball tests $f,g$ at the two ends, the restricted pairing has modulus at most
$\frac12 E[1_{G_j^\circ}(|f|^2+|g|^2)]\le\theta$.
Centering drops against a centered output. This proves the operator bound and then (6) from $|a_j|\le\|\mathcal B_j x_j\|$. In particular S (23) may use the strictly smaller singular interval $(1/4,\theta^2]$ for $A_j^*A_j$.

For example $|D_{\rm reg}|\le B_F B_D\theta^N$ directly. In the retained sum one can use
$$
 |D_{\rm slow}|\le B_F B_D
 \min\left\{\theta^N+2^{1-l},\quad
 \sqrt{C_r}\,[1-(1-r^2/4)(1-\theta^2)]^{N/2}\right\}.           \tag{10}
$$
Here the first tail is the coefficient estimate of S §8 applied to the masked product alone. The lower bound on $1-\theta^2$ furnished by this calculation has size of order $h e^{-1200R^3}$. Its sum over the bands goes to zero. This strict improvement in the masked norm is smaller than the existing allowance to restore the omitted shells.

## 4. The two Gram prices

At every pivot use CG418 (12)–(14) unchanged, with its own polynomial degree, cavity masses and $\widetilde H_i=\tilde a_i^2\tilde b_i$. Use the full pinned ratios above before passing back to the cavity convention. Define $M_{D,i}(z)$ by summing (5) in its product form for the three fixed directions, replacing $C_r B_F^2$ by the individual terminal energies as explained there. Take the minimum with the square of (10). Set
$$
 Z_{i,\phi}=\int\phi^2\widetilde H_i^2 dz,\quad
 p_{D,i}^2=\sup_{Z_{i,\phi}>0}
    \frac{\int\phi^2\widetilde H_i^2 M_{D,i}\,dz}{Z_{i,\phi}},
 \quad U^2=\sum_i(\omega_i p_{L,i}^2+\omega_i^2p_{C,i}^2),
 \quad\omega_i=(r_i-R)/R .
$$
The supremum is over the original admissible tests. Then $s_{D,i}\le p_{D,i}$ and $S_*^2\le U^2$. No lower bound on $Z$ is needed. At fixed $z$ take the vector norm only after subtracting the two signed terms. In particular
$|\widetilde J_C|^2=|\widetilde J_G|^2+|\widetilde J_L|^2-2\widetilde J_G\cdot\widetilde J_L$
also for $r_i\ge6R/5$.

Put $\Delta=\Xi/(1-\Xi)+2^{1-l}$. By S (23) and CG418 (13), $\widetilde J_D/\widetilde H_i$ differs from $D_{\rm slow}$ by at most $B_F B_D\Delta+R^{-16}$. Minkowski with the **same** weight $\phi^2\widetilde H_i^2$ gives the two matrix inequalities of CG418 (51) with prices
$$
 a_i=p_{L,i}+B_F B_L\Delta+R^{-16},\qquad
 b_i=p_{C,i}+B_F B_C\Delta+R^{-16}.                             \tag{11}
$$
A null square gives zero directly. For the one-copy version use the bound on $D_{\rm reg}$ from (4) with $k=4$, omitting $2^{1-l}$ in (11). This second route is directly to (51). To bound $s$ from it add the tail back. One can minimize the two valid prices separately. Using $N_p\le2304 nR^4$, the weighted price $\mathcal T$ obeys
$$
 \mathcal T\le U+
 576\sqrt n\,\beta R^2\sqrt{4+(2+A_X/\sqrt2)^2}\Delta+
 48\sqrt{2n}\,R^{-14}.                                         \tag{12}
$$
Thus the remaining sufficient condition for budget $C_*n$ is $U/\sqrt n\le\sqrt{C_*}-(48\sqrt2+1)R^{-14}$ eventually by S (27). For example $p_{D,i}\le J_D/R^2$ gives $U^2\le2304(J_L^2+J_C^2)n$ by [root 2941, weighted](Aperanton/WeightedWilsonGramComparisonOnTheSameTrial4D.lean). Require slack for (12) if the budget is prescribed.

For a concrete stronger sufficient test take $r=\sqrt2$, so $C_r\le2$. For every nonzero direction price it suffices at each trial to have
$$
 \sum_{j<N}d_j\ \ge\quad
 2\log\left(2B_F^2 B_D^2 R^4/J_D^2\right),\qquad J_D>0 .       \tag{13}
$$
Indeed substitute this into (5) and sum with the separate terminal energies. For the likelihood this asks for $8\log R+O(\log\log R)$, and for the signed correction $28\log R+O_{n,h,\delta}(\log\log R)$ on the two-loop schedule. In particular any eventual means strictly above $1/10$ and $7/20$ by fixed margins suffice. The analogous one-copy thresholds for (51) are $1/15$ and $7/30$. This calculation uses $B_C=O_{n,h}(R^5)$, $\beta=O_\delta(\log R)$ and natural logarithms. Vanishing inputs or terminal components cost zero. A large signed cancellation between slots in (3) helps (13), while squaring the slots first can lose it.

**Open estimate.** Neither (6) nor the exact cancellation proves (13) or the weaker integrated budget on $U$. Fix the head normalizations, leading price and $\gamma>0$ before the ordered tuple with repetitions. The required budget must hold simultaneously for its signs outside one ordinary history event per placement of probability at most $C_{n,h,\delta}e^{-\gamma R}$, allowing tuple-dependent onset. A union over sign-specific estimates costs $2^n$ in the prefactor. There is no history deletion in (6). Small mass of bad patches under a pinned trial is not this history estimate. No lower bound disproving (51) follows either.

For exact features CG418 (22),(52) give the uncut square-root compensator bound
$$
 \sqrt{V_\epsilon}\le\frac{\pi}{\sqrt8}
       \left(\frac{\mathcal T}{1-\tau_{\rm loc}}+48\sqrt{2n}R^{-14}\right).
$$
For approximate upper matrices use the corresponding feature inflation of (52). Only then restore (43)–(45). Keep
$\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$
and the two ordinary terms
$(x-d_x)/(aR_0(h,z))-(X_0-d_{X_0})/(A R_0(h))$
before subtracting the corrected likelihood. Use the large cubes of S §9, $v_c=6\lfloor R/8\rfloor^4$, $M_c\le n(4R+1)^4$. Add $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$ at square-root level and $M_c e^{-4v_c}$ once to ordinary failure. The empty list has zero cost.

## 5. Formal scope

[The Lean module](Aperanton/SignedSlowOverlapsAtAPinnedWilsonTrial4D.lean) proves the Hilbert space and scalar steps. Use the common lifts into the direct sum of copies of the full trial $L^2$ space. In `register` use the input energy, slow energy and shifted fast energy. For `traverse` use the unprojected slow output and the **line-projected** fast output. `signed_return` assembles the two-line recursion and the product bound. The adjoint hypothesis for the projected fast output follows by the fast instance of `direction_pair`, the split by `lines_split`, and orthogonality by range membership. `lines_pair` gives both cancellations at once. `row` and `lines_signed` supply (3). `step_loss`, `product_loss` and `endpoint` give (4)–(5). For (11), `localized` takes $J=|\widetilde J_D|$, $u=|D_{\rm slow}|$ with the reverse triangle inequality. It works for integrable majorants across discontinuities of the projections. `missing_mass`, `redraw_cost`, `shell_failure` and `uniform_deficit` check the numerical and expectation implications in §3. The geometric counts, Wilson disintegration, cap integrals, spectral identification, and instantiation on the actual histories are paper arguments. The Lean results take their indicated hypotheses explicitly.
