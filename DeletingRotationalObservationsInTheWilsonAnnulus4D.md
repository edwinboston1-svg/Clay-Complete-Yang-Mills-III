# Deleting rotational observations in the Wilson annulus

27 December 2026. The signed covariance of the two **changes** of rotational prediction after deleting observations on large patches is small. This holds even against an arbitrary bounded function of all the retained observations. I give a bound for this part of the surviving scalar of [Central signs](CentralSignsAndNoisyRotationsAtTheWilsonTrial4D.md) (N), and a loss estimate in many separate bands for the part that remains. The estimate on the remaining scalar does not close CG418 (51).

## 1. The probability space

Keep N §1, in particular both F112 and F123, $u_j=32R\sigma_j/c_{h_j}$, the two ordinary periodic centers, $X$, $T$, $A_X$ and the whole actual stopping prefix and common physical trial. The separate incoming probabilities use $w/A_0,wT/B_0$. The likelihood increment is $\log(b/a)-\log(B_0/A_0)$, subtracted from $x/a-X_0/A_0$. Write $p=w/a,\ q=wT/b$ at the child, and only here form the probability $\mu=(p+q)/2$. In the rest of the note use the centered variables
$$
 f=F-E_\mu F,\quad b_L=2(q-p)/(p+q),\quad
 b_G=2p(X-x/a)/(p+q),\quad b_C=b_G-b_L .
$$
They are respectively exterior and interior, since $q/p=aT/b$. Their expectations against each other give $D=E_\mu[f b_D]$ for $D=L,G,C$. Take absolute bounds $B_f=24\beta$, $B_L=2$, $B_G=2A_X$, $B_C=2(A_X+1)$. For $L^2$ one may still use N (13) for the corresponding predictions. The calculation at each pivot is made anew in its own conditional space.

Use a cubical band at all centers between levels $s,t$ within N's annulus, of width $w_0=t-s$. On the edges of the band draw the observations $V$ of N (1). For a set $E$ of edges write $W=V_{E^c}$ for the retained observations. No links are removed from the physical lattice. Write
$$
 P_E=E_p K_E,\qquad Q_E=E_q K_E,\qquad
 d\nu_E=(P_E+Q_E)dW/2 ,
$$
where $K_E$ is the product over the retained edges only. The conditional field law at $W$ is $(p+q)K_E/(P_E+Q_E)$. Thus the observation predictions of $b_L,b_G$ are respectively
$$
 2(Q_E-P_E)/(P_E+Q_E),\qquad
 2\,E_p[(X-x/a)K_E]/(P_E+Q_E).
$$
The prediction of $f$ is $E_{p+q}[FK_E]/(P_E+Q_E)-E_\mu F$, with $E_{p+q}$ denoting the sum of the two integrals. These are full joint densities over the boxes. Write $\nu=\nu_\varnothing$ for the law before deletion.

## 2. Permitted deletions

Put $l=\lceil64\log_2 R\rceil$ and take $w_0\ge16l$. Use the graph of faces in N §5, including adjacency within one 3-cell. Call a face erased if it has any edge in $E$. Group erased faces into components by allowing jumps of graph distance at most $2l+2$ between erased faces. Require each component to span at most $w_0/2$ in **minimum vertex radius**. This admits arbitrarily many separated components and all simultaneous supports within them. For instance one may delete all observations in disjoint patches whose erased faces have these radial diameters and whose mutual graph distances exceed $2l+2$. The condition applies to any edge subset inside such patches. A single radial interval of edge bases of width $w_0/3$ is allowed at late onset, including all angular positions. The first and last thirds of a band separately are also allowed.

In N's exchange mark erased faces compulsory. On erased links choose the sign section from a fixed unit reference in place of $V_e$. There is no observation likelihood on those edges. Retain $c=\partial(s^0+s^1)$ from the relative link signs on the whole band. The face signs of the lift products are separate as in N (6). On every inactive face the net central parity of the transformation is zero by N (9), even for two odd raw subset parities. Every active face is either exchanged in full or unchanged in product. This applies to an erased face however far apart the fields there. The two boundary restrictions of N (9) apply on these bands as well.

Any simple active crossing now has at least $l$ consecutive nonerased active faces. Otherwise consecutive erased visits have graph distance at most $l+1$, hence are all in one erased component. Its radial span together with both end runs is at most $w_0/2+2l+2<w_0-1$. Without any erased visits the result follows from the original width. Consequently only a path of $l$ nonerased faces needs to be counted.

For bounded raw observables $a_-$ inside the band and $a_+$ outside it, use two conditionally independent samples given $W$ from the displayed $\mu$ posterior, integrated under $\nu_E$. The one-copy marginals with observations are precisely $\mu K_E$. In the density of the pair the only observation denominator is $(P_E+Q_E)/2$ after writing both raw probabilities as $\mu$. The inside multiplier is $(1/a+T/b)/2$ in each copy and does not move. The one-copy rough estimates hold by taking the average of the two estimates under the true children. The graph count of N §6 on a specified nonerased path applies verbatim, since (2) there is needed only on its observed edges. With $M_A=6n(2R+1)^4$ we have
$$
 \Pr(\text{active crossing})\le 2 M_A\,2^{-3l}=:\epsilon ,
 \qquad \epsilon=O_n(R^{-188}).                                \tag{1}
$$
This probability averages over the observation. It is not claimed conditionally at each fixed $W$.

Let $|a_\pm|\le B_\pm$ and allow an inner product with one or both variables vector valued. For any measurable $|g(W)|\le1$, the exterior exchange cancels $g(W)\Delta a_-\Delta a_+/2$ off the crossing. In particular
$$
 \int |\operatorname{Cov}(a_-,a_+\mid W)|\,d\nu_E
 \le 2B_- B_+\epsilon .                                         \tag{2}
$$
For a vector covariance test with its measurable unit direction at $W$ and use the Euclidean bound. One may also interchange the roles of the two ends. At an interface place both boundary tangent sets inside the band, taking an endpoint observable only on its own boundary and the side beyond it. The map fixes the inner tangents and exchanges the outer tangents, as required.

## 3. A signed part of the retained scalar paid without any inverse

Let $y_\pm=E[a_\pm\mid V]$, $y_\pm^E=E[a_\pm\mid W]$, $u_\pm=y_\pm-y_\pm^E$. These fields use conditional expectation in the same $\nu$ inner product. By the conditional covariance identity and (2) twice,
$$
 \int\left| E_\nu[u_-u_+\mid W]\right|d\nu_E
 \le 4 B_-B_+\epsilon .                                         \tag{3}
$$
Indeed the conditional product is the covariance given $W$ minus the forecast at $W$ of the covariance given $V$. Both linear cross terms of a retained prediction against the other change vanish conditionally at $W$. This proves (3) without replacing a covariance by a product of norms. It holds for $a_-=b_C$ and $a_+=f$ with the original subtraction, as well as for $b_L$. It controls the signed sum of **all** angular changes in these patches against any retained coefficient of norm at most one. It requires no identification of raw Haar orthogonality with normalized prediction orthogonality.

Over a nested sequence of admissible deletions the net change of the signed product is bounded by (3) for the final deletion. The signs matter. Adding absolute values of the constituent increments would be a stronger estimate and is not justified here. A union spanning the entire band need not be admissible. Neither (2) nor (3) can be used successively with arbitrary additional deletions to conclude that the entire scalar vanishes.

## 4. A bound on simultaneous angular contrasts across successive bands

Use $w_0=\lfloor\sqrt R\rfloor$ and $q_0=\lfloor(\lfloor7R/8\rfloor-\lfloor5R/8\rfloor)/(2w_0)\rfloor$. Start $q_0$ consecutive bands from each end of N's annulus. Bands can share their interface. Work outwards for $A=b_L,b_C$ and inwards for $A=f$, with $|A|\le B_A$. In either direction use the decreasing sigma fields of all raw links from interface $j$ to the receiving end of the lattice, including that tangential interface. For the outward pass these are the fields on and outside the union of boxes, including all revealed data. For the inward pass use the union of the closed inner boxes. Write
$$
 x_j=E_\mu[A\mid\mathcal H_j],\qquad v_j=\|x_j\|_2^2,\qquad
 j=0,\ldots,q_0 .
$$
Each $x_j$ is a function of the interface by raw separation. The side factors of the law can couple boxes. At the next interface $E_\mu[x_j\mid\mathcal H_{j+1}]=x_{j+1}$, hence $v_j-v_{j+1}=\|x_j-x_{j+1}\|^2$.

In band $j$ between interfaces $j$ and $j+1$, let $y_j=E[A\mid V_j]$, $y_j^E=E[A\mid W_j]$. Use just the auxiliary noise of this band. The variables observed there lie in $\mathcal H_j$ before adding independent noise, so these are also the predictions of $x_j$. In particular $\|y_j\|^2\le v_j$. By (2) with $a_-=A,a_+=x_{j+1}$ or the reversed roles,
$$
 v_{j+1}\le E[y_j^E\cdot E(x_{j+1}\mid W_j)]+2 B_A^2\epsilon
        \le (\|y_j^E\|^2+v_{j+1})/2+2 B_A^2\epsilon .
$$
For the reverse pass the boundary tangents carrying the exterior observable exchange and the interior observable stays fixed. Thus in each band
$$
 \underbrace{v_j-\|y_j\|^2}_{\text{loss in the full observation}}
 +\underbrace{\sup_E\|y_j-y_j^E\|^2}_{\text{loss on deletion}}
 \le v_j-v_{j+1}+4 B_A^2\epsilon .                              \tag{4}
$$
The supremum is over deterministic permitted edge sets at this prefix and argument. It is finite, regardless of how many such sets there are. The identity $\|y_j\|^2=\|y_j^E\|^2+\|y_j-y_j^E\|^2$ uses the exact observation law. The two charges spend the same telescoping loss once. The comparisons used for different $E$ are integrated inequalities, so there is no probability union over masks.

Equation (4) gives a simultaneous bound on angular contrasts. Use
$$
 \delta_j(A)=\frac{v_j-\|y_j\|^2+\sup_E\|y_j-y_j^E\|^2}{v_j}
 \quad(v_j>0),\qquad
 S_A=\sum_{j=0}^{q_0-1}\delta_j(A)
$$
with $\delta_j=1$ at zero. For any permitted union $E$ consider any orthonormal family $h_i$ in $L^2(\nu)$ satisfying $E_\nu[h_i\mid W_j]=0$. Arbitrary joint dependence on retained coordinates is allowed subject to this condition. Then
$$
 \sum_i|\langle y_j,h_i\rangle_\nu|^2\le\delta_j(A)v_j .          \tag{5}
$$
For vector $y_j$ use the sum over components. Bessel applies to $y_j-y_j^E$ in the actual conditional norm. For example take functions of any sets $T_i\subset E$ and arbitrary other observations and subtract their actual predictions given all coordinates off $T_i$. The tower gives zero conditional average off $E$ and orthogonalization within their span preserves it. The bound includes nonlinear simultaneous supports in arbitrarily many separated patches. For other choices of $E$ one has (5) separately, without a bound on the sum of their left sides. The same coefficient test is valid with trial-dependent families by conditioning first, then integrating with the original test probability.

Iteration of (4) yields
$$
 v_{q_0}\le v_0 e^{-S_A}+4 q_0 B_A^2\epsilon .                   \tag{6}
$$
The two outputs predict on equal or ordered separated walls in the remaining middle. By the same conditional separation their inner product under the actual joint law equals $D$ for $A=b_D$ paired with $f$. Thus
$$
 |D|\le B_f B_D
   \left\{e^{-(S_f+S_{b_D})/2}+4\sqrt{q_0\epsilon}
                              +4q_0\epsilon\right\}.            \tag{7}
$$
This is an unconditional finite estimate on the physical currents. It bounds any channel with $S_f+S_{b_D}\ge80\log R$ by $2 B_fB_D R^{-40}$ eventually. If the sum is smaller, for more than half the band indices both losses satisfy $\delta_j< 160\log R/q_0$ (use the two directions' own bands). In particular the surviving signals have small projection relative to their entry norms on **every** family (5) there even though the deleted patches may be of growing diameter. A scalar predicted from redundant measurements on the complement of each allowed deletion is still possible.

## 5. Evaluating a lower bound for the losses

One can bound $\delta_j$ on all modes by comparing just two thin retained slabs. Here are details and the size of the resulting cost. For this purpose also allow deletions of all edges except the edges in either of two interior closed radial slabs of width $3l+6$, disjoint within band $j$. The deleted parts can be larger than $w_0/2$. Nevertheless every crossing has a run of $l$ consecutive nonerased faces inside the retained slab, by taking the part between the last visit to its inner level and the first subsequent visit to its outer level. Thus (1)–(7) still hold with these two choices added to the supremum.

Write $P_1,P_2$ here for orthogonal projections on the two individual observation sets in the full space of $\nu$ at this band. Let $M_0=4n(2R+1)^4$, bounding the number of links in a slab. Conditional on everything off the first slab's links, their density under $\mu$ against probability Haar is at least $\alpha=\exp(-24\beta M_0)$. Indeed at most six faces per link have log oscillation $4\beta$ each, the two sources miss these edges and the common density divisor cancels. The same remains true given the other observation set by integration. Each kernel (1) of N also integrates to one in the raw coordinate against Haar. Therefore the conditional distribution of the first observations given the second dominates $\alpha$ times product Haar. Its unconditional density is at most $m^{3 M_0}$ since $|\sin(m\theta)|\le m|\sin\theta|$. For $\lambda=\alpha m^{-3M_0}$ this proves domination by $\lambda$ times the **true first marginal**. The remaining probability kernel after subtraction preserves that marginal on averaging. Hence $\|P_2 h\|\le(1-\lambda)\|h\|$ for centered first-slab functions $h$, including vectors.

If $\|y_j\|^2\le v_j/2$ there is already a loss at least $1/2$ relative to the entry. Otherwise put $r^2=v_j\delta_j$. Then $\|(1-P_i)y_j\|\le r$. For $h=P_1 y_j$ this gives
$$
 \sqrt\lambda(\sqrt{v_j/2}-r)
 \le\sqrt\lambda \|h\|\le \|(1-P_2)h\|\le2r .
$$
Consequently $\delta_j\ge\lambda/18$ in either case. This estimate includes all collective directions. It is much too small, since $q_0\lambda\to0$. No rate of order $\log R/q_0$ follows from this comparison.

A sharper version uses two such slabs around one quarter and three quarters of the band. Their separating distance is eventually greater than $16(\lceil\beta\rceil+4)$. Fix arbitrary two values each of the observation sets. The two sets of noisy likelihoods are inside and outside data for [Free buffer (1)](FreeBufferAndLocalSignedEvidenceInTheWilsonTrial4D.md), with $w(1/a+T/b)/2$ as the common pinned weight. Their zero sets cause no problem by adding a positive constant to each likelihood and then taking the limit, since all four integrals are positive. The middle half of the separating interval permits the translated energy cubes and the $160 n R^3$ times width vertex count of [Two scales §3](TwoScalesInTheLowSpectrumOfTheSignedWilsonBlock4D.md). Thus the logarithmic cross ratio of the joint observation density is bounded in absolute value by
$$
 B_n=nR^3[2^{26}(2+96L^2)+1536\beta/L+768\beta/R],\qquad
 L=\lceil\beta^{1/3}\rceil .
$$
Multiplying the density at the requested pair by the density at an arbitrary second pair, applying the cross ratio and integrating the second pair proves domination by $e^{-B_n}$ times the two true marginals' product. One may therefore replace $\lambda$ by $e^{-B_n}$ in the preceding argument. Even this gives $q_0\lambda\to0$.

## 6. Original square and the common event

For the deletion of §3 use $D_E^\circ=E[y_-^Ey_+^E]$ with $a_-=b_D,\ a_+=f$. Then
$$
 D^\circ-D_E^\circ=E[u_-u_+],\quad
 |D^\circ-D_E^\circ|\le 4 B_fB_D\epsilon,\quad
 |D-D_E^\circ|\le 2 B_fB_D\epsilon .                            \tag{8}
$$
The two inequalities come respectively from (3) and (2), so the second needs no further charge. The signed prediction at any common mask is $C_E^\circ=G_E^\circ-L_E^\circ$. These integrals are taken before any angular square. The first estimate in (8) bounds just the signed part removed from N's observation scalar if the band is N's whole annulus.

For the multiband estimate put $I_D=1_{\{S_f+S_{b_D}<80\log R\}}$ at the actual prefix and trial. From (7)
$$
 |D|\le B_f B_D(I_D+2R^{-40})
$$
eventually. The original two test probabilities are $d\rho_{i,\phi}^\sigma=\phi^2\widetilde H_i^2 dz/Z_{i,\phi}$, $Z_{i,\phi}=\int\phi^2\widetilde H_i^2 dz$, $\widetilde H_i=\tilde a_i^2\tilde b_i$. They are used separately for their own optimizing nonnull squares with the original degree. Use $D'=D_E^\circ$ for (8), or $D'=D$ for (7). For the latter the indicator is only an upper estimate, with no separate truncation of the two currents. Define $v_D=\widetilde J_D/\widetilde H_i-D'$, so $v_C=v_G-v_L$ with the same choice of argument and mask. The two integrands are
$$
\begin{aligned}
 &|L'|^2+2L'\cdot v_L+|v_L|^2,\\
 &|G'|^2+|L'|^2-2G'\cdot L'
   +2(G'-L')\cdot(v_G-v_L)+|v_G|^2+|v_L|^2-2v_G\cdot v_L .
\end{aligned}
$$
This retains the mixed current of CG418 (11) throughout the outer shells. From (8) the two Gram numerators are at most
$$
 \left[(\sup_\varphi\int |D_E^\circ|^2 d\rho_{i,\varphi}^\sigma)^{1/2}
                +2B_fB_D\epsilon+R^{-16}\right]^2 Z_{i,\phi} .
$$
Alternatively (7) bounds them by
$$
 \left[B_fB_D(\sup_\varphi\int I_D\,d\rho_{i,\varphi}^\sigma)^{1/2}
                +2B_fB_D R^{-40}+R^{-16}\right]^2 Z_{i,\phi} .
$$
Use CG418 (13) in both, with null forms automatic. These prices include the linear and quadratic errors by the triangle inequality in the original test norm.

For the second route define
$$
 K_\sigma^2=\frac{B_f^2}{n}
 \sum_{i,D} w_{D,i}B_D^2\sup_\varphi\int I_{D,i}\,d\rho_{i,\varphi}^\sigma ,
 \quad w_{L,i}=\omega_i=(r_i-R)/R=(R+1-j(i))/R,\quad w_{C,i}=\omega_i^2 .
$$
At $n>0$ the actual list length bound $2304nR^4$ yields
$$
 \mathcal T/\sqrt n\le K_\sigma+
     96R^2 B_f\sqrt{B_L^2+B_C^2}\,R^{-40}+48\sqrt2 R^{-14}.
$$
For $\mathcal P/\sqrt n$ keep the first two terms and replace the last by the bound $R^{-14}$ eventually from [Local angular loss (20),(24)](LocalAngularLossInTheInvariantWilsonTransfer4D.md). The middle term is at most $R^{-16}$ eventually. For the first route replace $B_fB_D\sqrt{\sup\int I_D}$ by the displayed norm of $D_E^\circ$ in the list and $R^{-40}$ by $\epsilon$ in the middle term. The errors still pay. All forecasts, normalizations and variances in (4)–(7) are computed per pivot, not telescoped across the list. The empty list costs zero.

The constants are fixed before the ordered tuple. All comparisons hold simultaneously for all signs at each ordinary history. The remaining sufficient estimate is $\max_\sigma K_\sigma\le\sqrt{C_{\rm tar}}-(48\sqrt2+3)R^{-14}$ off one ordinary event per placement of probability at most $C_{n,h,\delta}e^{-\gamma R}$, with analogous scope for the first route. Using only §5 still allows $K_\sigma$ of order $\beta R^2(1+A_X)$. It does not price the cases with small aggregate deletion loss, nor establish that their signed response is large.

Retain N §7's four moving-cut likelihood logs, two separately normalized deleted ordinary means and subtraction of the corrected likelihood. The ordinary lower failure $M_c e^{-4v_c}$ and motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48) M_c e^{-3v_c}$ are unchanged. No auxiliary path or angular error is added to the history failure.

This calculation pays the signed changes for every permitted deletion at the original trial. A collective rotational scalar that remains predictable after all of them is still an open physical input.
