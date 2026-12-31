# One separating belt for the two Wilson angular currents

27 December 2026. Finite-volume calculation for III/master. The weighted smallness in CG418 (51) remains open. Below, “return” means a centered autocorrelation under repeated conditional resampling of two specified blocks. The long-time estimate needed here concerns **two separate autocorrelations**. It has no cross-source current as an input.

The references are [CG418, *Wilson cavity moments at one trial and the cost of separating the two arguments*](https://chatgpt.com/library/file/libfile_fde3_f-5814aea28ffc8191bf55796f76e9a944_78ed59bab5b08191b94c49438ccfef53), [RC327](https://chatgpt.com/library/file/libfile_fde3_f-652a7704e3ac819193e03b90bfff8c17_78ed59bab5b08191b94c49438ccfef53), [JC862 §8.5](https://chatgpt.com/library/file/libfile_fde3_f-34549127b15c8191b7a4b9b74f56fb25_78ed59bab5b08191b94c49438ccfef53) and [LF274](https://chatgpt.com/library/file/libfile_fde3_f-ceeb4fe57d308191a926bce2f5e440e4_78ed59bab5b08191b94c49438ccfef53). The first two cite **JC862**. All probabilities below refer to a fixed placement. The exceptional set is common to the signs.

## 1. Physical variables and pinning

Use product probability Haar on the positive links of the periodic four-dimensional lattice. The log density before normalization is $\beta\sum_p\operatorname{Re}\operatorname{tr}(U_p)$ in the defining representation. Use the source schedule $K(m)\ge m$, $4\mid N$, $N>8R+8$, $1\le\beta\le N$, $\beta=\Theta_\delta(\log R)$, $R=\lfloor\delta/(16a_m)\rfloor$ and physical separation at least $\delta/3$. Take the normalizations, rates and final linear price before choosing the tuple length, head tuple or physical $\delta$. Onsets and exceptional prefactors may depend on this fixed data.

At head $h=(1,k,l)$ use $(k,l)=(1,2),(2,3)$ respectively. In quaternion coordinates the insertion is $8\,\mathrm{Im}(A)\cdot\mathrm{Im}(B'-B)$ for $A=U_{01}$, $B=U_{kl}$ and $B'$ transported from the next time site. This is the transported curvature difference in the library. Subtract its **ordinary periodic** mean at zero to obtain $\psi_h$. With $H_0=\lfloor R/2\rfloor$, $d_0=(H_0+1)^4$, $u_j=\epsilon_j32R/c_{h_j}$ use
$$
 X=d_0\sum_j u_j\psi_{h_j}(z_j),\qquad
 S=\sum_j u_j\sum_{y\in z_j+[0,H_0]^4}\psi_{h_j}(y),\qquad
 A_X=32d_0\sum_j|u_j|.
$$
Both oscillations are at most $A_X$. There is a **single** exponential $e^S$ even when heads repeat.

Use the residual ordering of LF274. Retain the designated paths in all boxes, raw remainders in the first shell and all previously disclosed data. Later steps use the outward squares, tethers, other tree links and ancillary gauges, extra normals, tangents and inward solves in their prescribed order. Use the one fresh raw link furnished by that ordering, changing its frame by the prescribed isometry. No future survival is conditioned upon. If the prefix is incomplete, integrate every remaining link, including undisclosed detours. At the last shell a detour can reach radius $R$. There is no factorization by different centers in this argument.

Fix the prefix $h$, fresh link $e$ and one physical trial $z$. Let $a,b,x$ be the full unnormalized pinned integrals of $1,e^S,X$, and $A,B,X_0$ the corresponding parent integrals. Replacing the fresh Haar coordinate and using Fubini gives $A=\int a$, $B=\int b$, $X_0=\int x$. The two predictive densities are $a/A,b/B$. Thus
$$
 \ell=\log[(b/a)/(B/A)],\qquad Y=x/a-X_0/A-\ell.
$$
If the six incident faces are removed as in CG418, the common trial factor from the held faces is $W=\exp(2\beta z\cdot D_H)$. The ordinary and tilted cavity masses acquire their respective constant normalizers and this factor. Consequently the predictive densities in cavity notation are $Wa_c/\int Wa_c$ and $Wb_c/\int Wb_c$. The factor cancels only in the angular ratios. In particular its derivative cannot be dropped from just one column. Subtracting any further trial-independent constant times $a$ from $x$ leaves the site derivative unchanged.

Use $z\exp(t i\sigma_i)$ in the same invariant orthonormal frame for all three columns. Write $F$ for the vector of log-weight derivatives. Each incident trace contributes norm at most $2\beta$, hence $\|F\|\le12\beta$. The insertions miss the pivot by their two-step support. Compact differentiation gives the three fluxes $da,db,dx$ by inserting $F$. For $\nu$ the ordinary normalized law at this pin and $Q=e^S\nu/\nu(e^S)$,
$$
 L=\nabla\ell=QF-\nu F=\frac{a(a\,db-b\,da)}{a^2 b},\qquad
 C=\nabla Y=\operatorname{Cov}_\nu(F,X)-L
   =\frac{b(a\,dx-x\,da)-a(a\,db-b\,da)}{a^2b}.
$$
This fixes the sign of the mixed current.

## 2. A joint exterior force and a centered density correction

Write $j(l)$ for the minimum distance of the base of a raw link to any center. Use interior $j\le r$, belt $r<j\le r+2$ and exterior $j>r+2$ with $r=\lfloor3R/4\rfloor$. The argument works whenever $H_0+2\le r$ and $j(e)>r+2$. Denote the three raw copies by $u,y,v$. Unused Haar coordinates integrate to one. With $w_z$ the pinned weight,
$$
 w_z(y,u,v)=
 \frac{w_1(y,u,1)}{w_1(y,1,1)}w_z(y,1,v).
$$
Indeed a face based within $r+1$ of a center misses the exterior and the pivot. Every other face misses the interior. Pins are overwritten identically in each term. Differentiate this identity before any estimates. The score depends on $(y,v)$ only. Given $y$, the law of $v$ is proportional to $w_z(y,1,v)$ under **every** $\nu_t=e^{tS}\nu/\nu(e^{tS})$. Denote its mean score by $f(y)$. The residual $F-f(y)$ has zero integral against every interior insertion, including products.

Let $p,q$ be the two probability densities of $y$ under $\nu,Q$ and $m=E_\nu[X\mid y]-\nu X$. For $r_0=p-q$ and $r_1=p+pm-q$,
$$
 -L=\int r_0 f,\qquad C=\int r_1 f.
$$
All integrals in this section use the same raw belt probability Haar. For either signed density $r_*$ define
$$
 w=\frac{pq}{p+q},\quad W_*=\int w,\quad
 \tau=\frac{\int pr_* /(p+q)}{W_*},\quad
 k=\frac{pr_*}{p+q}-w\tau .
$$
Both $k$ and $r_*-k$ have zero integral. The trial laws are strictly positive. For any other split $u$ with integral zero,
$$
 \int\left(\frac{u^2}p+\frac{(r_*-u)^2}q\right)
 = D(r_*)+\int\frac{(u-k)^2}w,\qquad
 D(r_*)=\int\frac{r_*^2}{p+q}+\tau^2 W_* .
$$
The linear term in the difference is $-2\tau\int(u-k)=0$. After subtracting $E_p f$ and $E_q f$ **separately**, Cauchy gives
$$
 |L|^2\le D(r_0)V,\quad |C|^2\le D(r_1)V,\qquad
 V=\mathrm{Var}_p(f)+\mathrm{Var}_q(f).
$$
Vector variance is the trace. Only fluctuations within the two laws occur. If $\pi=w/W_*$, direct expansion using $\int pm=0$ gives
$$
 D(r_0)=1/W_*-2,\qquad
 D(r_1)=D(r_0)-2E_\pi m+\mathrm{Var}_p(m)-W_*\mathrm{Var}_\pi(m).
$$
The linear sign is negative. For $pm=q-p$ the entire second cost vanishes. This is an algebraic check, with no assertion that Wilson produces that relation. Tiny $W_*$ may make this method expensive. The next calculation avoids the denominator altogether.

## 3. A corrected interior insertion along the true tilt

Let $G(t)=\operatorname{Cov}_{\nu_t}(F,X)$ and center variables by $Z^\circ=Z-\nu_tZ$ at this value of $t$. Use
$$
 b_L(t)=S^\circ,\qquad b_C(t)=
 X^\circ-S^\circ-(1-t)\big(X^\circ S^\circ-\nu_t(X^\circ S^\circ)\big).
$$
Differentiation of the normalized quotient gives $G'(t)=\operatorname{Cov}_{\nu_t}(F,X^\circ S^\circ)$. The derivatives of $\nu_t F$ and $(t-1)G(t)-\nu_t F$ are respectively the two covariances against $b_L,b_C$. Consequently
$$
 D=\int_0^1\operatorname{Cov}_{\nu_t}(F,b_D(t))\,dt,\qquad D=L,C .
$$
At the far endpoint the site coefficient is zero. At the initial endpoint it restores precisely the ordinary site. The path uses the same $h,e,z,X,S$ at every $t$. In particular the apparent tilted sites inside the integral do not replace the ordinary site at the endpoint. The centered norm bounds used below are
$$
 \|b_D(t)\|_2\le B_D,\qquad B_L=A_X,\quad B_C=2A_X+A_X^2,\qquad
 \|F^\circ\|_2\le12\beta .
$$
For the product term use contraction of centering in $L^2$.

## 4. Removing the fast part by actual conditional resampling

Here is the application of the abstract reflection estimate. Work at one $t,h,e,z$ in the real $L^2(\nu_t)$ space, componentwise for the force, or in its threefold orthogonal sum. Merge all layers $j\le H_0+2$ into layer zero. Label the rest by $j-H_0-2$. The tilt and both insertions are then supported in layer zero. The distance of the bases in any one plaquette is at most one in sup distance. The remaining Wilson weight is a nearest-neighbor chain in these layers with arbitrary internal weights. Pinning constants in a face creates no longer interaction.

Let $P,Q'$ project by conditioning on even and odd layers respectively. These are the genuine block conditional expectations at this $t$. Given one parity, the free layers of the other parity are independent, since no factor touches two of them. Let $B$ condition on the full two-layer belt. Conditional independence across the belt gives
$$
 \operatorname{Cov}_{\nu_t}(F,b_D)=
 E_{\nu_t}\big[(BF^\circ)(B b_D)\big].
$$
The following locality argument is important. For $g$ supported on one side at positive distance from the belt, each parity projection enlarges its support by at most one. For a belt test $h_B$, condition on the retained parity. The updated layers read by $g$ and $h_B$ are disjoint. Conditional independence shows $E(g h_B)=E((P g)h_B)$ and likewise for $Q'$. Thus $B P g=B Q' g=B g$. Both identities persist for the reflections $2P-I,2Q'-I$ while the input support is disjoint from the belt. No claim is made that these reflections are positive kernels.

Take $d=\lfloor R/16\rfloor$ for sufficiently large $R$. The force has $j\ge R-1$ and each core test starts in layer zero. We have $2d+1\le\min(R-r-4,r-H_0-3)$ eventually. For either centered input $g=F^\circ,b_D$ put $f=P g$, $U=(2P-I)(2Q'-I)$. Then
$$
 B U^k f=Bf=Bg \quad (k\in\mathbb Z,\ |k|\le d).
$$
Negative powers just reverse the two reflections. This proves the locality hypothesis on both sides including for the simultaneous tilt. The construction concerns the **uncut** law. Imposing all moving cube indicators here could break the nearest-neighbor argument.

For completeness, let $T=(U^{-1}+2I+U)/4$. On the range of $P$ this is $P Q'$, since the rightmost $P$ on the input is redundant. Write $a_s(k)=BU^kT^s f$. This satisfies the lazy walk recurrence with weights $(1,2,1)/4$. At time zero $\|a_0(k)-Bf\|$ is zero in the window and bounded by $2\|f\|$ everywhere. The same recurrence and the triangle inequality bound the difference at time $s$ by
$$
 2\|f\|\left(e^{\lambda(k-d)+s\lambda^2/2}
              +e^{\lambda(-k-d)+s\lambda^2/2}\right),\qquad \lambda\ge0.
$$
Indeed the multiplier $(1+\cosh\lambda)/2$ is at most $e^{\lambda^2/2}$. Set $k=0,\lambda=d/s$ for $s>0$. For $64s\log R\le d^2$ this proves
$$
 \|Bg\|_2\le a_g+4\|g\|_2 R^{-32},\qquad
 a_g=\|(P Q')^s P g\|_2.
$$
Take $s=\lfloor d^2/(64\log R)\rfloor$ eventually. The square $a_g^2$ is a single-end return $\langle Pg,(P Q' P)^{2s}Pg\rangle$. There is no assumption on its size in the propagation argument.

Integrating the covariance and using the last estimate twice yields an unconditional finite bound
$$
 |D(z)|\le H_D(z)+e_D,\quad
 H_D(z)=\int_0^1 a_{F^\circ}a_{b_D(t)}\,dt,\qquad
 e_D=12\beta B_D(8R^{-32}+16R^{-64}).
$$
In particular $e_C=O_{n,h,\delta}(R^{-22}\log R)$ despite the growing source. The returns use no likelihood or site response in their definition. The correction is formed before squaring. This step eliminates the short-time uncertainty up to the displayed error. No small bound on the remaining long returns follows from finite speed alone.

## 5. The matrix and the precise price still missing

Write $\widetilde H=\tilde a^2\tilde b>0$ for the CG418 polynomial denominator in the cavity convention. Write $\widetilde J_G=\tilde b(\tilde a\,d\tilde x-\tilde x\,d\tilde a)$ and $\widetilde J_C=\widetilde J_G-\widetilde J_L$. In both forms use the same Haar variable and the same square $\phi(z)^2$. The outer numerator is exactly
$$
 \int\phi^2|\widetilde J_G|^2+\int\phi^2|\widetilde J_L|^2
   -2\int\phi^2\,\widetilde J_G\cdot\widetilde J_L .
$$
In particular the second matrix has an off-diagonal contribution even if one subsequently bounds it by the signed correction. Use the full vector approximation of CG418 (13), $\epsilon_f=R^{-16}$, with kernel tolerance $\epsilon=R^{-16}/[10^6(1+\beta)(1+A_X)]$ and Taylor cutoff $\lceil48e\beta+\log_2(4/\epsilon)+2\rceil$. The bound here uses its stated error as input. The exact currents above are computed with the full weights. The cavity endpoint constants cancel from those ratios.

For the physical trial in each record $i$, one may take the smaller of
$$
 B_{D,i}(z)=\min\{D(r_j)V,\ (H_D(z)+e_D)^2\},\qquad j=0\ (L),\ 1\ (C).
$$
Here $D(r_j)$ denotes the split cost of §2. The normalized localized measure $\rho_\phi$ has density $\phi^2\widetilde H^2/\int\phi^2\widetilde H^2$ with respect to probability Haar. A zero denominator gives a zero form. For every permitted polynomial and $\kappa>0$,
$$
 \int\phi^2|\widetilde J_D|^2
 \le [(1+\kappa)E_{\rho_\phi}B_{D,i}+(1+1/\kappa)R^{-32}]
      \int\phi^2\widetilde H^2 .
$$
This is Young's inequality for the vector error **after** signed subtraction. It compares both currents with precisely the original localized square. There is no change to the predictive trial law in either direction.

**Open sufficient physical estimate.** Take the supremum of $E_{\rho_\phi} B_{D,i}$ over the allowed squares, denoted by $b_{D,i}$. With $\omega_i=(r_i-R)/R$ for the source residual radius $r_i$, prove
$$
 \sum_i(\omega_i b_{L,i}+\omega_i^2 b_{C,i})\le K n
$$
at the same ordinary histories for every sign outside a common exceptional event of mass at most $C_{n,h,\delta}e^{-\gamma R}$. This would suffice with the explicit (51) price
$$
 (1+R^{-14})K n+4608 n(R^{-28}+R^{-14})
$$
by $\kappa=R^{-14}$ and $N_p\le2304nR^4$. In particular $b_{D,i}\le J^2/R^4$ suffices with $K=4608J^2$, or separate constants with $K=2304(J_L^2+J_C^2)$. These are sufficient allocations. Large positive return norms need not imply large signed currents. For the original untruncated currents a pointwise $J/R^2$ gives directly $\mathcal N^2\le4608J^2n$ and $\mathcal V\le576\pi^2J^2n$. Going back from the polynomial matrix alone instead requires the localization loss in CG418 (22), $\mathcal N\le T/(1-\tau_{\rm loc})+48\sqrt{2n}R^{-14}$. The argument keeps $C$ at every residual radius, including the outer $r_i\ge6R/5$. There is no inner-radius deletion or change of physical schedule.

The exact unresolved signed quantity if the return estimates lose too much is the contraction in §4, integrated in $t$ **before squaring**, or equivalently $\int r_j f$ in §2. The current comparison proves no lower bound contradicting (51). Neither an independent pair of trials nor a fixed low-degree test settles the common-trial Wilson problem.

## 6. Moving cuts and exceptional histories

Apply the source transfer at the endpoints, after the uncut calculation. In the annuli of CG418 (43)-(45) take $k=\lfloor R/8\rfloor$, $v=6k^4$, $M_c\le n(4R+1)^4$, $T_c=48[(8+6\log 50)/6+4]v/\beta$. The lower and upper events require all specified cube charges to be at most $T_c,2T_c$ respectively. The ordinary lower failure budget is $M_c e^{-4v}$. At every inherited parent and trial use the source upper-retention estimate $R_t(a)=P_{t,a}(G^+)\ge1-\eta$, $\eta=M_c e^{-3v}$, for $t=0,1$. Then
$$
 \ell^+-\ell=\log R_1(h,z)-\log R_0(h,z)
                    -\log R_1(h)+\log R_0(h).
$$
At each end with ordinary unnormalized site mass $x$, deleted site mass $d_x$, ordinary denominator $a$ and retention $r_0$, replace $x/a$ by $(x-d_x)/(a r_0)$. The change is $((1-r_0)x-d_x)/(a r_0)$. The two changes are subtracted. The original ordinary centering of each head stays fixed.

For the trial motion use the source band bound $4u e^{-3v}$ per cube at widths $u\le1$ and charge speed $12$, hence the extra $48\eta$ in the motion estimate. Use the source error
$$
 |\Delta\sqrt{\mathcal V}|\le
 \frac{\pi}{2}\sqrt{N_p}(10A_X+4)(24\beta+48)\eta.
$$
The logarithm and site identities do not prove the retention or band bounds. A sign-specific exceptional price $C e^{-\gamma R}$ costs at most $2^n C e^{-\gamma R}$ for the union plus the single lower failure budget. The latter is at most $e^{-\gamma R}$ eventually. No polynomial exceptional mass has been charged to this account. These operations are within the original histories, with no conditioning on future accepted trials.

## 7. Formal scope

* [Pinned currents](Aperanton/WilsonAngularCurrentsAtOnePinnedTrial4D.lean) gives the two stencils and their support, positive trial integrals, parent identity, differentiability and common-factor cancellation.
* [Signed split](Aperanton/WilsonSignedCurrentComparisonThroughOneLayer4D.lean) gives the pointwise excess, zero integral, comparison and signed square. Its [joint belt application](Aperanton/TheJointSeparatingLayerAtAWilsonPivot4D.lean) proves the Wilson factorization and the resulting pair of bounds.
* [Localized Gram estimate](Aperanton/WeightedWilsonGramComparisonOnTheSameTrial4D.lean) handles the mixed integral, approximation transfer, endpoint cut algebra and numerical budgeting.
* [Diffusive estimate](Aperanton/DiffusiveReturnBoundForTheProjectedWilsonForce4D.lean) gives the Hilbert space estimate from short reflected words. [Joint path](Aperanton/AnInteriorCorrectionAlongTheJointWilsonTilt4D.lean) proves the corrected covariance identity for the pinned Wilson masses.

The identification of the conditional layer projections and their locality in §4 is a paper argument. The specific record-to-pin map, Taylor error, moving-band and history estimates are source inputs. The smallness of the remaining returns or the requisite signed contraction is open. No claim about continuum existence, the Yang–Mills mass gap or failure of persistence follows.
