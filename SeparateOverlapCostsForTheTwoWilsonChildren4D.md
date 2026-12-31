# Separate overlap costs for the two Wilson children

27 December 2026. In [Predictable mass](PredictableMassAndSignedPairPathsAtTheWilsonTrial4D.md) (P), (7) charges the large site coefficient even to failures under the tilted pair. I remove that cost. I also obtain a direct estimate of the vector before squaring. In this estimate the sufficient scales on individual first moments are of order $1/(\beta R^7)$ in the ordinary pair and $1/(\beta R^2)$ in the tilted pair, with the list factors given below. Neither rate has been established.

## 1. A subtraction in the path square

Use [Exterior coupling](AnExteriorCouplingForTheTwoNormalizedWilsonChildren4D.md) (E) §§1–4 at the full stopped prefix, with all earlier evidence held and all missing variables integrated as there. Fix the trial in its invariant frame. With $w$ the Wilson weight, $T$ the single joint signed exponential and $X$ the ordinary-centered site sum, write $(a,b,x)=\int w(1,T,X)dU$, $(A_0,B_0,X_0)=\int(a,b,x)dz$. The children are $p=w/a,q=wT/b$ and the incoming kernels are $w/A_0,wT/B_0$. The subtracted increment is
$$
 x/a-X_0/A_0-\{\log(b/a)-\log(B_0/A_0)\}.
$$
The angular currents are $G=\operatorname{Cov}_p(F,X)$, $L=E_q F-E_p F$, $C=G-L$, $F=\nabla_z\log w$. In all formulas $|F|\le12\beta$.

Use $2k$ transitions as in P §1, retaining the last even wall and ordered exterior, including the force. Write $\mathbb R_0=p\otimes p$, $\mathbb R_1=(q\otimes p+p\otimes q)/2$ for the ordered laws and $\Pi_0=\Pi,\Pi_1=W\Pi$ for their images on E's data. In particular $\Xi=(\Pi_0+\Pi_1)/2$. All $S,W,\chi,h_j,d_j,v_j$ below have exactly E's definitions, so $S=\sum_j v_j h_j$, $h_j=\prod_r\tau_{jr}$ and $W$ uses the full $N=b/a$. Let $I=1_{\mathcal G^c}$ for E (9), or $I=1$ to price every path. For $e_D=E_\Xi[I a_D^2]$ one has the identities
$$
\begin{aligned}
 e_L &=2 E_{\Pi_1}[I\chi^2]-2E_{\Pi_0}[I W\chi^2/(1+W)],\\
 e_C &=2 E_{\Pi_0}[I S^2]+2 E_{\Pi_1}[I\chi^2]
             -2 E_{\Pi_0}[I W(S+\chi)^2/(1+W)] .                \tag{1}
\end{aligned}
$$
Indeed $(S-W\chi)^2/(1+W)=S^2+W\chi^2-W(S+\chi)^2/(1+W)$. The cross term is $-4E_{\Pi_0}[I SW\chi/(1+W)]$. This calculation works for either sign of that term. The two displayed subtractions are nonnegative savings. The split holds for indicators on E's data. One cannot directly insert the orientation-dependent indicator of low predictable mass in (1) using the ordered laws. We will bound the positive terms by functions on the ordered extension and split **there**.

For either F112 or F123 use $A_j=32(H+1)^4 |u_j|$, $H=\lfloor R/2\rfloor$, $u_j=32R\sigma_j/c_{h_j}$, $A_X=\sum_j A_j$. Put $\alpha_j=A_j/A_X$ for a nonempty list. By [Held exterior](HeldExteriorAndTheSignedScalarOfThePinnedWilsonTrial4D.md) (4), at the first wall
$$
 |2v_j|\le A_j\epsilon_\beta,\qquad
 M=\epsilon_\beta A_X,\qquad 0<\epsilon_\beta\le1.              \tag{2}
$$
In fact each of the three face bases for $01$ and the transported $12$ or $23$ pair at the site and its time neighbor has the required free ball strictly inside the first wall eventually. Condition first off the union of those balls, apply the held estimate to the raw head and then average at each fixed first wall. The ordinary periodic center cancels from the difference. This uses just the ordinary single-box prediction. Neither (2) nor its proof concerns the roughness of a tilted plaquette.

## 2. Integrating the full product of soft overlaps

Here are one-box quantities whose averages price the two positive terms of (1). Use first the ordered components $pp$ and $qp$ and write $a'=0,1$ for their index. For $pq$ interchange the copies. Keep the two ordered outer values $y^0,y^1$ of this box fixed. The interior chains under each component factor given the ordered exteriors. For copy $c=0,1$ the unnormalized density of the even chain, using $x_k^c=y^c$, is
$$
 A_j^{\rm in}(x_0^c)\,
 t_j(x_0^c)^{1_{\{a'=1,\ c=0\}}}
 \prod_{l=1}^k K_{j,l}^{(2)}(x_{l-1}^c,x_l^c)                 \tag{3}
$$
against probability Haar on the $k$ earlier walls. Here $A_j^{\rm in}$ is the ordinary interior partition, $t_j=E_p[T_j\mid Y_{j,0}]$ and the two-step kernels are P (3). **Divide each (3) by its own integral** $Z_{j,c}^{a'}(y^c)$. To see the normalization, integrate over the unsampled strips and the core first. Radial span one gives (3). These factors have no dependence on the exterior away from the fixed ends. The joint endpoint law still contains both exterior weights, the products of these $Z$'s and the full child divisors $a^2$ or $ba$ before a possible swap. For the incoming experiment the full divisors would be $A_0^2,B_0 A_0$ with the two trials integrated. The child exterior law is used here, with no product assumption on its box marginals.

For fixed neighboring even pairs in this box use $H_c,C_c$ of P (1). Define, for $\lambda=1,2$,
$$
 f_{jl}^{(\lambda)}=
 \frac{\iint |\tau_{j,2l-2}\tau_{j,2l-1}|^\lambda
         H_0(u)H_1(u')\,du\,du'}{C_0 C_1},\qquad
 \Gamma_{a',j}^{(\lambda)}(y^0,y^1)=
 E_{(3)}\!\left[\prod_{l=1}^k f_{jl}^{(\lambda)}\right].         \tag{4}
$$
In the second formula use the product of the two **normalized** densities just given. Both bonds at the odd wall use the same odd pair $u,u'$. Given the even pairs, the different odd pairs have the product distribution proved in P §1. In particular (4) is exactly the conditional moment of $|h_j|$, with all intervening degrees included. Average against the actual ordered end law in $pp$ or $qp$ to obtain $g_{a',j}^{(\lambda)}$. For $pq$ the resulting expectation agrees with $qp$ by swapping both copies. Thus
$$
 g_{a',j}^{(\lambda)}
  = E_{\Pi_{a'}}|h_j|^\lambda
  = E_{\mathbb R_{a'}}|h_j|^\lambda .
$$
This equality is for the **absolute** product. No signed determinant is integrated as its absolute value in a current identity.

With $p_l$ exactly P (1), $u_0=2/(1+e)$, $c_\lambda=1-(1-u_0)^\lambda$, the tested bond contributes at most $(1-u_0)^\lambda$ on success and the other at most one. Thus $f_{jl}^{(\lambda)}\le1-c_\lambda p_l$ and
$$
 g_{a',j}^{(\lambda)}
 \le E_{\mathbb R_{a'}}e^{-c_\lambda V_j}
 \le e^{-c_\lambda v}+\mathbb R_{a'}(V_j<v).                      \tag{5}
$$
The bound is valid separately under the two ordered laws since each conditional law of the odd strips is unchanged by the component. With P's $v$, $c_1v>78\log R$ and $c_2 v>114\log R$. The high-mass contribution pays even after the full site coefficient and both list weights. Equation (5) has no simultaneous bad-box event. Each low-mass probability is the average of the single-box P (3) failure ratio over that component's actual ordered ends (both inner and outer). Equivalently use (3) here with the indicator $1_{\{V_j<v\}}$ in place of the product in (4).

## 3. The original signed path price

Define $s_2=\sum_j\alpha_j g_{0,j}^{(2)}$, $l_2=\min(1,n\sum_j g_{1,j}^{(2)})$. Jensen with weights $\alpha_j$ and the addition bound $|\chi|\le\min(1,\sum_j |d_j h_j|)$ give
$$
 E_{\Pi_0}[I S^2]\le M^2s_2/4,\qquad
 E_{\Pi_1}[I\chi^2]\le l_2 .
$$
Write $b_L,b_C$ here for the respective subtractions in (1), including their factors two. Then
$$
 e_L\le 2l_2-b_L,\qquad
 e_C\le M^2s_2/2+2l_2-b_C .                                      \tag{6}
$$
The large factor $M^2$ occurs **only under the ordinary pair**, even if the tilted chain typically has very low predictable mass. Neither $g_{0,j}^{(2)}$ nor $\alpha_j$ depends on the signs at this fixed physical prefix and argument. The test integrating them can still depend on the signs.

Take $N_*=2304nR^4$ for $n>0$. For nonnegative fields $f_{i,\sigma}(h_i,z)$ define
$$
 [f]_{D,\sigma}=\frac1{N_*}\sum_i w_{D,i}
   \sup_\phi \int f_{i,\sigma}(h_i,z)\,d\rho_{i,\phi}^{\sigma},
\qquad
 [f]_\sigma=[f]_{L,\sigma}+[f]_{C,\sigma}.
$$
Here $w_{L,i}=\omega_i=(r_i-R)/R=(R+1-j(i))/R$, $w_{C,i}=\omega_i^2$. Sum the actual residual pivots. Use $\rho_{i,\phi}^\sigma=\phi^2\widetilde H_i^2 dz/Z_{i,\phi}$ with $Z_{i,\phi}=\int \phi^2\widetilde H_i^2 dz$, $\widetilde H_i=\tilde a_i^2\tilde b_i$ and the original nonnull polynomials of CG418. Each summand uses its own stopped history. By (6) E (9)'s left side is bounded by
$$
 (1152\beta R^2)^2
 \big([2l_2-b_L]_{L,\sigma}
      +[M^2s_2/2+2l_2-b_C]_{C,\sigma}\big).                    \tag{7}
$$
In particular one must keep the savings **inside** their own optimizing squares. A coarser bound is $(1152\beta R^2)^2(M^2[s_2]_{C,\sigma}/2+2[l_2]_\sigma)$. This gives the different low-mass budgets directly by (5). At the same threshold $v$ the sufficient-mass part of this last bound costs at most
$$
 (1152\beta R^2)^2(M^2/2+4n^2)R^{-114}.
$$
No ordinary exceptional probability is spent there.

## 4. A less expensive route for small first moments

For this route there is no path truncation. In the actual vector identities
$$
 G=E_{\Pi_0}[\Delta F S],\qquad L=E_{\Pi_1}[\Delta F\chi],
$$
take absolute values **after** forming the signed inputs. With
$$
 s_1=\sum_j\alpha_j g_{0,j}^{(1)},\qquad
 l_1=\min(1,\sum_j g_{1,j}^{(1)}),\qquad
 u=M s_1/2 ,
$$
we get $|G|\le24\beta u$ and $|L|\le24\beta l_1$. For $C$ a sharper price than $24\beta(u+l_1)$ is
$$
 24\beta\left(u+l_1-
 E_{\Pi_0}\big[|S|+W|\chi|-|S-W\chi|\big]\right).                \tag{8}
$$
Indeed $C=E_{\Pi_0}[\Delta F(S-W\chi)]$. The saving in (8) is twice the expected minimum of $|S|$ and $W|\chi|$ where their signed values agree. It cannot be subtracted after changing the underlying pair law or the trial. This first-moment argument controls the vector directly and makes no assertion of the same improvement for E (9).

There is a further choice in (8). Integrate the intermediate unordered pairs all the way to a single kernel between the first and last walls. P (9)–(11) apply by successive elimination, retaining all other walls at each step. For an odd number of transitions one can merge any two successive ones, since summing the orientations leaves one sum factor on each untouched bond. Write $\tau_j^{\rm end}$ for this single determinant ratio. In (4) one can now just integrate $|\tau_j^{\rm end}|$ at the two first walls against the two normalized inner-to-outer chains (3), marginalizing their other variables. This bounds the **coarsened** vector by the same argument with $S,W,\chi$ also recomputed at that scale. The resulting vectors are exactly unchanged by P (11). One may take the smaller of the two resulting vector bounds per channel at the same trial. It is unnecessary to assert a monotonicity of absolute moments under the tilted measure.

For clarity put $d_L=l_1$ and let $d_C$ be the parentheses in (8) for the original chains. A sufficient square-root price divided by $\sqrt n$ for the exact two channels is
$$
 K_\sigma=1152\beta R^2
       \sqrt{[d_L^2]_{L,\sigma}+[d_C^2]_{C,\sigma}} .            \tag{9}
$$
This squares **after** the pair integration and before the original test integral. In particular it uses a second moment of a conditional probability if substituting (5). Replacing it by the first moment of that probability loses a power. A pointwise one-box scale which would suffice, with $t=\sqrt{C_*}/(8\cdot1152\beta R^2)$, is
$$
 g_{0,j}^{(1)}\le 2t/A_X,\qquad
 g_{1,j}^{(1)}\le t/n.                                          \tag{10}
$$
In fact $u,l_1\le t$, $K_\sigma\le\sqrt{5C_*}/8$. For fixed nonempty data the two scales are of order $1/(\beta R^7)$ and $1/(\beta R^2)$ respectively. The same implication holds using uniform bounds on the corresponding $\Gamma$ for all terminal pairs. In that stronger test (3) requires only the **one** actual local sign in the tilted box. The dependence on other boxes and signs lies entirely in the endpoint averaging and original Gram square. One may choose the coarsening separately in each box as a function of the fixed prefix and trial, before drawing the pair, since P (9) holds with all other box data retained. For a signed saving use the resulting one joint choice in every factor. If the ordinary and tilted estimates use incompatible choices, the bound $|C|\le |G|+|L|$ still applies to the original vectors, with no subtraction of the saving in (8).

## 5. What the estimates pay unconditionally

For the deterministic evaluation put $p_0=4e^{B_1}/[(1+\lceil B_1\rceil)(1+e^{B_1})^2]$ as in [Counting](CountingSwapOverlapsUnderTheActualWilsonPair4D.md) (2). The same scalar bin argument applies to each P (1) with **both** neighboring pairs fixed. From (4)
$$
 g_{a',j}^{(\lambda)}\le (1-c_\lambda p_0)^k
$$
even pointwise in the outer ends before averaging. Since $k p_0\to0$ for $B_1$ of order $R^3\beta^{2/3}$, this allowance tends to one. The single integrated passage has the deterministic bound $|\tau_j^{\rm end}|\le \tanh(B_1/2)$ by the same free-buffer exchange, also tending to one. Neither evaluation of the first moments meets (10). A small saving in (8) alone could not control the likelihood channel.

There is an explicit ordinary event for testing the two remaining costs together. Set
$$
 r_{a',j}=\mathbb R_{a'}(V_j<v),\quad
 s^-=\sum_j\alpha_j r_{0,j},\qquad l^-=\min(1,\sum_j r_{1,j}),
 \qquad
 B_{\rm list}=\max_\sigma\left(
 [(l^-)^2]_{L,\sigma}
 +[(M s^-/2+l^-)^2]_{C,\sigma}\right)^{1/2}.
$$
This variable is on the actual ordinary stopped history space for the placement. The finite kernel comparisons have Borel integrands, and nonnull polynomial suprema admit countable dense coefficient sets. By (5) and (9), with the saving omitted, simultaneously
$$
 K_\sigma\le1152\beta R^2
 \left(B_{\rm list}+\sqrt{n^2+(M/2+n)^2}\,R^{-78}\right).       \tag{11}
$$
This follows from the triangle inequality in each square, then the weighted list. In particular no equality of the optimizing squares has been required. Fix the head constants and $C_*,\gamma>0$ before the ordered repeated tuple. For $b_*=\sqrt{C_*}/(2\cdot1152\beta R^2)$, $B_{\rm list}\le b_*$ would pay (9) with room for the errors below eventually. The conditional cap argument of P (5) applies to one box at a time in each pure component. With $\zeta$ the one-wall cap bound there, $r_{a',j}\le 1-\zeta^{\lceil v\rceil}=:r_*$. Thus under the ordinary history law
$$
 P_0(B_{\rm list}>b_*)\le
 \min\left(1,\frac{E_0 B_{\rm list}^2}{b_*^2}\right)
 \le\min\left(1,\frac{[n^2+(M/2+n)^2]r_*^2}{b_*^2}\right).       \tag{12}
$$
The last allowance is one eventually. This does not pay $C_{n,h,\delta}e^{-\gamma R}$, even though it avoids a union over signs. The statement concerns the bound, without a lower bound on the failure probability. In particular (11) still allows a large response from an invariant scalar carried through the barriers. Neither the parity cancellation nor the saved mixed cost has a proven lower bound large enough to close this.

For (9) use the original degree and tolerance of CG418 (13), $U_D=\widetilde J_D/\widetilde H_i-D$. Under each original square the likelihood integrand is $|L|^2+2L\cdot U_L+|U_L|^2$. The other integrand is
$$
 |G|^2+|L|^2-2G\cdot L
 +2(G-L)\cdot(U_G-U_L)+|U_G|^2+|U_L|^2-2U_G\cdot U_L .
$$
These use the original vector means also at $r_i\ge6R/5$. Equation (1) addresses a different cross term inside the path estimate. The two Gram numerators are bounded for every test by
$$
 \left(24\beta\left(\sup_\varphi\int d_D^2\,d\rho_{i,\varphi}^\sigma\right)^{1/2}
       +R^{-16}\right)^2 Z_{i,\phi}
$$
where the supremum is over nonnull tests and null forms vanish. Consequently, by [Local angular loss](LocalAngularLossInTheInvariantWilsonTransfer4D.md) (20),(24),
$$
 \mathcal T/\sqrt n\le K_\sigma+48\sqrt2 R^{-14},\qquad
 \mathcal P/\sqrt n\le K_\sigma+
        576\beta R^2\sqrt{4+(2+A_X/\sqrt2)^2}\, b_{\rm err}
 \le K_\sigma+R^{-14}
$$
eventually. There is no truncation error in (9). For the other route (7), P §5 includes that error for $I=1_{\mathcal G^c}$. An empty list costs zero.

Restore the moving cut at the end. For ordinary and tilted retention fractions $R_0,R_1$ add
$\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$ to the likelihood increment. The ordinary site increment becomes $(x-d_x)/(aR_0(h,z))-(X_0-d_{X_0})/(A_0R_0(h))$ with its own deleted numerators and subtracts the corrected likelihood. Keep the one ordinary lower failure $M_c e^{-4v_c}$ and motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$, $v_c=6\lfloor R/8\rfloor^4$, $M_c\le n(4R+1)^4$. These allowances cannot absorb (12).

The improvement removes a factor of order $R^5$ from the crude first-moment threshold on the tilted component for fixed lists. It supplies neither the two actual first moments nor the weighted result (51). This is a finite Wilson calculation.
