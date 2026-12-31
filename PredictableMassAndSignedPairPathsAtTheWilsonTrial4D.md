# Predictable mass and signed pair paths at the Wilson trial

27 December 2026. This separates two failure costs in [Counting swap overlaps](CountingSwapOverlapsUnderTheActualWilsonPair4D.md) (C). I give the actual predictable probabilities, an exact integral for the second cost and an alternative that integrates signed bond products. The estimates of the remaining physical costs are insufficient for CG418 (51).

## 1. Predictable probabilities inside the pin

Fix one placement, its full actual LF274 stopping prefix $h$ and a fresh trial $z$ in its common frame. Use the integrated incomplete record as in [Exterior coupling](AnExteriorCouplingForTheTwoNormalizedWilsonChildren4D.md) (E) §1. The normalized child measures are $p=w/a$ and $q=wT/b$ for the actual single exponential $T$ of the two ordinary-centered heads $01$ against the transported differences of $12$ and $23$. The pair law here is
$$
 {\mathbb R}=\tfrac12 p\otimes p+\tfrac14(q\otimes p+p\otimes q).
$$
It is the ordered extension of $\Xi$ in E §4. A probability of an event determined by unordered pairs is the same under this extension. For events that read the hidden orientation use $\mathbb R$ explicitly. The incoming experiment would use $w/A_0,wT/B_0$ in its place, including a separate incoming trial in each copy. The physical likelihood change is $\log(b/a)-\log(B_0/A_0)$, subtracted from $x/a-X_0/A_0$. There is no lifting of a normalized tilted martingale to the ordinary history law.

Use C §2's spacing $s$ and an even number $2k$ of transitions, dropping a possible last odd transition. For a given box use the tests on transitions $r=1,3,\ldots,2k-1$ with indicator $Z_l=1_{\{u_{jr}\ge u_0\}}$, $u_0=2/(1+e)$. Start by revealing the **ordered even walls** of both copies. The component of the pair mixture can be kept hidden. Reveal odd walls one at a time in any order determined by disclosed data, without repeating them. Use the sigma fields $\mathcal F_l$ of this information through the $l$th odd-wall disclosure. This extra initial revelation is internal to the conditional comparison and changes no physical prefix. Although it uses orientations, $Z_l$ for a fixed tested transition is an event about the unordered pairs.

At the two even neighbors write $x_a,z_a$ for the corresponding values in copy $a$, $a=0,1$. For a given transition use
$$
 H_a(y)=K_{r-1}(x_a,y)K_r(y,z_a),\qquad
 C_a=\int H_a(y)\,dy,\qquad L(y)=\log[K_r(y,z_0)/K_r(y,z_1)] .
$$
Every factor in the strip has its actual Wilson coefficient. The probability before that disclosure is **exactly**
$$
 p_l=\frac{\iint 1_{\{|L(y)-L(y')|\le1\}}H_0(y)H_1(y')\,dy\,dy'}{C_0 C_1}.
                                                                    \tag{1}
$$
In fact after fixing the even walls the interiors of the disjoint open strips are independent in each component by radial span one. The sources and the retained exterior evidence are outside these open strips. Their conditional probabilities in the mixture change with the even-wall data but the displayed strip kernels do not depend on the component. Hence averaging over this updated label leaves the same joint product of **conditional** strip kernels. An adaptive choice is handled by restricting to the past event selecting each remaining index. No independence after averaging the even walls follows. For the thinner filtration of C §2 one instead takes the posterior expectation of (1) at each step, by the ordinary tower on this pair extension. These two sums of predictable probabilities need not be equal.

At any fixed box the total $V_j=\sum_{l=1}^k p_l$ for the richer filtration is a function of the ordered even walls, independent of their subsequent testing order. It is generally random. For $t>0$, $c_t=1-e^{-t}$, the nonnegative process
$$
       \exp\left(c_t\sum_{l\le i}p_l-t\sum_{l\le i}Z_l\right)
$$
is a supermartingale of initial value one since $e^{c_t p_l}(1-c_t p_l)\le1$. It also holds at bounded stopping times by iterated conditioning. This proves
$$
 \mathbb R(D_j<40\log R,\ V_j\ge v)
       \le\exp(40t\log R/u_0-c_t v) .                              \tag{2}
$$
Here $D_j=\sum_r u_{jr}$ uses all the chosen transitions. This is a pair probability at a fixed trial. In particular for $t=1$ and $v=(40/u_0+18)\log R/(1-e^{-1})$, the right side is $R^{-18}$. This conclusion does not require any control on $V_j$ and cannot be used without also accounting for $V_j<v$.

## 2. Paying for insufficient predictable mass

Put $B_v=\{\min_j V_j<v\}$ on the ordered pair extension. Keep both end walls of each box fixed at their two ordered values. Conditional on this information, the ordered even chains between the ends are independent over boxes and copies with densities given by the two-step kernels
$$
  K_{j,l}^{(2)}(x,z)=\int K_{j,2l-2}(x,y)K_{j,2l-1}(y,z)\,dy,
  \qquad 1\le l\le k .
$$
This follows by integrating the odd walls in the conditional factorization just proved. Define $R_j$ at these ordered endpoints to be the ratio
$$
 \frac{\int 1_{\{\sum_l p_l<v\}}
       \prod_{a=0}^1\prod_{l=1}^k K_{j,l}^{(2)}(x_{l-1}^a,x_l^a)
                       \prod_{a=0}^1\prod_{l=1}^{k-1}dx_l^a}
      {\int \prod_{a=0}^1\prod_{l=1}^k K_{j,l}^{(2)}(x_{l-1}^a,x_l^a)
                       \prod_{a=0}^1\prod_{l=1}^{k-1}dx_l^a}.
                                                                    \tag{3}
$$
Use (1) with the ordered pair at $l-1,l$ in this formula. Then the **actual** conditional cost is
$$
       r_{i,\sigma}(h,z)=\mathbb R(B_v)=
           E_{\mathbb R,\ {\rm ends}}[1-\prod_j(1-R_j)] .          \tag{4}
$$
The integrating endpoint distribution is the normalized mixture of the three correlated endpoint laws, including the original full retained record. No product of separate endpoint marginals is used.

A finite unconditional bound follows by forcing some favorable neighbors. At each tested right wall the tangential link count is at most $M=640 R^3$ in a single box (surface vertex and incidence count). Let $\rho=1/(24\beta M)$. When each link in its two copies is within $\rho$ in spherical angle, $|L(y)-L(y')|\le1$ for all $y,y'$. In fact varying that boundary changes the log of the positive strip integral by at most $12\beta M\rho$ by the six-face derivative bound. Any factors depending on the boundary alone cancel in the difference. Use each face with its Wilson coefficient and assign the selected-wall-only factors once, as in E. Thus the success probability in (1) is one there, irrespective of the left neighbors.

Conditional on the label, the first field and the second field off those tangential links, the second field has the ordinary Wilson conditional on them in **all** components. They miss the tilt and all record pins. The log oscillation on at most $M$ free links is at most $24\beta M$ and the required product of caps has Haar probability at least $(c\rho^3)^M$ with $c=8/(3\pi^3)$. Thus the conditional probability of the close pair is at least
$$
            b=e^{-24\beta M}(c\rho^3)^M .
$$
Apply this successively to any $\lceil v\rceil$ tested right walls in every box, avoiding the final endpoints, so that the result even holds given the endpoints in (3). Use $k-1\ge\lceil v\rceil$ eventually. All earlier forced events read only other links. At all signs, histories and trials this proves
$$
              r_{i,\sigma}(h,z)\le 1-b^{n\lceil v\rceil}.         \tag{5}
$$
In (5) the symbol $b$ denotes the cap bound only, distinct from the tilted mass. The exponent $-\log b^{n\lceil v\rceil}$ is of order $nR^3(\beta+\log R)\log R$. This leaves an allowance approaching **one**. The proof is a uniform bound, not a claim that low predictable mass is typical.

## 3. Integrated signed price and the ordinary history event

Use the exact signed scalars $a_L=2W\chi/(1+W)$, $a_C=2(S-W\chi)/(1+W)$ of E, evaluated on the ordered extension. For $D=L,C$ set $b_L=2$, $b_C=A_X+2$. Split the integrand of E (9) into
$$
 e_{D,i}^{\rm low}=E_{\mathbb R}[1_{\mathcal G^c}1_{B_v}a_D^2],
 \qquad e_{D,i}^{\rm high}=E_{\mathbb R}[1_{\mathcal G^c}1_{B_v^c}a_D^2] .
$$
It is important to perform this split on the ordered extension because $B_v$ can depend on its orientations. For the signed square the integrand in both is $4(S^2-2S W\chi+W^2\chi^2)/(1+W)^2$. By (2) and (4),
$$
       e_{D,i}^{\rm high}\le b_D^2 n R^{-18},\qquad
       e_{D,i}^{\rm low}\le b_D^2 r_{i,\sigma}(h,z).               \tag{6}
$$
Define $w_{L,i}=\omega_i=(r_i-R)/R=(R+1-j(i))/R$, $w_{C,i}=\omega_i^2$ and $N_*=2304nR^4$ for $n>0$. Use the original test space and Gram weights at each trial, including that sign's tilted mass in $\widetilde H_i=\tilde a_i^2\tilde b_i$. At one placement under the ordinary history law $P_0$ define
$$
 U_*=\max_\sigma\frac{
 \sum_{i,D} w_{D,i} b_D^2\sup_\phi\int
              r_{i,\sigma}(h_i,z)\,d\rho_{i,\phi}^\sigma(z)}
              {N_*(b_L^2+b_C^2)} .
$$
Take absent pivots to contribute zero. This is a single random variable on the actual stopped list. Each supremum is measurable by using a countable dense set of polynomial coefficients and continuity at nonnull squares. The kernels, event indicators and finite integrals defining (1)–(4) are Borel. Different pivots can have different histories, kernels and optimizing squares. No equality of the site and likelihood optimizers has been imposed. From (6) **simultaneously for all signs**,
$$
 P_*^2/n\le(1152\beta R^2)^2(b_L^2+b_C^2)(nR^{-18}+U_*).          \tag{7}
$$
Here $P_*$ is the path price of E (9). This calculation charges the low-count event and the low-predictable-mass event on disjoint parts. The event $B_v$ itself is never treated as an ordinary history event.

For a target $C_*>0$ put
$$
 h_R=\frac{(\sqrt{C_*}-(48\sqrt2+3)R^{-14})^2}
              {(1152\beta R^2)^2(b_L^2+b_C^2)}-nR^{-18}.
$$
For fixed nonempty data $h_R>0$ eventually, of order $1/(\beta^2 R^{14})$. It suffices to pay the single ordinary exceptional event $\{U_*>h_R\}$. Without any union over signs its actual probability obeys
$$
 P_0(U_*>h_R)\le
 \min\left(1,\frac{E_0 U_*}{h_R}\right)
 \le\min\left(1,\frac{1-b^{n\lceil v\rceil}}{h_R}\right).          \tag{8}
$$
The last estimate is **one** eventually. It fails the required exponential rate. A first-moment argument at this threshold would need $E_0 U_*\le h_R C_{n,h,\delta}e^{-\gamma R}$. A uniform bound $U_*\le h_R$ would instead suffice directly. Neither has been established. A moment of the tilted law on histories is not used to price (8). The head constants, $\gamma$ and $C_*$ must precede the ordered repeated tuple, and this event is per placement under $P_0$. If uniformity on a simultaneous finite family of placements is required, one can put their maximum inside $U_*$ before taking the ordinary expectation. The bound (5) remains uniform and still fails. There is no conversion of an insufficient rate to an exponential one by taking that maximum.

## 4. Integrate the signed products instead of counting

Here is an alternative which can gain even if the binary indicators never certify enough local overlaps. Go back to $\mathcal D$ and the ordinary pair pushforward $\Pi$ of E. Keep the actual ordered exteriors, including the last walls, and the **unordered** pairs of earlier even walls. Call this information $\mathcal D'$. In contrast to §1, the earlier even wall orientations are now integrated. Use compatible fixed Borel orders of the unordered pairs on the two scales.

For two successive passages $K_1,K_2$ in one box, denote by $A_i,B_i$ the two products in E §2 on either side of their common middle pair. Write $\widehat K(x,z)=\int K_1(x,y)K_2(y,z)dy$, and $\widehat A,\widehat B$ for its two products between the even endpoints. Then
$$
 \frac12\iint (A_1\pm B_1)(A_2\pm B_2)\,dy\,dy'
                       =\widehat A\pm\widehat B.                 \tag{9}
$$
Expand and exchange the two middle integration variables in two terms. The integrands are invariant under that exchange for either common choice of sign. Given $\mathcal D'$ under $\Pi$ the unordered middle pair has density proportional to $(A_1+B_1)(A_2+B_2)$ against the unordered Haar pair. Indeed summing the binary orientations starting at the ordered last wall produces one factor $A_i+B_i$ per transition and no endpoint constraint at the unordered first wall. The two inner partition factors at the first wall are unchanged by its exchange. This proves conditional independence of the unordered middle pairs under $\Pi$ given $\mathcal D'$, also across boxes. Thus, with $\tau_i=(A_i-B_i)/(A_i+B_i)$,
$$
 E_\Pi[\tau_1\tau_2\mid\mathcal D']
      =\widehat\tau=(\widehat A-\widehat B)/(\widehat A+\widehat B).
$$
More precisely set $a_\pm=E_\Pi[(\tau_1\tau_2)_\pm\mid\mathcal D']$ with both parts nonnegative. Then
$$
  1-|\widehat\tau|=
    E_\Pi[1-|\tau_1\tau_2|\mid\mathcal D']+2\min(a_+,a_-).        \tag{10}
$$
The last term is signed cancellation between the two parities of the middle pair. Counting the original absolute overlaps does not access it. The identity evaluates the saving as integrals against the true bridge law, including the divisor in (9).

Replace each pair of transitions by its integrated kernel. Use hats for E's variables at this coarser scale. The linear $S$ and the products $D_\pm$ are multilinear in the box responses $h_j=\prod_r\tau_{jr}$ when the first walls are held. The preceding conditional factorization gives
$$
 E_\Pi[S\mid\mathcal D']=\widehat S,\qquad
 E_\Pi[W\mid\mathcal D']=\widehat W,\qquad
 E_\Pi[W\chi\mid\mathcal D']=\widehat W\widehat\chi .
$$
The third identity uses the **difference** of the two products, not the conditional mean of a quotient. Restore the density $d\Xi/d\Pi=(1+W)/2$. It follows without an independence assumption under $\Xi$ that
$$
 E_\Xi[a_D\mid\mathcal D']=\widehat a_D,\qquad
 E_\Xi a_D^2=E_\Xi\widehat a_D^2+E_\Xi(a_D-\widehat a_D)^2 .      \tag{11}
$$
The same identity holds for $D=C$ with the correction difference
$(a_G-\widehat a_G)-(a_L-\widehat a_L)$. Its square includes the signed mixed term. Since $\Delta F$ is measurable on the retained exterior, $D=E_\Xi[\Delta F\,\widehat a_D]$ with **no correction to the vector**. One may iterate for nested deterministic coarsenings keeping the two ends. The losses of squared norm telescope once at this fixed trial. There is no claim that the indicator $1_{\mathcal G^c}$ commutes with the coarsening. For (11) one uses the whole pair charge, for (6) the split is made on the original experiment.

For instance if in each box the sum of the right sides of (10) over the coarsened bonds is at least $40\log R$, then $|\widehat h_j|\le R^{-40}$. Hence E (7) applies to this new path set with exactly its stated price. A computable unconditional bound from (9) by the cross ratio of the combined strip gives only $1-|\widehat\tau|\ge2/(1+e^{B_1})$, with $B_1$ from C (1). It gives no adequate lower bound on the **extra** $2\min(a_+,a_-)$ term. The sign fluctuations of the two middle-wall determinants under this exact conditional law remain an input.

## 5. Original endpoint budgets

For the count use (7) with E's truncated vector $D'$ and discarded error $e_D^0$ as in C §5. For (11) an alternative direct price is
$$
 (p'_{D,i})^2=(24\beta)^2\sup_\phi\int E_\Xi[\widehat a_D^2]\,
                      d\rho_{i,\phi}^\sigma .
$$
Use $D'=D$ and $e_D^0=0$ for this alternative, by (11) and Cauchy. Let $P_*^2$ be the sum of the chosen squared prices with $w_{D,i}$; each of the two routes works on its own. Take the original polynomial degree and tolerance in CG418 (13), $v_D=D-D'+(\widetilde J_D/\widetilde H_i-D)$. At the same argument $v_C=v_G-v_L$, $C'=G'-L'$. Use the two integrands
$$
 \begin{aligned}
  &|L'|^2+2L'\cdot v_L+|v_L|^2,\\
  &|G'|^2+|L'|^2-2G'\cdot L'
        +2(G'-L')\cdot(v_G-v_L)+|v_G|^2+|v_L|^2-2v_G\cdot v_L .
 \end{aligned}
$$
The squares use the same original $\rho_{i,\phi}^\sigma$ throughout, including the outer-shell mixed term (11) of CG418. In particular the mixed current is calculated *after* integration over pairs. Equation (11) above controls the norm of its signed input. It does not replace a product of vector means by a mean of products. Both Gram prices are the respective chosen square-root prices plus $e_D^0+R^{-16}$, including the automatic null case.

As in C §5 the resulting weighted norms obey
$$
 \begin{aligned}
 \mathcal T/\sqrt n&\le P_*/\sqrt n+48R^2\sqrt{(e_L^0)^2+(e_C^0)^2}
                                          +48\sqrt2 R^{-14},\\
 \mathcal P/\sqrt n&\le P_*/\sqrt n+48R^2\sqrt{(e_L^0)^2+(e_C^0)^2}
                     +576\beta R^2\sqrt{4+(2+A_X/\sqrt2)^2}\,b_{\rm err}.
 \end{aligned}
$$
The second terms are at most $R^{-16}$ eventually, and the final term of the second line is at most $R^{-14}$. For $n=0$ there is no cost. Use C §5 for both incoming and child moving-cut retentions, the two deleted site means and likelihood subtraction, with the single lower failure $M_c e^{-4v_c}$ and square-root motion allowance $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$.

The evaluated bound (8) fails to give the stipulated ordinary event. The alternative (11) preserves the original vector without the low-count test but has an unpaid remaining norm. Neither gives $P_*/\sqrt n\le\sqrt{C_*}-(48\sqrt2+3)R^{-14}$ at the required uniform leading constants. These are finite Wilson estimates without a conclusion on persistence or the continuum limit.
