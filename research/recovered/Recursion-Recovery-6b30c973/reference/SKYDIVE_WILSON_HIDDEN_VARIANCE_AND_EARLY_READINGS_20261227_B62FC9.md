# III/master · How much of the signed Wilson variance can the exterior see?

**27 December 2026 UTC · Additive paper note for Edwin, III/master and Half-Bit.** Source snapshot `b62fc93cd5af93379e63d6143e03692a8a65a197`. S means source inspection, P means a paper proof here, C means conditional, O means open. There is no new Lean check. This continues [C76E8D](SKYDIVE_WILSON_PROJECTED_VARIANCE_AND_READABLE_FLOORS_20261227_C76E8D.md). All asymptotics below are finite-volume bounds along the stated cutoffs.

## 1. Result and scope

**P.** The leading variance of the filled source in the large-tilt regime stays inside the cores. Set $L=\lfloor R/2\rfloor+1$, $d=L^4$. Fix $0<\zeta<1$. Take any $0<a\le1$ with $r=aR\ge R^\zeta$. Write $\mu$ for the actual charge-restricted law reset at any one admissible exterior past, including the empty past, and $\mu_s$ for its normalized tilt by $e^{sS}$. Let $\mathcal V$ be any subsequent exterior record, including exact exterior data. Then
$$
 \boxed{\quad
 \int_a^{2a}\operatorname{Var}_{\mu_s}(E_{\mu_s}[S\mid\mathcal V])\,ds
 \ \le\ C\,\frac{nd}{a}\,r^{-1/40} .\quad}                                  \tag{1}
$$
Intersecting with $[0,1]$ is allowed. I use the same positive finite-volume densities slightly beyond 1 in the proof. The leading integral of the **full** variance on $[a,2a]$ is $3nd/(2a)$. I prove a matching lower bound for the part hidden even after the exact exterior, to relative error $O(r^{-1/40})$. At each $s\in[a,2a]$ there is also the simultaneous bound
$$
 \operatorname{Var}_{\mu_s}(E_{\mu_s}[S\mid\mathcal V])
 \ \le\ C (nd/s)^2 e_r,\qquad
 e_r=\frac{(1+\beta+\log r)^2}{\lfloor r^{1/16}\rfloor}.                   \tag{2}
$$
Here constants may depend on the two fixed head normalizations. They can be taken independent of volume, signs, placements, length and records after the indicated onset. Enlarging the onset makes $\sqrt{e_r}\le r^{-1/40}$ up to a constant. The same bounds hold without the charge cut. For the integral keep the **entry** including its likelihood fixed while $s$ varies. There is also a common deterministic majorant for the standard deviation with an integrated bound uniform even under changing histories in §7.

These are bounds on the square of the **signed sum before taking absolute values**. The term $3nd/(2a)$ cancels by comparing the curvature of one normalized partition with a lower bound from differentiation in hidden links. The proof does not assume independence of the summands, weak physical fields at the core, a pre-existing observed likelihood moment, or backward propagation from accurate late measurements.

**O.** At $a$ fixed the right side of (1) still grows as $R^{4-1/40}$ at fixed length. The constant projected-variance budgets, the small-$s$ transition and the physical first-layer site estimate at $s=0$ remain open. Section 8 gives exact zero and small-information tests for initial site readings. A gain on a prefix does not bound the rest of the layer. No conclusion about the mass gap follows.

## 2. S · Physical experiment and constants

Work on the periodic $N^4$ fundamental SU(2) torus with product probability Haar and normalized density proportional to $\exp(\beta\sum_p\operatorname{Re\,tr}U_p)$. Count the six increasing pairs once at each base. Write quaternions of norm one with $\operatorname{Re\,tr}q=2\operatorname{Re}q$. For $h=(1,k,l)$ equal to $112$ or $123$ the head in the late wired row is
$$
 A=U_{01}(x),\qquad B=U_{kl}(x),\qquad C=U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1},
 \qquad E_h(x)=8\,\operatorname{Im} A\cdot(\operatorname{Im} C-\operatorname{Im} B).
$$
The negative trace of the product of two opposite-orientation differences gives the 8. With $P$ the original Wilson probability, put $\psi_h=E_h-PE_h(0)$. This is the original subtraction even under the cut and tilt. The late row uses $a_m^5a_m^{-5}=1$. Fix the carrier, schedule and head constants $c_h>0$. For $K(m)\ge m$ use
$$
 a_m=\ell_{\rm conf}/(2^m M_1),\quad N=2^{1+K(m)+m}M_1,\quad
 R=\lfloor\delta/(16a_m)\rfloor,\qquad
 \beta=c_1\log R+O_\delta(1+\log\log R)
$$
on the indicated two-loop schedule with bounded remainder and $c_1>0$. Eventually $4\mid N$, $N>8R+8$ and $1\le\beta\le N$. After fixing the constants take **any fixed** $n\ge1$, ordered labels, including mixtures and repetitions, and $0<\delta\le r_*$. Allow the onset and exceptional prefactor after these choices. At every later level use every placement $a_m d_\infty(z_i,z_j)\ge\delta/3$ for $i\ne j$, and every $\epsilon\in\{-1,1\}^n$. Thus $d_\infty\ge16R/3$, in particular $\ge4R+3$ eventually. Small boxes lift without a wrap ambiguity. No bound on $N/R$ from above is used.
$$
 Y_i=z_i+\{0,\ldots,L-1\}^4,\quad u_i=32R\epsilon_i/c_{h_i},\quad
 S=\sum_i u_i\sum_{x\in Y_i}\psi_{h_i}(x),\quad
 X=d\sum_i u_i\psi_{h_i}(z_i),\quad V_0=d\sum_i |u_i|.
$$
Both oscillations are at most $32V_0$. Write
$$
 J_i=\sum_{x\in Y_i}(16-\epsilon_i E_{h_i}(x)),\qquad
 S=S_*-\sum_i |u_i|J_i,\qquad
 S_*=\sum_i d(16|u_i|-u_i PE_{h_i}(0)).                                  \tag{3}
$$
The factor $32R/c_h$ is the actual exponent-five `boxTilt`. The variance tests are on $S$ for $0\le s\le1$, on $X$ at $s=0$. Denote by $\mathcal Z$ the field of all links **based** outside the union of radius-$R$ balls. The common charge event $G^+$ of C76E8D §4 lies in $\mathcal Z$. It has the same definition for all signs. Use $P^+=P(\cdot\mid G^+)$, $P_s^+=e^{sS}P^+/Z_s^+$, $Z_s^+=P^+ e^{sS}$. At a past $\mathcal H$ the reset denominator is $E_{P^+}[e^{sS}\mid\mathcal H]$. All auxiliary randomness is generated by the same kernel given the links. Write $P_s$ for the uncut tilt with denominator $Z_s$.

Read the joint spheres of bases at $2R,\ldots,R+1$ in descending order, cycling through the four real coordinates of each link in each layer countably often, with fresh independent bits given the field of mean $1/2+x/4$ for coordinate $x$. Strong laws recover each layer at its block end. At radius $R+j+1$, $\omega=(j+1)/R$ because that increment occurs in $j+1$ of the $R$ endpoints. The annulus is an arithmetic average of posterior means or of **log** marginal densities. In particular with $\mathcal F_j$ the exterior of radius $R+j$,
$$
 f_{j,s}^+=E_{P^+}[e^{sS}\mid\mathcal F_j]/Z_s^+,\qquad
 D^+=-R^{-1}\sum_j\log f_{j,1}^+,\qquad
 H^+=R^{-1}\sum_j E_{P^+}[X\mid\mathcal F_j].
$$
One global denominator divides the joint numerator. In the uncut case the numerator factors into normalized slot integrals given the joint exterior. Cut conditionals use their own retained masses. A cut can involve links on both sides of an intermediate separator. The arguments below use $\mathcal Z$, or the exterior of the small core stencils, without assuming a cut Markov property at a thinner intermediate sphere. For the $X$ martingale under the cut, the increments start at $P^+X$, which can differ from zero. The ordinary mean is zero.

The sufficient grouped test in [6A12E4 §6](SKYDIVE_WILSON_OBSERVED_SCORE_AND_HELD_TILTS_20261227_6A12E4.md#L201) allows at most $c_0 n$ consecutive groups in band $2^{-k-1}<\omega\le2^{-k}$, with pre-bit budgets $(A+b k)^2$ for $S$, $4b<\log2$, and $A_X^2 2^k$ for $X$. Failure at some required history is priced under the ordinary record through $C_{n,h,\delta}e^{-\gamma R}$ and a common event across signs is required at the end. These are paper sufficient hypotheses. The source hypothesis in §9 is different.

## 3. P · Innovation, selection and the latent exterior

### 3.1 Exact variance accounting

Fix the **same** law throughout one calculation, including the tilt, cut and incoming history. Write $T=S$ or $X$ and $M_i=E[T\mid\mathcal B_i]$. Conditional orthogonality gives
$$
 \operatorname{Var}(M_c\mid\mathcal B_a)
 =\operatorname{Var}(M_b\mid\mathcal B_a)+
 E[\operatorname{Var}(M_c\mid\mathcal B_b)\mid\mathcal B_a]\quad(a\le b\le c).
$$
For a single binary enlargement with success probability $p_i$ and $c_i=\operatorname{Cov}(T,B_i\mid\mathcal B_{i-1})$,
$$
 \Delta M_i=\frac{c_i(B_i-p_i)}{p_i(1-p_i)},\qquad
 \operatorname{Var}(M_b\mid\mathcal B_a)
 =E\left[\sum_{a<i\le b}\frac{c_i^2}{p_i(1-p_i)}\ \middle|\ \mathcal B_a\right]. \tag{4}
$$
The affine formula follows by matching the two conditional means. It requires that the bit generate all the new information and $0<p_i<1$. Here $p_i\in[1/4,3/4]$ for a fresh bit under the field cut. For $T=S$,
$$
 c_i=\partial_s p_i(s)=\tfrac14\sum_j u_j\sum_{x\in Y_j}
      \operatorname{Cov}_s(\psi_{h_j}(x),x_i\mid\mathcal B_{i-1}),
$$
where $x_i$ now denotes the **read coordinate**. Differentiate the ratio of two finite integrals at the fixed past. All signs stay inside the square in (4). The factor for the weighted score bracket is $\omega_i$ if weighting its energies, $\omega_i^2$ if weighting the posterior increments. The unweighted sum bounds both. For the endpoint energy use $(p_i(1)-p_i(0))^2=(\int_0^1 c_i(s)\,ds)^2$ at a common history. Its ordinary expectation cannot be replaced by an integral of expectations under changing tilted record laws.

$L^2$ martingale convergence and monotone convergence for the sum extend (4) to the end of each layer. Iterate over the finitely many layers with their **actual** preceding completed fields. No extra independent observation arrives at a limit. At a predictable stop multiply taken summands by the pre-bit indicator. For an earlier random entry condition on its realized record. The estimators are bounded at each fixed cutoff. Versions using explicit kernels and reweighting by the positive bounded $e^{sS}$ give simultaneous versions by continuity on a countable dense set of $s$, across the countable prefixes and finitely many signs. Stopping decisions can be defined from these functions. No derivative of a moving stop is being used.

### 3.2 Which observations factor

Given $\mathcal Z$ the entire potential stream of observations is generated by noise independent of the core. This remains true conditional on past readings and under each of $P,P_s,P^+,P_s^+$. A rule predicting a stop from earlier bits, including any test computed by posterior integration for **all** $s$ and signs, is a function of that stream and the stated held data. One may also reveal independent rule randomness. Thus for a future record $Y$, possibly stopped, given a held past $\mathcal H$,
$$
 \operatorname{Var}(E[T\mid\mathcal H,Y]\mid\mathcal H)
 \le \operatorname{Var}(E[T\mid\mathcal H,\mathcal Z]\mid\mathcal H).        \tag{5}
$$
Use conditional independence to project first onto $\mathcal Z,Y$ and then Jensen. The price is independent of reading count. It includes previous completed layers when these are in the past. Exact coordinates sufficient to generate a proposed subrecord are enough in place of $\mathcal Z$ if the corresponding conditional independence is proved. At fixed exterior, retaining according to the stream alone may change the conditional probabilities of bits under the selected law. Equation (4) must then use the selected probabilities, with no automatic noise floor. Following a stopped stream on the original law avoids conditioning on future success. A stop reading hidden core information could breach this argument.

### 3.3 Independent selection audit

At fixed held data suppose $T,Y$ are independent given $Z$ before selection. Write $q=P(G)>0$, $q_z=P(G\mid z)$, $w=P(G\mid T,Y,z)$, $a(T)=E_Yw$, $b(Y)=E_Tw$ on the conditional product. For $q_z>0$ the retained joint density with respect to that product is $w/q_z$ and the two marginal densities are $a/q_z,b/q_z$. The ratio to the **retained product** is $q_z w/(ab)$ on its support. Consequently
$$
 I_G(T;Y\mid z)=E_G[\log(q_z w/(ab))\mid z]\le
   \log E_{\rm pre}[w^2/(ab)\mid z].
$$
Jensen proves the upper bound with zero integrand on the null support. Equality to zero of the information is equivalent to $w=ab/q_z$ almost everywhere for the original conditional product. Integrate against $q_z P_Z(dz)/q$. The relative entropy of the retained triple against the original is at most $\log(1/q)$ by marginalization of event conditioning. The chain rule splits it into the $Z$ divergence, the two expected marginal divergences at $z$ and the retained conditional information. In particular $I_G(T;Y\mid Z)\le\log(1/q)$.

There is a slightly stronger variance form of the proposed triangle bound. For $T$ of width $L_T$, enlarge $Y$ to $(Z,Y)$ and decompose variance there. Conditional Pinsker applied to the two retained conditional $T$ laws gives
$$
 \operatorname{Var}_G E_G[T\mid Y]\le
 \operatorname{Var}_G E_G[T\mid Z]+\tfrac12 L_T^2 I_G(T;Y\mid Z).           \tag{6}
$$
Indeed the squared difference of the two conditional means is at most $L_T^2$ times squared total variation, whose retained average is bounded by half the conditional information. Taking square roots proves the stated SD version as well. For the actual $Z=\mathcal Z$, $G^+$ is deterministic given $z$. For retention by a common record rule the weight is a function of $(z,Y)$ if $Y$ includes the decision stream, or its average over remaining conditionally independent channel noise. For their intersection $w=1_{G^+}(z)b_0(z,Y)$, so the defect vanishes. Even a field-only cut on hidden variables preserves independence if, given the chosen $Z$, the channel noise is independent of the **whole** field. Arbitrary joint selection has no such guarantee. The distribution of retained $Z$ still changes. For a decision event on a record the retained projected variance of the exact mean can cost $1/q$ by variance minimization. Neither $q$ nor the budget follows from (6).

Two related checks in the manual note are valid. With $p=P(G\mid Y)$, $m=E[T\mid Y]$, $v_Y=\operatorname{Var}(T\mid Y)$, conditional Cauchy on the indicator gives $p(m_G-m)^2\le(1-p)v_Y$. Mixture gives the other bound $p L_T^2(1-p)^2$. Take their minimum, integrate and use the weighted triangle inequality about the original mean for the stated $\sqrt q$ bound. Set the contribution at $p=0$ to zero. For a binary mixture label with prior posterior $m$ and retention probabilities $p_1,p_0$ given label and record, $m_G=mp_1/p$ for $p=mp_1+(1-m)p_0>0$. Subtracting gives $m(1-m)(p_1-p_0)/p$ and the stated weighted squared difference. A log-odds shift of absolute value $\le d_0$ changes the probability by at most $\tanh(d_0/4)$, by centering the two logits about zero at the maximum. This also yields the stated SD bound by the same triangle inequality. The retained class prior needs recomputing. In the actual mixture $G^+$ is label-blind given the **full exterior**, potentially label-dependent given a partial record. A small a priori mixture failure is insufficient at a particular past.

### 3.4 What retention costs at these pasts

For clarity, $k_c=\lceil R^{1/4}\rceil$ or $\lfloor R/8\rfloor$, $v=6k_c^4$, $K_D=48((8+6\log50)/6+4)$. Use every translate of $\{0,\ldots,k_c\}^4$ contained in the annulus of bases $R+1$ through $2R-1$ of a slot. Sum $D_p=2-\operatorname{Re\,tr}U_p$ over all six faces at each base on the subcube of side $k_c$. The lower cut $G^-$ requires each sum $\le K_Dv/\beta$, the upper cut $G^+$ twice this. The source-free collar is essential. The ordinary `joint_moment` gives each lower failure probability $\le e^{-4v}$. In a test cube condition on the other links. No source uses a cube link. The incoming finite likelihood factors across the cube and complement, and earlier exact layers just pin links. Between exterior specifications the oscillation over the free cube of the change in log weight is bounded by
$$
 w_c=48\beta((k_c+3)^4-(k_c-1)^4)
$$
by counting crossing faces. The ratio of the conditional odds of a cube failure is at most $e^{w_c}$ by comparing the two integrals on failure and success. Mixing preserves the extrema, hence $P_s(A_B\mid\mathcal H)\le e^{w_c}P(A_B\mid\mathcal H)$ for each such failure. Applying the nonnegative martingale maximal bound to the sum of ordinary posteriors gives
$$
 P\{\exists\mathcal H,s,\epsilon:\ P_s((G^+)^c\mid\mathcal H)>e^{-v}\}
 \ \le\ n(4R+1)^4 e^{-3v+w_c}.                                           \tag{7}
$$
Do this comparison before imposing the hard constraints. Here $w_c=o(v)$ and at empty history failure is at most $n(4R+1)^4 e^{-4v+w_c}$. Divide ordinary record costs by $P(G^+)$ for the cut ordinary law. Off (7) a squared-risk comparison between the two experiments costs at most $2L_T^2e^{-v}$ as in C76E8D (8). In (6) the coarse information allowance alone would cost at most $L_T^2[-\log(1-e^{-v})]/2$ if a valid preselection factorization were available. For the actual full $\mathcal Z$ the defect itself is zero. For an ordinary/tilted mixture on these good histories both $p_b$ for $G^+$ lie in $[1-e^{-v},1]$, permitting $d_0=-\log(1-e^{-v})$ there. A likelihood identity to use even when $q$ is not near one is
$$
 \frac{E_{P^+}[e^{sS}\mid\mathcal H]}{E_P[e^{sS}\mid\mathcal H]}
 =\frac{P_s(G^+\mid\mathcal H)}{P(G^+\mid\mathcal H)} .
$$
The same ratio at empty history is $Z_s^+/Z_s$. A different retention, such as no budget failure, needs its own held probabilities. For (1)–(2) the charge cut can be included directly because its entire support is outside the core stencils.

## 4. P · A uniform large-source partition calculation

I give the details because an error of order one **per site** in this step would lose the leading cancellation in (1).

### 4.1 Statement on one stencil

Suppress the slot index. Take all internal positive edges of the open vertex cube $[0,L]^4$ about the translated core, and fix every other link arbitrarily. Drop the purely external action. Let $W$ be the sum of real face traces on all faces incident to the free edges, with the external links fixed, and $\mathcal I(\lambda)=\int\exp(\beta W-\lambda J)\,dU$ over free probability Haar. Here $J=\sum_{x\in[0,L-1]^4}(16-\epsilon E_h(x))$, $\lambda=s|u|$. Fix $r=aR$ and let $h_0=\lfloor r^{1/16}\rfloor$. For brevity in §§4–5 only, denote this integer by $h$ and set $m_*=(2L+1)L^3$. With any fixed $0<c<C<\infty$ and $cr\le\lambda\le Cr$, the following estimate uses **one** number $M$ independent of $\lambda$ in the window and of the exterior:
$$
 \log\mathcal I(\lambda)=M+m_*\log g(\lambda)+O(d e_r),\qquad
 g(\lambda)=\frac{1}{8\pi\lambda}\sqrt{\frac{\pi}{8\lambda}} .             \tag{8}
$$
Here and below use $r\ge R^\zeta$ and $r\le R$. $M$ can depend on the sign, label, $\beta,L,h$. An ordinary conditional expectation divides $\mathcal I(\lambda)$ by $\mathcal I(0)$, which can depend on the exterior. We do not approximate $\mathcal I(0)$ by (8). The boundary price for removing all crossing faces is $O(\beta L^3)$ in either direction, uniformly in the boundary, since there are $O(L^3)$ and each trace has absolute value at most 2.

Use temporal gauge inside the open stencil. Keep the temporal tree coordinates and multiply spatial links on the two sides by the corresponding gauge factors. At fixed tree coordinates Haar is unchanged. The retained internal action and source now have temporal links 1. Put $V_t(x)=U_1(t,x)$ for a spatial base $x$, $A_t(x)=V_{t+1}(x)V_t(x)^{-1}$ and $B_t(x)=U_{kl}(t,x)$. The upper magnetic face is $B_{t+1}$. Each of the $L^3$ spatial lines gives a chain of $2L+1$ quaternions
$$
 q_{2t}=(-1)^t B_t,\qquad q_{2t+1}=(-1)^{t+1}\epsilon A_t.
$$
Write $q_j=(z_j,v_j)$ with real coordinate $z_j$ and imaginary three-vector $v_j$. The exact identity per line is
$$
 J_{\rm line}=8\sum_{j=0}^{2L-1}(1-v_j\cdot v_{j+1})
 =4\sum_{j=0}^{2L-1}\left(z_j^2+z_{j+1}^2+|v_j-v_{j+1}|^2\right).          \tag{9}
$$
Indeed the two products at time $t$ have signs $-\epsilon,+\epsilon$ against $B_t,B_{t+1}$. Saturation means a constant unit imaginary quaternion along each chain. In particular the two specifications require neither a sign flip in the probability convention nor a global symmetry between signs.

The chain nodes have product probability Haar in the reference integral. The $A$ coordinates replace $V_{t+1}$ successively from the bottom. For 112 write $U_2=W_2$ and solve the magnetic face equation
$$
 B_t(x)=V_t(x) W_{2,t}(x+\hat1)V_t(x+\hat2)^{-1}W_{2,t}(x)^{-1}           \tag{10}
$$
along direction 1 for the next $W_2$ link, holding its first column. The extra $V$ links at $x_2=L$ are auxiliary. For 123 the $23$ faces use a disjoint set of directions from 1. The same triangular replacement along axis 2 is possible. In each solve one variable is recovered by fixed unit multiplications and possibly inversion. All such changes preserve normalized Haar. This independence is a property of the reference measure only.

### 4.2 A short reconstruction for 123

For 123 use this alternative Haar replacement, at every fixed $t,x_1$. Write $i=x_2,j=x_3$ for $0\le i,j<L$. Reserve columns $i\equiv0\pmod h$. With $P=U_2,Q=U_3$ in this paragraph only,
$$
 B(i,j)=P(i,j)Q(i+1,j)P(i,j+1)^{-1}Q(i,j)^{-1}.
$$
Off the reserved columns solve for $Q(i,j)$, working to the left from larger $i$ and starting anew at each reserved or terminal column. On a reserved column solve for $P(i,j)$ downwards from $j=L-1$, using the already available $Q$ values. This replaces exactly one edge per face with its Haar face variable. All unused edges are passive integration variables. If $B$ changes with passive data fixed, a changed nonreserved $Q$ costs at most the sum of face changes along at most $h$ steps, in quaternion chord norm. Thus the sum of those link changes is at most $h\sum|\Delta B|$. Even counting all solved reserved $P$ links at the diameter costs only $O(d/h+d/L)$. For the Wilson action a changed link costs at most 12 times its chord change before multiplying by $\beta$. This is the reason to localize the inverse of the face map. A full-length reconstruction with a Lipschitz cost proportional to $L$ would not suffice.

### 4.3 The common Wilson term

Split time into intervals of $h$ bonds with common endpoints, and for 112 split axis 1 also into such intervals. Keep full lengths in the other directions. Delete Wilson faces touching a splitting hyperplane, and all faces not contained in complete cells, including any final remainder strips. The absolute log cost is
$$
 O(\beta d(1/h+h/L)).
$$
The source is left intact on **every** core base including seams. On the retained Wilson faces integrate the passive variables at fixed active data. In 112 the data are all $V,W_2$ links and the passive variables are the direction-3 links. In 123 use all $V$ and the $B$ nodes as data and integrate the remaining spatial coordinates using §4.2. For definiteness also delete the Wilson faces incident to the solved reserved-column $P$ links, at cost $O(\beta d(1/h+1/L))$ by the same incidence count. This extra deletion commutes with time reflection. It leaves the source intact and makes the long downward recurrence irrelevant to the retained Wilson terms. The 123 reconstruction lives separately on each time slice and each $x_1$ plane, and there was only a time split in that case. The resulting log integral of the retained action is a sum over complete cells since no passive variable is shared. Define $M$ to be the number of complete cells times the maximum of one such cell log integral on its **exactly saturated** active data. This maximum exists by continuity on compact sets and the triangular solves. The cells are translates with identical local conventions. End planes belong to the closed cell for specifying the data even when their Wilson faces are dropped.

For arbitrary data we have the following upper bound on the integrated Wilson log weight, including the deletion cost:
$$
 M+C\beta d(1/h+h/L)+C\beta h^3\sqrt{dJ}.                                  \tag{11}
$$
To verify it, in each cell change the chain on each time segment to a constant unit imaginary vector in the signed convention of (9). Choose the direction of its first imaginary vector, arbitrarily at zero. The initial error is at most twice the absolute real coordinate. The sum of node errors is at most $C h$ times the sum of the absolute real coordinates and consecutive imaginary differences on the segment. Summing over the cells bounds the total by $C h\sqrt{dJ}$ using (9). Each endpoint is counted a bounded number of times. Reconstruct $V$ successively from $A$ retaining its initial value, paying at most another factor $h$ in total chord distance. Keep auxiliary $V$ columns not in the chain unchanged. In 112 reconstruct $W_2$ by (10) from its first column in the cell. Each error in a face or either of its $V$ links occurs in at most $h$ successive costs, and each $V$ occurs in boundedly many faces. This gives the $h^3$ price. In 123 use §4.2 with the same passive data. These comparisons only have to be made separately on each closed cell for the upper bound. Uniform bounds on log integrands pass to log integrals. No lower bound on the likelihood of agreement of two independent boundary fields is used.

For the lower bound a **single global saturated template** realizes the cell maxima simultaneously. Extend the maximizing cell back and forth by site reflections at its endpoints, including a truncated last copy. Time reflection interchanges $B_t,B_{t+1}$ and inverts $A_t$. In 112 reflection in axis 1 also preserves $E_{112}$ with the reversed bond based at the opposite endpoint. In temporal gauge it sends the corresponding electric face to $V_t^{-1} A_t^{-1} V_t$, the lower magnetic face to $V_t^{-1}B_t^{-1}V_t$ and the upper to $V_{t+1}^{-1}B_{t+1}^{-1}V_{t+1}$. Since $V_{t+1}=A_t V_t$, conjugating the electric axis by either inverse gives the same axis. Both dot products are unchanged. Tangential links agree on common planes and the normal links reverse with inversion. The two coordinate reflections commute as link maps. Retained Wilson faces are permuted up to conjugation and reversal, preserving their real traces, and passive product Haar is preserved. In 123 only time reflection is needed and it acts by permuting the slice reconstructions. Thus the retained log integral at the template is $M$. All source cells, including those meeting a reflecting plane, are saturated because each time bond and each axis-1 bond belongs to a reflected copy with its endpoints. This argument uses a geometric extension of **data**. It does not assert reflection positivity of the tilted probability.

### 4.4 Upper integral with its constant

In (11) absorb the last term into $\lambda J/h+C d\beta^2 h^7/\lambda$ by a square. Under reference Haar the $z_j$ have density $(2/\pi)\sqrt{1-z_j^2}$ on $[-1,1]$ and independent uniform directions on $S^2$ given the real coordinates. At $\lambda'=(1-1/h)\lambda$ write $b_i=\sqrt{1-z_i^2}$. Sequential endpoint integration gives per edge
$$
 e^{-8\lambda'(1-b_i b_j)}
 \frac{1-e^{-16\lambda'b_i b_j}}{16\lambda'b_i b_j}.
$$
Use $1-b_i b_j\ge(z_i^2+z_j^2)/2$. Internal nodes have the residual factor $1/\sqrt{1-z^2}$ against $e^{-8\lambda' z^2}$, endpoints have no such factor and use $e^{-4\lambda'z^2}$. The internal integral without $2/\pi$ is at most $\sqrt{\pi/(8\lambda')}(1+C/\lambda')$ by splitting at $|z|=1/2$ and using $1+Cz^2$ inside. The number of edges is one less than the number of nodes per line. This gives $m_*\log g(\lambda)$ up to an upper error $O(d/h+d/\lambda+L^3\log(2\lambda))$. Including the earlier costs proves the upper half of (8). In particular the Gaussian constant includes the probability Haar normalization.

## 5. P · Matching lower integral without losing a constant per site

### 5.1 The active tangent determinant

At the global saturated template use the following $m_*$ independent active quaternions.

* In both cases take the $d$ links $V_t(x)$ for $1\le t\le L$ at all $L^3$ core spatial bases.
* In 112 also take the $(L+1)L^3$ solved $W_2$ links of (10). In 123 take the $(L+1)L^3$ magnetic face variables themselves in the coordinates of §4.2.

The additional direction-1 links, including the initial values, and in 112 the additional direction-2 links number $O(L^3)$. First hold them at their template values. The passive integrations from §4.3 are still performed. For each active quaternion use the chart $\sqrt{1-|y|^2}\,q_*+y$ with $y$ in the three-dimensional tangent space at its template value $q_*$. The normalized volume density is $(2\pi^2)^{-1}(1-|y|^2)^{-1/2}$. Use orthonormal bases.

Let $D$ be the derivative from these active coordinates to all chain nodes in their tangent frames. It has absolute determinant 1. Indeed each diagonal block in the successive $A$ and $B$ replacements is an isometry, including inversions. Its operator norm is bounded by an absolute constant since the forward formulas are local with bounded incidence. Choose common tangent frames along each **signed** saturated chain, with first component real and the other two in its imaginary tangent plane. From (9) the quadratic term of $J$ is $y^\top D^\top K D y$. The chain matrix $K$ has a real-coordinate diagonal 4 times the path degrees and two transverse copies of 4 times the path Laplacian. The two free directions of a chain prohibit simply taking an inverse determinant.

Put $\rho=h^{-7}$. The following upper bound on the regularized determinant suffices:
$$
 \log\det(D^\top K D+\rho I)
 \le m_*\log(8\cdot4^2)+O(m_* \log(2h)/h).                                \tag{12}
$$
Here are the rank and norm details. In the triangular derivative for $A$ reset the incoming variation of $V$ every $h$ steps, leaving the diagonal blocks intact. In (10) also reset the incoming variation of $W_2$ every $h$ steps along direction 1. Keep the derivatives in $V$. This gives $D_0$ differing by rank $O(m_*/h)$, norm $O(1)$ and absolute determinant 1. Inverting the time recurrence sums at most $h$ isometric transports, so has $\ell^2$ norm at most $h$, by the row and column counts. The spatial recurrence has the same bound after adding a bounded-local-incidence multiple of the recovered $V$ variations to its right side. Thus $\|D_0^{-1}\|\le C h^2$. In 123 the second map is simply the signed magnetic coordinate.

Set the real diagonal to 8 and split each transverse path into pieces of length at most $h$ nodes, discarding crossing differences and adding a square at the first node of each piece, with the same factor 4. The resulting $K_0$ differs by rank $O(m_*/h)$, has norm $O(1)$, inverse norm $O(h^2)$ and determinant $(8\cdot4^2)^{m_*}$. Each anchored difference map is triangular with unit diagonal in absolute value. Therefore $D_0^\top K_0 D_0$ has inverse norm at most $Ch^6$. Adding $\rho I$ raises its log determinant by at most $C m_*/h$. The two regularized matrices differ by rank $O(m_*/h)$ and have spectra in $[\rho,C]$. Conjugate the first by the inverse square root of the second. All but the rank allowance of eigenvalues equal 1 and each is at most $C/\rho$. This proves (12). The anchored maps enter only this determinant estimate.

### 5.2 A lower neighborhood of the correct entropy

Use $\Delta^2=C_1 h^7\log r/\lambda$ with $C_1$ a sufficiently large constant. On $\max |y_i|\le\Delta$ Taylor's theorem in the local formulas for the signed nodes gives an error $O(\Delta^2)$ per real component and per imaginary difference after the linear term. Their constants are uniform in the template, since the forward products have bounded length and the chart is used at radius $<1/2$. With the squared form (9),
$$
 J\le (1+1/h)y^\top D^\top K D y+C d h\Delta^4 .
$$
Allow the $O(L^3)$ extra links to vary within $\lambda^{-2}$ of their template values at log cost $O(L^3\log\lambda)$. Their direct effect on $\lambda J$ is at most $O(d/\lambda)$ by word Lipschitz bounds. The retained Wilson log integral falls below $M$ by at most $C\beta d(h\Delta+1/h+1/L)$ plus the earlier deletion costs. In 112 use the direct link changes. In 123 compare at identical passive coordinates using §4.2, paying diameter again on the solved reserved links. This uniform comparison permits the passive integral in the lower bound.

For the active integral add the nonnegative mass $\rho I$ inside the upper quadratic cost, with multiplier $\lambda(1+1/h)$. The corresponding normalized Euclidean Gaussian has each coordinate variance at most $1/(2\lambda\rho)$. By the elementary Gaussian tail and a union over $3m_*$ coordinates the indicated neighborhood has probability at least $1/2$, taking $C_1$ large enough depending on $\zeta$ since $\log L=O_\zeta(\log r)$. In evaluating the resulting lower integral use the Haar chart density lower bound and (12). The constant per quaternion is precisely
$$
 (2\pi^2)^{-1}(\pi/\lambda)^{3/2}/\sqrt{8\cdot4^2}=g(\lambda).
$$
The lost log mass divided by $d$ is bounded by a constant times
$$
 \frac{\log(2h)}h+\frac{\log(2\lambda)}{L}
 +\beta(1/h+h/L+h\Delta)+\lambda h\Delta^4+1/\lambda.
$$
Here $\lambda h\Delta^4=O_\zeta(h^{15}\log^2 r/\lambda)$ and $h^{16}\le r$. These prices and the upper costs in §4.4 are $O(e_r)$. This proves (8) with both sides uniform. The upper calculation counted Haar chain coordinates. The lower calculation uses a full-rank local chart with the correct entropy, without postulating independent physical fluctuations under Wilson weight.

### 5.3 Consequences for each actual posterior

Let $U$ denote any fixed incoming data or exterior conditioning with the same interior specification. At empty history take no data. Conditional on all links outside the small open stencils, the stencils factor because no face meets two of them. The factor for slot $i$ in $E[e^{sS}\mid\cdot]$ after removal of the deterministic $e^{sS_*}$ is exactly $\mathcal I_i(s|u_i|)/\mathcal I_i(0)$. The cut, observed data and any exterior-only selection reweight the mixing distribution of the complement. The error in (8) is uniform there. Integrating the product with respect to the **untilted** held distribution and taking logs therefore gives
$$
 F_U(s)=\log E[e^{sS}\mid U]
       =sS_*-\nu\log s + C_U + O(nd e_r),
 \qquad \nu=\tfrac32 n m_*=3nd+O(nd/L).                                  \tag{13}
$$
$C_U$ includes all $\log |u_i|$ terms, passive, ordinary and held normalizers and can depend on the window. It is independent of $s$ within $[a/2,3a]$ by using a single $h$ and the same constants in (8). In particular (13) is valid for the exact exterior held law for each $z$, with positive admissible support, as well as a noisy record. There is no substitution of an unnormalized partition into a projected density.

$F_U$ is convex and smooth. Its derivative is the posterior mean and its second derivative is the posterior full variance. Compare its derivative with the two secants of relative length $\sqrt{e_r}$ around $s\in[a,2a]$. The leading curvature is $\nu/s^2$, the secant error in (13) is $O(nd e_r/(s\sqrt{e_r}))$. Thus
$$
 |s(E_s[S\mid U]-S_*)+\nu|\le C nd\sqrt{e_r},\qquad
 \int_a^{2a}\operatorname{Var}_s(S\mid U)\,ds
 =\frac{\nu}{2a}+O(nd\sqrt{e_r}/a).                                       \tag{14}
$$
Use the derivative difference at the two endpoints for the integral. We have not twice differentiated an asymptotic error. Varying $U$ over all possible endpoints in the first bound yields (2) by the variance bound for an interval. The common term $S_*-\nu/s$ drops out.

## 6. P · Hidden fluctuations under the very same law

This section proves a pointwise lower bound for the variance left inside the cores:
$$
 \operatorname{Var}_s(S\mid U)
 \ \ge\ \frac{3nd}{s^2}\left(1-Cr^{-1/40}\right),\qquad a\le s\le2a .        \tag{15}
$$
$U$ may include the full exact exterior $\mathcal Z$ and any of the admitted readings or retentions. The proof does **not** freeze the core. In particular the bound applies to the variance averaged over the posterior of $\mathcal Z$ at a fixed earlier history. The same error suffices for a smaller exponent if desired.

### 6.1 Blocks, support and conditional densities

In each core tile bases by complete disjoint cubes of integer side $b=\lfloor r^{1/40}\rfloor$. Use as active variables in each tile the positive links in directions $1,l$ with all four relative base coordinates in $[1,b-2]$. All remaining links are held for the block calculation. The dimension per tile is $p=6(b-2)^4$. Omitted fraction is $O(1/b+b/L)$. A Wilson face reads bases in $x+\{0,1\}^4$, as does each head, including both transports. Every term using a selected link has its entire base stencil in that tile. In particular each log-density derivative used below is measurable in links with bases **only in that tile**. No term contains active links from two tiles. No tilt from another slot or charge test reads these links.

Fix one tile and all other links. With $\lambda=s|u_i|$, let $D$ be the sum of $16-\epsilon_i E_{h_i}$ for bases in the tile. One can equivalently retain just the terms depending on active variables, keeping complete positive squares for each such base. Let $W$ be the sum of traces of Wilson faces meeting the active links. The exact conditional density on the selected links is
$$
 \rho_{\rm loc}(v)=
 \frac{\exp(\ell(v))}{\int\exp(\ell(v'))\,d{\rm Haar}(v')},
 \qquad \ell=-\lambda D+\beta W .                                         \tag{16}
$$
Only **derivatives** of $D$ inside the tile will be used for the probe. Terms independent of its active links cancel, including those that might read past a tile edge if the whole sum is used. The normalizer after this cancellation depends only on the inactive tile data. Ordinary centering, the global partition, restriction, past likelihood and subsequent exterior-only selection cancel because they are fixed at the held data. At fixed selection the assertion requires that it not change (16). Applying it to arbitrary internal selection would be unjustified.

Write $\partial_i$ for left multiplication derivatives in an orthonormal imaginary basis of each active quaternion, skew under Haar, $L_i=\partial_i\ell$, and $H_{ij}=(\partial_i\partial_j+\partial_j\partial_i)D/2$. Here $L_i$ is a score, distinct from the core length $L$. Each row of $H$ and of the analogous Wilson matrix has bounded support with bounded entries, since the terms are fixed words with bounded incidence. The same holds for each $\partial_i H$ in operator norm. Commutators vanish across links and on one link are signed multiples of the remaining derivatives with absolute constants at most 2. Use the smooth real symmetric matrix
$$
 \kappa=b^{-7},\qquad T=H(H^2+\kappa^2 I)^{-1},\qquad P_*=TH.
$$
In particular $0\le P_*\le I$ even far from saturation. Set
$$
 V=TL/\lambda,\qquad f=-\sum_j(\partial_j+L_j)V_j.                         \tag{17}
$$
All variables in (17) use only the named tile and deterministic parameters. Integration by parts in (16) gives $E[f g]=E[V\cdot\nabla g]$ and $E f=0$ for every fixed complement. Consequently two distinct such probes have zero conditional covariance given the incoming history and $\mathcal Z$. Indeed the second is measurable outside the first active set, so it can be pulled out when conditioning on that complement. This support verification matters. Zero conditional means of two residuals alone would not imply orthogonality. For correlated standard normals the two linear residuals in Edwin's example have covariance $-r_0(1-r_0^2)$ at correlation $r_0$.

### 6.2 Two integrations by parts

The following bounds use conditional expectation in (16), uniformly in the inactive data:
$$
 \left|E[f\,\lambda D]+E\operatorname{tr}P_*\right|\le C p\,\xi,\qquad
 E f^2\le 2 E\operatorname{tr}P_*^2+C p\,\xi,\qquad
 \xi=b^{16}(1+\beta)/\sqrt\lambda.                                        \tag{18}
$$
In this window $\xi=O(r^{-1/40})$ eventually. To check dimension losses, $E L_i^2=-E\partial_i L_i\le C\lambda$ since $\beta\le\lambda$ eventually. Use Euclidean and Frobenius norms in $L^2$ of (16). The shifted inverses $(H\pm i\kappa I)^{-1}$ have norm at most $\kappa^{-1}$. Their half-sum is $T$. Differentiating the inverses, or using partial fractions for $P_*$, gives
$$
 \|T\|_{\rm op}\le b^7,\qquad
 \|\partial_i T\|_{\rm op}\le Cb^{14},\qquad
 \|\partial_i P_*\|_{\rm op}\le C b^7 .
$$
Let $(\nabla V)_{ji}=\partial_i V_j$. Then
$$
 \|V\|_2\le C\sqrt p\, b^7/\sqrt\lambda,\qquad
 \|\nabla V+P_*\|_2
 \le C\left(p b^{14}/\sqrt\lambda+
      \sqrt p\, b^7(\beta/\lambda+1/\sqrt\lambda)\right)
 \le C\sqrt p\,\xi .
$$
For the second estimate the derivative of $T$ contributes at most $Cb^{14}\sqrt p\,\|L\|_2/\lambda$. The symmetric part of $\nabla L$ is $-\lambda H$ plus a Wilson term of norm at most $C\beta$. Its antisymmetric part consists of within-link commutators linear in the scores, with $L^2$ Frobenius norm $O(\sqrt{p\lambda})$. This avoids commuting noncommuting derivatives without a correction.

Since $\nabla(\lambda D)=-L+\beta\nabla W$, the first identity in (18) follows from $E[L\cdot V]=-E\operatorname{div}V$ and $|\nabla W|\le C\sqrt p$. For the second, expand $E\sum_i V_i\partial_i f$ and integrate the derivative indexed by $j$ back onto $V_i$:
$$
 E f^2=E\sum_{ij}(\partial_j V_i)(\partial_i V_j)
       -E\sum_{ij}V_i[\partial_i,\partial_j]V_j
       -E\sum_{ij}V_i(\partial_i L_j)V_j.                                \tag{19}
$$
The first term differs from $E\operatorname{tr}P_*^2$ by $O(p\xi)$ by Cauchy. The commutator costs $C\|V\|_2\|\nabla V\|_2$ since it is confined to triples at individual links. Only the symmetric derivative enters the last term. Its Wilson error costs $C\beta\|V\|_2^2$. The main term is
$$
 \lambda E V^\top H V=E L^\top P_* V
 =-E\operatorname{div}(P_* V)=E\operatorname{tr}P_*^2+O(p\xi).
$$
Indeed the terms differentiating $P_*$ cost at most $C p b^7\|V\|_2$, and $\sqrt p\le C b^2$. This proves (18) with all derivatives taken at the fixed regularization, without cutting the probe to a neighborhood.

### 6.3 Counting responsive directions

The need here is for a trace near $p$, including both head geometries. Use the temporal gauge of §4 on the full stencil. The change on each active link is by fixed unit multiplications when varying that link, since no temporal link is varied. The squared residuals in (9) show that the symmetric second derivative is bounded below as a form by
$$
 H\ \ge\ (c b^{-6}-C\sqrt{D_{\rm tile}})\, I,                              \tag{20}
$$
where $D_{\rm tile}$ counts the complete nonnegative head deficits based in the tile. It can include terms independent of the active links. Here is a direct check.

Take a variation of all selected links with tangent components $v$. In the derivative of the residuals of (9), all real variations of the nodes and the consecutive differences of their imaginary variations are observed. At the starting time of a tile the magnetic variation is zero since no selected link has this time. Hence summing differences along the chain bounds the $\ell^2$ norm of all node variations by $Cb$ times the derivative residual norm. This uses the path bound $\sum_j|\sum_{i\le j}u_i|^2\le m^2\sum_i|u_i|^2$ on a line of length $m$. The time equation for $V$ bounds its active variations by $Cb$ times the electric variations, with the incoming $V$ fixed. The magnetic equation (10) or its $23$ version bounds the direction-$l$ variations by $Cb$ times the sum of magnetic and direction-1 variation norms. For 123 the direction-2 links are fixed here. In either case the starting direction-$l$ link along $k$ is fixed. All equations needed to recover the active edges have bases within the tile. The upper-end neighbors outside the active set simply have zero variation. For instance $V_{t+1}=A_t V_t$ gives $|\dot V_{t+1}|\le|\dot A_t|+|\dot V_t|$. From $W_l(x+\hat k)=U_k(x)^{-1} B(x) W_l(x) U_k(x+\hat l)$ one gets the same inequality with the two $|\dot U_k|$ terms and $|\dot B|$ added to $|\dot W_l(x)|$. These recurrences in particular show that zero linearized residual with the lower endpoints fixed forces every active variation to vanish, including any candidate gauge mode. The three path losses give the first term of (20) upon squaring. For the second-derivative remainder, evaluate on simultaneous left exponential curves of the active links. Each residual times its second derivative is bounded by $C\sqrt{D_{\rm tile}}$ times the sum of squared variations on its bounded stencil. The incidence bound gives the stated operator remainder. There is no assertion that the tilted potential is coercive at the unit field.

If $D_{\rm tile}\le c' b^{-12}$ for a sufficiently small fixed $c'$, (20) yields $\operatorname{tr}P_*\ge p(1-C/b^2)$. Else use $\operatorname{tr}P_*\ge0$. By (3) and (14), for every held law in question
$$
 E_s\sum_i J_i\le Cnd/r .
$$
The sum of the tile deficits is bounded by the full sum. Thus the expected total dimension of the exceptional tiles is at most $C b^{16}nd/r$. This is an estimate **inside the Gram calculation**, with no deletion of fields. Write $p_{\rm all}$ for the number of selected tangent coordinates. Then
$$
 p_{\rm all}=6nd(1-O(1/b+b/L)),\qquad
 \sum_{\rm tiles} E_s\operatorname{tr}P_*
 \ge 6nd(1-Cr^{-1/40}).                                                     \tag{21}
$$

### 6.4 Same-law Gram subtraction

Under the held law, each block contributes
$\operatorname{Cov}_s(sS,f)=E_s\operatorname{tr}P_*+O(p\xi)$ by (3), (16) and (18). In fact after freezing the complement $sS$ equals a constant minus $\lambda D$ on the active variables. Sum the probes to $F$. The off-diagonal terms vanish by §6.1. The diagonal bound in (18) and (21) give
$$
 \operatorname{Cov}_s(sS,F)\ge 6nd(1-Cr^{-1/40}),\qquad
 \operatorname{Var}_s F\le 12nd(1+Cr^{-1/40}).
$$
Cauchy proves (15). Equivalently the individual probes have a diagonal conditional Gram matrix with largest eigenvalue $\le(2+C\xi_{\max})p$. For any conditional Gram matrix $G$ and covariance vector $c$ the test with all linear combinations gives $c^\top G^+c$ with $G^+$ here the Moore–Penrose inverse. Null combinations have zero covariance. If $G\le\Lambda I$, $\Lambda>0$, the weaker $\|c\|^2/\Lambda$ follows. The displayed proof even uses the fixed all-ones combination. The $\lambda$ factors already contain the growing source magnitudes. There is no rescaling of $S$ by core volume.

**Conclusion of (1).** At each $s$ in the same reset law subtract
$E_{\mu_s}[\operatorname{Var}_{\mu_s}(S\mid\mathcal Z)]$
from $\operatorname{Var}_{\mu_s}S$ and apply (5). The former is at least (15) with the indicated factor $1/s^2$. The latter integrates by (14). Thus the remainder is bounded by
$$
 C(nd/a)\,[L^{-1}+\sqrt{e_r}+b^{-1}+b/L+b^{16}/r+
             b^{16}(1+\beta)/\sqrt r]\ \le\ C(nd/a) r^{-1/40}.              \tag{22}
$$
This is an estimate for the whole intervening binary energy in (4), including its conditional expectation over future histories under the appropriate $\mu_s$. At a fixed entry it covers any initial segment or stopped subrecord by domination by the exact exterior. It does not let the fixed entry in (14) vary with $s$. An expectation over the actual distribution of earlier histories under each $\mu_s$ can be bounded at empty entry by total variance when all these histories are also exterior observations.

## 7. P · What the scale buys and what it cannot buy

### 7.1 Uniform envelope when the entry may vary

A second bound is useful if a different past is worst at each tilt. Let $F(s)$ be the unconditional log partition with the same cut. Every fixed exterior posterior has
$$
 |F_U(s)-F(s)|\le w=C n\beta R^3
$$
at all real $s$. Indeed at radius $R$ the conditional integrals for two exteriors differ by at most the exponential of the crossing oscillation, with another such factor for the ordinary denominator. The cut is fixed by this exterior. Mix the resulting positive quantities to get the bound for any past or exterior-only selection. This proof counts faces only. It does not replace the signed response by an absolute sum over the core.

Let $\nu_0=3nd(1-C r^{-1/40})$ be a common positive floor coefficient in (15), reducing it by increasing $C$ on the slightly larger window $[a/2,3a]$ if needed. This enlargement follows by the same proof on a fixed finite multiple window with the same $h,b$. Put $G_U=F_U+\nu_0\log s$, $G=F+\nu_0\log s$. These functions are convex by (15). By (14) the variation of $G'$ on $[a/2,3a]$ is at most $C(nd/a) r^{-1/40}$, using derivatives there from secants on a still slightly larger fixed window. For $0<t\le a/4$, secants give the following common bound for the range of posterior means over **all** entries and endpoints at $s$:
$$
 \sup_U F_U'(s)-\inf_U F_U'(s)
 \le G'(s+t)-G'(s-t)+4w/t .
$$
Thus the integral over $[a,2a]$ of this deterministic envelope is at most
$C(tnd\,r^{-1/40}/a+aw/t)$. Taking $t=a\sqrt{w/(nd\,r^{-1/40})}$ is admissible eventually. By the variance bound for an interval,
$$
 \int_a^{2a}\sup_{\mathcal H,\mathcal V}
       \sqrt{\operatorname{Var}_{s,\mathcal H}(E_{s,\mathcal H}[S\mid\mathcal V])}\,ds
 \ \le\ C\sqrt{w\,nd\,r^{-1/40}} .                                        \tag{23}
$$
One can read the integral as an upper integral using the explicit majorant. The secants are taken for **fixed** kernels, then the pointwise envelope is used. Varying the sign changes $G$ and the head means, so (23) holds separately with common constants. An integral of a pointwise maximum over signs can use a finite union price. Equation (23) is a standard-deviation bound, not (1) with a supremum inside it.

### 7.2 Smaller tilts and quantitative limitations

At any $s$ the projected variance is at most $256V_0^2$. For a fixed entry the full signed energy integrates from zero to any endpoint at cost at most $32V_0$ by the derivative identity. There is also a uniform small-source bound for the **filled** source. Put $\theta=s\max_i |u_i|$ and suppose $\theta\le\beta/1536$. Each site has
$$
 |E_h|\le8D_A+4D_B+4D_C ,
$$
where $D_C$ is the charge of the translated magnetic plaquette. Across the cores each face has total coefficient at most 8. Use a box of free links around each core with a fixed extra padding, within the radius-$R$ balls, and let $Q$ sum the distinct charges entering this inequality. Every face is internal. Compare the ordinary conditional law at any complement with the torus law on those links. As above the cost is $\exp(Cn\beta L^3)$, uniformly in the complement. The `joint_moment` source statement gives
$$
 E_{\mu}\exp(\beta Q/48)\le\exp(Cnd+Cn\beta L^3).
$$
Here $\mu$ can mix these ordinary conditional laws at any permitted exterior data. Centering constants cancel. The extra exponent is bounded in absolute value by $\beta Q/192$. Jensen gives $E_\mu Q\le Cnd/\beta$, hence the new denominator without the centering is at least $\exp(-Cnd)$. It follows $E_{\mu_s}\exp(\beta Q/96)\le\exp(Cnd)$ and $E_{\mu_s}Q^2\le C(nd/\beta)^2$ by tail integration. Consequently
$$
 \operatorname{Var}_{\mu_s} E_{\mu_s}[S\mid\mathcal V]\le C(V_0/\beta)^2 .    \tag{24}
$$
This applies to every early history in its stated range. It does not use a volume-average inequality to bound the one special site $X$. At $s=0$ C76E8D (13) gives the stronger empty bound $C V_0^2\beta^{-5/2}$ for both tests, with the cut error (7). That result is in the ordinary norm over exteriors.

For $a$ fixed the average in (1) has price $O(nR^{4-1/40})$, while (2) costs $O(n^2 R^{8-1/16}\log^2 R)$. For a threshold $B$ the fraction of the window where the variance exceeds $B$ is bounded by $\min(1,Cnd\,r^{-1/40}/(a^2B))$ for a fixed held law. At the required outer-band constant it gives only 1. Even (23) grows at fixed $a$ as $O(n R^{7/2-1/80}\sqrt{\beta})$. The group test asks for all $s$, including the region between (24) and the large-source theorem, and for control of rare histories under the **ordinary** record. The leading cancellation falls short in absolute units. In the independent example $\sum_{i\le m}X_i+m^{1/4}Z$ with $Y=Z$ and unit variances the full, hidden and observed variances are $m+\sqrt m,m,\sqrt m$. That is a correct warning about the inference and gives no lower bound on this Wilson projection.

## 8. P and O · Early site records and an obstruction to a coupling shortcut

### 8.1 What an early read can see

There is an exact regime of zero signed energy, valid at empty entry for either source sign, any strength, and both the ordinary and cut laws. If the distinct unoriented links read so far form a forest, all readings so far are independent of **every gauge-invariant field statistic**, including $X,S$. Indeed apply independent Haar vertex gauges. On a forest one can integrate from the leaves or choose a root and make the transformed edge variables the independent Haar coordinates. Their law given the original field no longer depends on it. The gauge transformation preserves all the weights and cuts in this experiment. Repeated coordinates on the same link do not change this result. A deterministic prefix working only on those links has $M_i=M_0$ and all corresponding terms of (4) vanish. The same holds on an individual finite record of that shape under a rule based on previous observations, because its cylinder likelihood is the product for its realized reads. Conditioning on previously observed nonforest links changes the hypothesis. No particular length of forest prefix is presumed for the given cycle order.

At $s=0$ a more quantitative bound includes the first short cycles. For the graph of a given finite initial record choose a spanning forest. Let $m_c$ count the reads on nonforest links **with multiplicity**. Assume each fundamental cycle for these links has a specified plaquette filling of size $a_e$, meaning its based word is a product of $a_e$ conjugated elementary faces or inverses. Set $A_c=\sum_{\text{nonforest reads}} a_e$. For $T=X,S$ at this record,
$$
 |E_{P^+}[T\mid\text{record}]-P^+ T|
 \le C\, 3^{m_c} A_c^2 \, V_0\beta^{-9/4}
       +C V_0 P((G^+)^c).                                                  \tag{25}
$$
Here the last term can be absorbed in the first for $A_c\ge1$ at fixed tuple. For $m_c=0$ use exact zero.

To verify (25), first gauge-average the record likelihood at the field. In tree coordinates the transformed forest variables are independent Haar. Each transformed chord is a left and right unit multiple of its holonomy conjugated by a common independent Haar root variable in its component. This follows by solving the tree edge equations for vertex gauges. At fixed transformed tree variables the forest likelihood is a common positive factor. Replace all chord holonomies by 1 to obtain a constant integrated likelihood $\ell_0$ independent of the underlying field. For the true likelihood $\ell$, expand the product of chord factors in a straight segment from these identities to the holonomies in the quaternion unit ball. Each factor is affine, stays in $[1/4,3/4]$, and has slope bounded by one fourth of its chord error. The root average kills the imaginary part of the linear terms, leaving real changes of size $|1-q|^2/2$. The second derivative uses pairs of errors. Dividing by the uniform lower bound $(1/4)^{m_c}$ times the integrated forest factor, the discrepancy is at most $C3^{m_c}(\sum_{\rm reads\ off\ tree}|1-q_e|)^2$. That lower bound also applies to $E_{P^+}\ell$. The singleton charge moment, chord telescoping of the specified fillings and $P(G^+)\to1$ give
$\|(\ell-\ell_0)/(E_{P^+}\ell)\|_{2,P^+}\le C3^{m_c} A_c^2/\beta$.

Pair this centered likelihood with the exact exterior projection of $T-P^+T$. Its norm is at most $CV_0\beta^{-5/4}$ plus the exponentially small mean allowance by C76E8D §5 (9), (13), since $G^+$ is $\mathcal Z$-measurable and $|P^+T-PT|\le32V_0P((G^+)^c)$. All core sites are at least $R/2-O(1)$ from this observation field. This proves (25) by Cauchy. Only this site estimate uses the previous paper's rooted ordinary bound. The exact forest statement and §§4–7 do not depend on it. If all outcomes at a fixed prefix have the stated common geometry bounds, the square of the right side bounds the empty projected variance **through that prefix**, and hence its energy. At a positive tilt the forest argument still applies, but the singleton ordinary moment and the ordinary projection estimate in this proof cannot simply be reused. Even for one small cycle (25) still has a growing factor $V_0$. Its use ends well before the repeated full layer.

**First cycle with real bits.** The two-link shared-gauge diagnostic in the updated manual note is correct. With the uniform sign label $D_0$, the two noisy signs $X_1,X_2$ have product mean $D_0/16$ and zero individual means conditional on the label. Their likelihood is $(1+D_0 x_1x_2/16)/4$. This gives exactly $1/256$ projected variance. The periodic lattice here has no such two-link loop on distinct edges. There is an exact version for its simple cycles. At empty entry in the actual cut tilted law take a simple cycle of $k$ positive links used either way and keep one real-coordinate sign $2B_i-1$ per edge. If $F$ is the real part of the ordered quaternion around the cycle, for any gauge-invariant field test $T$ the projection on just these signs has variance
$$
 \frac{\gamma_k^2\operatorname{Cov}(T,F)^2}{1-\gamma_k^2(E F)^2},
 \qquad \gamma_k=2^{-k}4^{1-k}.
$$
Indeed every proper subset of edges is a forest. The complete product term in the bit likelihood survives gauge averaging with the displayed coefficient, by successive use of
$\int\operatorname{Re}(a g)\operatorname{Re}(g^{-1} b)\,dg=\operatorname{Re}(ab)/4$
from the four equal second moments of Haar. Reversal leaves each single real part unchanged. Only the product sign matters, with mean $\gamma_k EF$ and covariance with $T$ equal to $\gamma_k\operatorname{Cov}(T,F)$. For example a square tangential to a flat side at radius $2R$ uses four link bases on that first layer. All readings occur within its first full coordinate cycle. The formula gives a lower test for the larger unrestricted record. Earlier extra reads are ignored in this marginal test. A past pinning incident links can break the gauge average. For a stopped statistic one must still pay for availability.

**Full-coordinate refinement.** For fresh disjoint blocks of $m_j$ signs per coordinate and occurrence, the unprojected estimate $2\overline{(2B-1)}$ has conditional variance $(4-q_{j,a}^2)/m_j$. Hence its squared quaternion norm has expectation $1+15/m_j$. Unit inversion is implemented by conjugating the estimate. Multilinearity and independent blocks give unbiasedness of the product, including repeated links, and mean squared norm error $\prod_j(1+15/m_j)-1$. For its real part reveal one occurrence at a time with the true field held fixed. The linear coefficient vector for that occurrence has norm at most the norm of the estimated prefix, since the remaining true suffix is unit. Independence across coordinates makes its conditional variance at most $4/m_j$ times that squared norm. Summing the martingale variances telescopes to $W=(4/15)(\prod_j(1+15/m_j)-1)$. For a field test $T$ the resulting covariance numerator is unchanged, and the denominator in the projection lower bound is at most $\operatorname{Var} F+W$. With an observable completion event $A$ and the estimate set to zero on failure, its squared error about $F$ is at most $W+P(A^c)$ in expectation under the same held law, by coupling to the uninterrupted stream and $|F|\le1$. Cauchy subtracts at most $\sqrt{\operatorname{Var}T}\sqrt{W+P(A^c)}$ from the absolute covariance, floored at zero, and adds at most $\sqrt{W+P(A^c)}$ to the denominator's standard deviation. The denominators must be positive. This verifies the manual bound on a fixed channel. It assumes no independence **after** selection. Neither formula supplies the missing physical covariance.

### 8.2 Audit of the coupling proposal and a same-law test

Fix a held, cut and tilted law $\nu$ and the needed exterior $Z=\mathcal Z$. For iid $z,z'$ from its **actual** exterior marginal, use any measurable coupling $K_{z,z'}$ of the two corresponding conditional interiors. Then exactly
$$
 \operatorname{Var}_\nu E_\nu[S\mid Z]
 =\tfrac12 E_{z,z'}\left(\,E_{K_{z,z'}}[S-S']\,\right)^2
 \le\tfrac12 E_{z,z'}\left(\sum_j d_j K_{z,z'}(D_j)\right)^2.             \tag{26}
$$
The square is **inside** the outer expectation. The equality follows by expansion of an iid difference. The inequality uses $|s_j-s'_j|\le d_j1_{D_j}$ for the signed summands and loses any remaining cancellation. For each filled site use $d_j=32|u_i|$, for a central site $32d|u_i|$. Conditional Jensen transfers to the record where (5) applies. For $S$, a constant budget from this positive sum requires its $L^2$ weighted mean discrepancy probability, normalized by $\sum_jd_j$, to be $O(1/V_0)$. In one slot this is $O(R^{-5})$. The same price applies to a uniform central-site discrepancy test. This is a cost of the sufficient comparison.

There is a real obstruction to first coupling the **entire radius-$R$ interior** exactly, then sampling the two unmatched residuals independently. I give it because this is a natural way to try to use a collar minorization. For the two iid exteriors, under any coupling of their interior kernels the mean probability of full agreement at empty entry satisfies
$$
 E_{z,z'} K_{z,z'}\{\text{entire interiors agree}\}
 \le q^{-1/2}\exp\left[-c\,m\,\frac{\beta^2}{(1+\beta)^6}\right],
 \qquad m\ge c_0 nR^3,\quad q=P_s(G^+).                                  \tag{27}
$$
This holds for the growing sources with either sign and any $0\le s\le1$, and for the uncut law with $q=1$. The same proof works after holding any earlier observations that leave the selected pairs unread, with $q$ then the **conditional** retention under the uncut tilted law. This includes completed layers strictly outside radius $R+1$ and finite initial readings there. At the last layer one can omit any touched pairs and use the remaining count $m$. Equation (7) prices $q$ on ordinary histories. Other selections need their own retention price. The proof is by an affinity bound on the actual interacting measure.

**Pairs and conditional law.** At the negative 3-face of each radius-$R$ ball take parallel direction-0 links at bases with third spatial coordinate $-R,-R-1$ in the lifted slot chart, other coordinates identical in $[-\lfloor R/2\rfloor,\lfloor R/2\rfloor]$. Use every third value in the latter coordinates. Each pair consists of one interior and one exterior link. It shares exactly one $03$ face. No face joins distinct selected pairs, by spacing and the true inter-slot separation. All selected links miss every source. Start **before** the charge cut. Given all other links, the selected pairs are independent and each has density proportional to
$$
 \exp(A\cdot u+B\cdot v+2\beta u\cdot v),\qquad u,v\in S^3,\quad
 |A|,|B|\le10\beta .                                                       \tag{28}
$$
Use fixed orthogonal quaternion changes from the other two edges of the common face and the five remaining staples on each link. Held likelihoods on unselected links cancel. Dependence of a hard cut on these links is dealt with **after** the uncut comparison.

**One pair separated from every product.** A density proportional to $e^{a\cdot u}$ on $S^3$ has covariance $\succeq c(1+|a|)^{-2}I$. To see this, rotate $a$ to the first coordinate. The axial coordinate $t$ has density proportional to $\sqrt{1-t^2}e^{|a|t}$. For $|a|\ge1$, the variable $(1+|a|)(1-t)$ has probability bounded below on each of $[1/4,1/2]$ and $[1,3/2]$ by substitution and comparison with $\sqrt y e^{-y/2}$ in the denominator. This proves the axial lower bound and the transverse one by $E(1-t^2)/3$. For smaller $|a|$ compare directly to uniform Haar. Rotational symmetry kills cross terms.

The derivative of the one-link mean in the pole vector is that covariance matrix. Thus $m(v)=E[u\mid v]$ in (28) satisfies
$$
 (m(v)-m(v'))\cdot(v-v')\ge c\beta(1+\beta)^{-2}|v-v'|^2
$$
by integration on the segment, with pole length at most $12\beta$. By the same covariance floor for $v$ conditional on $u$, the trace of the cross covariance in (28) is at least $c\beta/(1+\beta)^4$ by iid differencing. A stronger power for this last estimate is available and needed for the exponent as displayed in (27). The transverse argument just given actually yields $E(1-t^2)/3\ge c/(1+|a|)$ by the first interval. Thus $\operatorname{tr}\operatorname{Cov}(v)\ge c/(1+\beta)$, giving the trace lower bound $c\beta/(1+\beta)^3$. For any product probability the trace of the cross covariance vanishes. Its change is at most six times total variation by bounding the dot product and the two marginal means. Hence the affinity $\int\sqrt{d\pi\,d\rho}$ of the pair law with any product is at most $\exp[-c\beta^2/(1+\beta)^6]$ by Cauchy applied to the sum and difference of the square roots.

**Tensorization and retention.** For one pair the integral operator with kernel the square root of the normalized density against the two Haar probabilities has norm equal to the supremum of those affinities. Indeed take absolute values of the two unit $L^2$ functions and square them to get marginal densities. Singular parts of product measures cannot improve the supremum. For the conditional product of $m$ pairs the norm is at most the product of their norms, by applying each operator in a distinct variable using Fubini. This bounds affinity even against a product **across the interior/exterior split** with arbitrary dependencies on each side. Disintegrate both measures on the remaining links. At fixed remaining links such a comparison law still factors across the split, and the marginal affinity is at most 1. The uncut whole-law affinity with any split product is therefore at most the exponential in (27). This argument also works with fixed earlier observations by disintegrating over the unfrozen coordinates. Multiplying the probability density by $1_{G^+}/q$ costs at most $q^{-1/2}$ in affinity, with no assumed post-cut independence of pairs.

Finally fix $z'$. The average over $z$ of the affinity between kernels $\nu_z,\nu_{z'}$ is exactly the affinity of the joint law with the product of its exterior marginal and $\nu_{z'}$. The probability of equality of any coupling is bounded by the common mass, at most that affinity. Average in $z'$ to prove (27). At $\beta\asymp\log R$ the exponential is at most $\exp(-c' nR^3/\log^4 R)$.

**Consequence and limitation.** The explicit maximal coupling by the minimum of the two normalized interior densities and independent draws on the residuals has the required conditional marginals. On the independent residual branch every tested head differs almost surely. Indeed each residual is absolutely continuous with respect to interior product Haar. Under Haar at any single site $A$ is uniform independent of the two magnetic values in the chain representation, and those two independent values have unequal imaginary parts almost surely. Its dot product in the head has no atoms. Thus on this coupling the right side of (26) with the indicated full widths and head-disagreement events is at least
$$
 \tfrac12(32V_0)^2
 \left(1-q^{-1/2}\exp[-c\,m\beta^2/(1+\beta)^6]\right)_+^2
$$
for either filled or central sum, by Jensen. Bounding all discrepancies by the event of any interior mismatch incurs this same obstruction even with optimal whole-interior matching. The argument is unchanged after further exterior deletions of high probability with the corresponding $q$. If an exterior event retains mass at least $\alpha$ **under the held tilted exterior marginal**, conditioning on this exterior selection costs another $\alpha^{-1/2}$ in (27). Ordinary rarity alone gives no such tilted guarantee.

This is a failure of a specific positive comparison at the physical scales. A coupling can leave the crossing links different and match the distant **core** well. The proof does not lower-bound the discrepancy of that strategy or the signed expectation in (26). Swapping a region in two raw Wilson replicas alters the crossing action and requires a correction to the marginals. The signed free-energy exchange and the mean-loss obstruction in [05D1FF §§4–5](SKYDIVE_WILSON_DYADIC_SIGNED_MOMENTS_AND_SWAP_COST_20261227_05D1FF.md#L115) do not supply a core-only coupling. A sufficient repair is to match only the relevant integrated core fields with the $L^2$ weighted discrepancy just specified, or to bound the **signed** conditional difference in (26) directly. I have no proof of either absolute-scale estimate from this collar.

## 9. Source and verification ledger

Lean paths below are under `LEAN/aperanton/Aperanton/` at the opening pin. These are inspected statements. The Wilson calculations, auxiliary observation protocol and Gram probes above are paper arguments.

| Source and lines | Exact use or limitation |
|---|---|
| `LatticeGaugeModel4D.lean` 334–342, 469–472, 499–503, 566–576, 604–611, 654 | Fundamental carrier, link bases, positive-link word and gauge, action sign, product Haar. |
| `IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean` 162–178, 456–464, 4696–4708 | `icnrCurvQuadCovDerivRem`, loop combination, electric-magnetic exponent 5. |
| `TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean` 329–335, 369–381, 714–757 and `OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean` 913–919, 1743–1758 | `wiredExponent`, `idcRawField_loopChannel`, late activation, subtraction and head normalization. |
| `TwoLoopRescaledSchedule4D.lean` 144–153, 246–264, 439–442 and `UVCompositeOperatorLocalization4D.lean` 369–374, 501–508, 522–527, 925–944, 2424–2444 | `twoLoopSpacing`, `twoLoopBetaSchedule`, `twoLoopTorusSide`, `ballLinkPred`, `ballCondExpect`, `annulusCondCentred`, `uvAnnulusRadius_bounds`. |
| `MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D.lean` 342–352, 367–375 and `SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean` 124–137, 476–482, 704–716, 766–794, 807–840 | `coreSum`, `coreOsc`, `coreBoxAt`, `boxTilt`, `jointExcessVar`. `JointExcessVarianceHyp` requires one retained field event, every radius, all growing signs and all interpolation values pointwise, the exponential oscillation integral and the ordinary exponential exception. `jointMomentClause_of_jointExcessVariance` uses this as sufficient input. |
| `MeanOfTheExcessVarianceIsMinusTheVarianceOfTheConditionalMeans4D.lean` 339–349 | `torusTiltMean_jointExcessVar` gives the negative torus-tilted covariance of the sum of conditional means with itself, with support and disjointness premises. A negative mean excess and a pointwise lower bound on excess are distinct. |
| `LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean` 61, 75–79, 109, 146–160, 440–444 | `joint_moment` controls the ordinary exponential of fundamental deficiency for the stated doubled-twice sides and $0\le\beta\le N_i$. It is used in (7), (24), (25), without assuming the tilted version. |
| `EndTheoremOfSU2WithEveryStateProvedOnTheTowerOfScalarLoopRows4D.lean` 1610–1615, 1644–1667 | `su2_complete_of_cold_schedule_on_scalar_loop_rows` still has cold schedule, tower and other premises including the all-label joint hypothesis. |

The prior root note C76E8D was checked at SHA-256 `814B583B1642BF25223AC88AC495673C86C725959A19F7ED7B5532B2070459F1`. The snapshot of `DOCS/SKYDIVE_POSTERIOR_ENERGY_REDUCTION_20261227.txt` through line 48 used here has SHA-256 `7C1AAC754EAFF1CC5485386FA9E6B29BEDEBDF5C6BE4169D469DFE82B43B971F`. Its lines 36, 38 and 40 are the innovation, ambiguity and mixture calculations. Lines 44, 46 and 48 give the coupling, gauge toy and readout refinements checked in §8. Later chat refinements are checked in §§3, 6 and 8. In-memory quaternion arithmetic with 512 samples tested both reflections, 1,024 signed chain identities and a deliberately reversed sign (all 1,024 rejected at tolerance $10^{-7}$). A separate triangular solve check used all square sides 3 through 18 and spacings 2 through the lesser of 9 and the side, with 16,328 face substitutions. Maximum absolute scalar or chord discrepancy across the positive checks was below $2\cdot10^{-14}$. These tests check formulas only. The eleven named Lean modules matched the pinned Git blobs in a read-only working-copy comparison while local HEAD was at `4347c43039`.

**Handoff.** For early $S$ the remaining absolute question is the variance of the conditional mean on the actual exterior. Equations (1) and (22) locate the leading integrated cancellation under the same held law and (2) controls each large tilt more weakly. To use an all-history budget, one still needs a uniform absolute improvement and the intermediate and small source regimes with ordinary failure costs. For $X$, (25) handles limited initial cycles. The accumulated response of all later cycles at the true distance, including the empty-to-complete-layer projection, is open. The first-layer fixed-height test in [604324 §2](SKYDIVE_WILSON_FIRST_LAYER_PROBES_20261227_604324.md) also needs its own supremum normalizer. The observed variance estimates do not compare it to the ball partition. The dyadic signed-moment target, all-label annulus estimate and continuum conclusion remain unproved here.
