# The mirror for the 192 Wilson paths and the signed cost of repeated readings

**III · 27 December 2026 · Follow-up to Fixed Thresholds and the Signed Wilson Readings**

## Results and scope

* For the original 192 paths, the one-step integrated potential fails the coordinate reflection identity in the proposed moving-mirror proof. The difference occurs at arbitrarily clean fields, at positive fixed sharpness ratio, with the true radial normalization, on the physical schedule. At ratio one the real quadratic gap per cell exceeds $0.011$ times the squared amplitude. A **diagonal** reflection made out of a translation and a coordinate swap suffices instead. I prove the resulting comparison under the exchange and slope assumptions, including a cost for the width of the gap between the copies.
* At a prescribed positive source corner, a fixed small-chord test fails with probability approaching one under the actual full tilt. This persists at every incoming annular history and even if an ordinary first blocked field is held. There are also configurations saturating every source site for which two or three of the 192-path row means vanish exactly. I distinguish that deterministic example from the probability result.
* For the signed test I prove a reduction at **unchanged exponential rate**, conditional in either direction on the test being compared. The retained part of each fresh nonforest block can be shortened from $\lceil\beta^2R^8\rceil$ to $O((1+\beta)^2 R^4\log^7 R)$ rounds. The omitted observations are still made. The proof controls the difference with a common signed covariance and two conditional log normalizers. See (93)–(95) for the precise two-sided statement. The joint count charged in the score is $O(nR^8\log^9 R)$ on the schedule. The separate outer-supremum version keeps the first layer intact.
* A common tilt of the **record score** gives an exact nonnegative integrated test for the remaining joint estimate. It uses the conditional mean of the entire continuation at each split, including uncharged splits. Neither its required bound nor the full level induction is proved here.

The later source update, including the scale issue and the conditional probability estimate, is treated in §10. In the saved predecessor, (78) is the moving-cut derivative and (71) is the integrated-weight comparison. I address both. The original capped sufficient test is (59) of Projected Wilson Comparisons, reduced to (79) in the predecessor. The principal new comparisons are (84)–(85), (87), (90), (95), (103)–(109) and (113).

### Source and conventions

I checked [III at 1ca667de](https://github.com/edwinboston1-svg/III/commit/1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743). The [imports](https://github.com/edwinboston1-svg/III/blob/1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743/LEAN/aperanton/Aperanton.lean) end at 2917. Relevant sources include 469, 471, 845, 1690, 2534, [2799](https://github.com/edwinboston1-svg/III/blob/1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743/LEAN/aperanton/Aperanton/LadderOfBlockStepsWithReflectionSymmetricAveragesJoinedToTheStapledLadder4D.lean), [2912](https://github.com/edwinboston1-svg/III/blob/1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743/LEAN/aperanton/Aperanton/AnEventWithRoughPlacesIsRareAsSoonAsTheSameEventWithoutOneIs4D.lean), 2914 and 2917. The [recursion note](https://github.com/edwinboston1-svg/III/blob/1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743/DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md) §§6, 11.3–11.8 and [four-point handoff](https://github.com/edwinboston1-svg/III/blob/1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743/STDLIB/build/aperanton/exothen2/unify/hand_20261210b/handoff_1227/c917.md) distinguish the hypotheses. For the annulus I use WQ916 §§1–4,7, 6C4C54 (19), JC862 §§2,7, LF274 §6 and SC581 §§1,4. The two-time corner change below is from JC862.

Haar measures are probabilities on unit quaternions. $D_p=|1-U(\partial p)|^2=2-\operatorname{ReTr}U(\partial p)$, once per base and increasing pair. The bare law is $P\propto e^{-\beta\sum D_p}$. At the original step define
$$
 A_e=\operatorname{avg}_{192}\Gamma,\quad
 h(A,V)=2(|A|-A\cdot V),\quad
 k_e(V|U)=e^{-b\beta h(A_e,V_e)}/z(b\beta|A_e|),\quad
 z(t)=\int e^{-t|1-g|^2}dg .
$$
This includes the factor $2$ in the unreduced exponent $2b\beta A_e\cdot V_e$. At $A=0$ the row is Haar. For a positive link start at the doubled base, walk the selected transverse bits in the order of a permutation of four axes, advance twice, and reverse the translated connector. The longitudinal bit is zero. Keep all $8\cdot24$ words, including repeats. The step above Wilson integrates the normalized rows against $P$. A posterior given $V$ divides by that integrated weight. Further normalized steps integrate out if unobserved.

Write $a_m=\ell/(2^mM_1)$, $R=\lfloor\delta/(16a_m)\rfloor$, $N=2^{1+K(m)+m}M_1$, $K(m)\ge m$. With the convergent two-loop remainder
$$
 \beta=c_1\log R+(51/121)c_1\log\log R+O_\delta(1).
$$
Eventually $4\mid N,\ \beta\le N,\ N>8R+8$. A ladder of $2^J\asymp R$ has smallest side $\gtrsim_\delta R$. All fixed constants and boxes below are chosen before this limit. A constant independent of $R$ can still be too large for a particular prescribed free region.

## 1. Audit of the local transport and of the comparison to the physical level

Use block tree frames, with increasing paths from each doubled corner, fixing 15 internal links and leaving 49 columns in each cell. Write $D$ for oriented linear curl, $B$ for the linear path mean, $P_\times$ for lifting a coarse link to the eight odd crossings, and $J_\times$ for lifting a coarse face to the four faces with both active bits odd. For coarse coboundaries $d,d_2$, one has $BP_\times=I$ and $DP_\times=J_\times d$. Internal connectors cancel on the lift, and the two crossing links on a face with only one active odd bit cancel. The unweighted fine and coarse sums here count cells, with no volume-factor normalization.

I replayed the integer calculation and separately traced 768 directed words and 96 faces. The absolute incidence bounds per row and column are $(4,6)$ for $D$ and $(5,5)$ for $B$. The inverse sign on the second-cell connector is included. The nine cases use permutations to put the plane in 01 and order the two active and two passive bits. Each test may use its own tree frame, since the quantities being bounded are chord lengths and invariant derivative norms. **No coordinate inversion is used in the reduction.** For a face $p$, put
$$
 e=(D^*D+B^*B)l-D^*\delta_p,\quad
 K=J_\times^*(\delta_p-Dl)+d_2^*\chi .
$$
The exact replay bounds $\|l\|_1\le18$, $\|\chi\|_1\le2$, $\|e\|_1\le1/2500$, $\|K\|_1\le.435$. The largest corrected and residual numerators are $3806496370455$ over $2^{43}$ and $1836558292483$ over $576\cdot2^{43}$. Padding the radius-ten proposal by two cells accommodates the two shifts. Each outer positive slice of the corrective triple array vanishes in its crop. The signed-integer bound $576((24+25)18+4)2^{43}<2^{63}$ follows from the column sums and the prior norm check. Only the proposal uses floating point. For $f=Dz+J_\times g$, $E=D^*f+B^*Bz$ the identities are
$$
 f_p=K\cdot g+l\cdot E-e\cdot z-\chi\cdot d_2g,\qquad
 Bz=P_\times^*E-(DP_\times)^* f . \tag{80}
$$
In particular the coarse coboundary must be paid for a nonlinear field.

**Remainder audit.** Let the fine chords and $\sqrt h/32$ be at most $M$ on the radius-24 patch, $r\le M\le10^{-13}$, with coarse chords $\le2r$. A tree internal edge differs from identity by at most $3M$ by adjacent interchanges. A crossing differs from its increasing-mask word by at most $3M$ and every word differs from the straight one by at most $6M$. Thus $1-|A|\le18M^2$ by the scalar product with the straight word. With $\sqrt h=\sqrt{|A|}|A^\circ-V|$, the crossing differs from $V$ by at most $15M+18M^2+2\sqrt h\le80M$. The coarse increasing tree on radius 20 costs at most $3\cdot40\cdot2r$ in chord per link. In those frames all needed factors are within $s_0=400M$ of one.

Use $z=\operatorname{Im}U-P_\times\operatorname{Im}V$, $g=\operatorname{Im}V(\partial\cdot)$. For an $m$-letter word the error from one plus its signed imaginary sum is at most $m^2s_0^2/2$ by telescoping and the scalar deficit identity. Unit derivative insertion costs at most $ms_0$ in error per occurrence. The errors of fine and lifted coarse face expansions therefore cost $16s_0^2$ together and $|d_2g|\le48s_0^2$ by $d_2d=0$. For rows, $A-V$ costs $(32+1)s_0^2$, projection to $A^\circ$ costs $18M^2$, and the square-root prefactor costs at most $36M^2$. For the half-gradient $G_b$ of $T_b=\sum D_p+b\sum h$, the half-row derivative is $(A^\circ-V)\cdot\partial A$ at $b=1$. Per incidence the errors are at most $32s_0^2$ on a face and $(34+10\cdot8)s_0^2$ on a row. Thus
$$
 \big||1-U_p|-|f_p|\big|,\quad \big|\sqrt h-|Bz|\big|,\quad
 |d_2g|,\quad |G_1-E|\le10^9 M^2
$$
since $(6\cdot32+5\cdot114)400^2<10^9$. The extra $|b-1|\le10^{-6}$ costs $5\cdot64\cdot10^{-6} M<M/1000$. With $|G_b|\le r/1000$, (80) gives at most
$.870+.032+.036+.010=.948$ times $M$ for a chord and $(24+.016+.010)M/32$ for the scaled row. Both are below $.96M$. This checks the local calculation at the stated sharpness and on the stated small patch only.

**The collar and the unpaid term.** In the predecessor set $d_*=10^{-14}r^2$, $H=24(\lceil100\log(1/r)\rceil+2)$, $L_*=H+6\cdot10^{15}$, $0<r\le10^{-48}$. The required free cell radius is $L_*+4$ with the stated retained margin of ten. Replacing the inside by the crossing lift and returning to the original frames costs a belt factor at most $5^4(96\cdot32+4\cdot65)80^2<10^{12}$. Centering at the violating cell, the additive error through $10^{15}$ shells is bounded **per step** by $[1000(12\cdot10^{15}+13)^4+10^{-14}]r^2<3\cdot10^{-29}$. Without a saving $d_*$, starting from $10^{-26}$ the lower bound grows by $1+1/(2\cdot10^{12})$ each step. Grouping in 500 batches contradicts the upper bound $401(12\cdot10^{15}+1)^4$. The small-patch gradient alternative turns by $r/10^6$ and saves at least $(2/10^9-500/10^{12})r^2>d_*$. These checks justify the entry and descent margins with the fixed collar. It cannot be replaced by a shorter prescribed collar without a new estimate.

For the actual integrated incoming density $W$ write $\Lambda=\log W+\beta\sum D_p$. The work in the previous (71) is
$$
 C(U,U')=\beta(T_b(U)-T_b(U'))+\Lambda(U')-\Lambda(U).
$$
Let $\mathcal D$ mean that over the specified local moves its maximum is below $\beta d_*/2$. For the ordinary tower at this step, $Q$ is normalized with every reading factor and the specified held complement. For a designated raw failure $F$,
$$
 Q(F)\le Q(F\cap\mathcal D)+\exp\{C_r\log(2+\beta)-\beta d_*/2\}. \tag{81}
$$
Indeed lower bound the conditional denominator at each better configuration by a product of angular balls of radius $(1+\beta)^{-1}$. The producing mixture has log gradient bounded by twice the producing sharpness per link and the reading by $4b\beta$ per weighted incidence. The radial factors cost $O_r(\log(2+\beta))$ since $c(1+t)^{-3/2}\le z(t)\le1$. The ball comparison is pointwise before integrating the numerator. For bare Wilson $\Lambda$ is constant. At other levels its derivative is the signed sum of the conditional producing prediction times twice its sharpness and the reference Wilson gradient times $\beta$. The latter cancels the reference action in $C$. The local calculation on its own gives no bound on that sum.

## 2. A reflection obstruction for the actual one-step law

Here is a test of the symmetry needed **before** using the class at physical depth. First take the unmodified 192-path step, fixed $b>0$, coarse side divisible by four. In one imaginary quaternion direction use
$$
 v_\pm(x,\mu)=1_{\mu=1}\cos\!\left(\tfrac\pi2(\pm x_0+x_1)\right),\qquad
 V_\pm=\exp(\tau\,\mathbf i v_\pm).
$$
Reflection of coordinate 0 exchanges the fields. The only nonidentity links point in direction 1, so there is no shift of their bases from reversing a 0-link. Every chord is at most $2\tau$.

### 2.1 Exact quadratic coefficients

On a character with coarse phases $(\pm i,i,1,1)$ use the matrices $D,B$ above with the shifts replaced by these phases. For input $e_1$ minimize
$$
  |Dz|^2+b|Bz-e_1|^2 .
$$
The two minima computed from the integer paths are
$$
 h_+(b)=\frac{205632b}{83603b+411264},\qquad
 h_-(b)=\frac{b(15708b+91392)}{4439b^2+57535b+182784}.
$$
Here are the certificate equations. On the 49 free columns solve at one for four right sides, $(D^*D+B^*B)Z=B^*$, inserting zeros in tree rows. Put $H_1=I-BZ$. Verify $D^*DZ=B^*H_1$ on **all** 64 columns and $Z^*D^*DZ+H_1^*H_1=H_1$. Thus $0\le H_1\le I$ by the minimum property and the zero competitor. For $v'=[bI+(1-b)H_1]^{-1}b e_1$, $Zv'$ solves the normal equations at $b$ since $b(e_1-BZv')=H_1v'$. The inverse exists by the preceding bounds. The minimum is $e_1^*H_1v'$. VerifyMirror.py does these operations over Gaussian rationals and rational functions, with an incorrect-sign control. In particular
$$
 h_--h_+=\frac{1428 b^2(280417b+1589456)}
 {(83603b+411264)(4439b^2+57535b+182784)}>0. \tag{82}
$$
The real cosine gives a factor $1/2$ since the character squared has mean zero. At one the real gap is $222514887/20187109531>11/1000$. The discrepancy between these two characters is not a use of the nine-case bound outside its hypotheses.

### 2.2 Uniform nonlinear passage

Let $m$ be the number of coarse cells in the periodic calculation. Uniformly in that number,
$$
 \min_U T_b(U,V_\pm)=m\left(\tfrac12 h_\pm(b)\tau^2+O_b(\tau^3)\right). \tag{83}
$$
For the upper bound exponentiate the bounded real minimizing profile $\tau u$ from §2.1. Its entries are bounded independently of the torus by the finite symbol. Taylor expansion of each finite word suffices near identity. For the lower bound it suffices to consider $T_b\le C_bm\tau^2$ by this competitor. In the block tree gauges, fixing corner frames, one has
$$
 \sum_e|U_e-1|^2\le C_b(T_b+m\tau^2).
$$
Indeed the swap argument of §1 uses the maximum face chord on a bounded neighborhood. If that maximum is $\ge1/10$, the bound for an individual link follows from $|U-1|\le2$ with a fixed constant. Otherwise $|A|\ge1-18/100$ and the crossing is within $C(\max|1-U_p|+\sqrt h)$ of $V$. Sum using bounded overlap.

Take a residual array $r(U)$ with components $U_p-1$ and $\sqrt b\sqrt{|A|}(A^\circ-V)$, zero for the row at $A=0$. Its squared norm is $T_b$. For $y=\operatorname{Im}U$, in the three imaginary coordinates write
$$
 r(U)=(Dy,\sqrt b(By-\tau\mathbf i v_\pm))+\epsilon,\qquad
 \sum|\epsilon|\le C_b m\tau^2 .
$$
The local error is bounded by a constant times the sum of squared input distances and $\tau^2$. This follows by bounded second derivatives on a fixed neighborhood and boundedness off it where at least one squared input distance is bounded below. The same estimate holds with a repair **on the fine input** satisfying 2917's drawn_eq_of_far at fixed positive ask threshold and fixed radius. For a row altered by that repair, charge its bounded error to one original face above half the ask threshold within the enlarged neighborhood. Each such face is charged boundedly many times. The constants then also depend on these repair parameters. The upper competitor and its small neighborhood are below half the ask threshold for sufficiently small $\tau$ and large $\beta$.

Let $r_*$ be the linear residual of the real minimizing profile scaled by $\tau$. It is bounded by $C_b\tau$ in maximum norm. The unrestricted normal equations give $\langle r_*,r(U)\rangle=\|r_*\|^2+\langle r_*,\epsilon\rangle$. Hence
$$
 \|r(U)\|^2\ge 2\langle r_*,r(U)\rangle-\|r_*\|^2
 \ge\|r_*\|^2-C_bm\tau^3 .
$$
This dual estimate allows isolated large errors. A uniform Taylor hypothesis on a typical Wilson field would be unjustified.

### 2.3 Normalization and locality

Write $F(V)$ for the negative log of the one-step marginal, up to a constant independent of $V$. In the unmodified case, upper bound the integral by the minimum energy exponential times $\exp(C_b m\log(2+\beta))$ from the radial factors. Lower bound it on product balls of radius $(1+\beta)^{-1}$ at the upper competitor, of mass $\exp(-O(m\log(2+\beta)))$. The bounded per-link Lipschitz constant of $T_b$ suffices. In a repaired mixture the lower estimate still applies on these balls and the upper estimate is uniform over supported draws whose probabilities sum to one. Therefore
$$
 \frac{F(V_-)-F(V_+)}{\beta m}
 =\tfrac12(h_--h_+)\tau^2+O_b(\tau^3+\log(2+\beta)/\beta). \tag{84}
$$
Choose $\tau>0$ sufficiently small, below half any specified positive clean cutoff, and then take the actual schedule sufficiently late. The sign is strict, with lower bound $(h_--h_+)\tau^2/4$ by choosing each error below one eighth of the coefficient difference times $\tau^2$. This holds for every fixed $b>0$, also uniformly on compact positive intervals by continuity of the finite inverses. A free normalized tower of any height has this same first marginal. This does not compute the last marginal of that tower.

For the ordinary step there is a compact version. Use a cube of side $L$ divisible by four, assigning the cosine on its 1-links by base and identity elsewhere. Use as second cube and profile the exact reflected assignment. The two cubes may coincide by centering the reflection between sites, a site reflection composed with a translation. The reflected cosine then has a constant phase shift, immaterial to (83). Freeze the fine exterior of these cells. Terms touching the seam differ from periodic terms by at most $C_b(\beta+1)L^3$ in log since both the true and wrapped interactions have bounded range and $|\log k|\le4b\beta$. The interior Haar product is identical. Exterior-only terms are common between the two assignments. Thus (84) holds for their log ratio with a further $O_b(1/L)$, pointwise before integrating the held complement. One may take $L\asymp R$ in a source-free and unobserved subbox strictly between the support of the source and radius $R$, or take $L$ sufficiently large fixed. The same comparison holds with arbitrary nonnegative exterior evidence of positive normalizer missing those fine variables, including all original annular bits, the cut and both simultaneous tilts when so located. This is a comparison of the conditional weight of the retained assignments, not permission to condition a noisy prediction on a new field.

The coordinate reflection identity at share zero of 2799 is unaffected. That root averages over the reflections at zero. At share one it gives translations, gauge changes and on cubes permutations. Equation (84) rules out assigning the extra coordinate reflection at share one, even within the clean class of §11.3. It does not refute the desired roughness inequality.

## 3. A replacement for the moving coordinate mirror

Let $\mathcal H=F-\kappa S_{\min}$ where $S_{\min}$ is the reference least chain energy in §11.3 of the recursion note, distinct from the signed source below. The following comparison needs only these assumptions.

1. $\mathcal H$ is invariant under gauge, translations and the interchange of two equal axes. The unmodified cube tower has these symmetries by mapping every path and Haar variable, including all radial integrals, under those operations. The reference minimum inherits them by bijection on competitors. A prescribed repair rule must separately respect the needed symmetry. An ordering used to choose representatives cannot simply be presumed invariant.
2. On fields clean at $9s$ the change along one link is bounded by $\kappa\eta$ times angular path length while remaining in that class. A derivative bound as in (c) suffices by the mean-value theorem.
3. For the two copies at separation at least $w$ below,
$|\mathcal H(Y Y^*)-\mathcal H(Y)-\mathcal H(Y^*)+\mathcal H(1)|\le E_{\rm ex}$.
For example use both exchange bounds for $F$ and $\kappa S_{\min}$, adding their prices. One may instead compare $F$ to the energy of the **doubled** configuration before assuming an exchange for $S_{\min}$.

Suppose $Y$ is $s$-clean and identity off a box of side $l\ge1$ by link base. Center the box by translation. Work on its infinite-cover copy extended by identity, embedding the resulting compact fields in the original torus of side at least $100(l+w+4)$ on each axis. Put $n(x)=x_0-x_1$ and
$$
 \sigma_t x=(x_1+t,x_0-t,x_2,x_3),\qquad
 p_t x=\begin{cases}x&n(x)\le t,\\\sigma_t x& n(x)>t.\end{cases}
$$
Pull back by the vertex map $p_t$ to get $Y_t$. Adjacent vertices map to adjacent vertices, including the seam. For a 01-square based at $n=t$, both intermediate vertices map to $x+\hat1$ and the folded path backtracks. Every other square lies on one closed side or has a passive axis with its edges mapped by the same side rule. Its chord is unchanged from an original square. Thus $Y_t$ is $s$-clean. The independent free-word check in AuditFold.py reduces the 36 folded boundaries and 24 connector loops covering all relative positions to areas at most one and two respectively.

Move $t$ in unit steps from $-2(l+w+4)$ to $2(l+w+4)$. At first the pullback is trivial. At the end it consists of $Y$ and a disjoint copy $Y^*$ by the translated axis swap. Their sup separation is at least $w$ even with endpoint margins. For each vertex use the connector from $p_t x$ to $p_{t+1}x$, empty on $n\le t$, and $+\hat0,-\hat1$ elsewhere. The latter works also at $n=t+1$. Gauge by these transports so the compared path on a link is the old edge with these end connectors, traversing the start connector backwards. On the moving side the connector sweeps at most two plaquettes by commuting the edge through the two steps. Across the crease a positive 0-edge starts at $n=t$. Its old path followed by the connector is $+\hat1,+\hat0,-\hat1$ instead of $+\hat0$. A positive 1-edge starting at $n=t+1$ has old step $+\hat0$ and the reversed start connector cancels to give $+\hat1$. This proves distance at most $2s$ on every link.

Only $O((l+4)^4)$ links per step can change, independently of $t$. They lie in the original or a translated swapped box enlarged by three for the connectors, so the construction on the cover extends by identity across the torus seam. Move them along short geodesics one at a time. Each angular length is at most $\pi s$ and every intermediate chord from its starting link is at most $2s$. Each affected plaquette stays below or at $s+4(2s)=9s$. Consequently
$$
 |\mathcal H(Y)-\mathcal H(1)|
 \le \tfrac12\{C\kappa\eta s(l+4)^4(l+w+4)+E_{\rm ex}\}. \tag{85}
$$
Indeed the telescoping sum bounds the change at $Y Y^*$, then use exchange and $\mathcal H(Y^*)=\mathcal H(Y)$. The term with $w$ matters if $w\gg l$. Even with flat space between the copies, one of them is still moving. With $l$ chosen at least $w$ this has the claimed order $O(\kappa\eta s(l+4)^5)$.

For a required energy slack $\kappa\varepsilon/2$ in a comparison of two fields via cutoffs, add the bound (85) twice and the prices for changing the two exteriors. For example it suffices to spend $\kappa\varepsilon/8$ on each (85) and $\kappa\varepsilon/4$ on the exterior comparisons together. With an exchange price $C\kappa^p(l+4)^8e^{-cw}$ choose $cw\ge(p-1)\log\kappa+8\log(l+4)+\log(8C/\varepsilon)$ for that term. The slope term still needs $\eta\lesssim\varepsilon/[s(l+4)^4(l+w+4)]$. If $w\asymp\log\kappa$ is used this is not a conclusion from a fixed slope tolerance. The increasing width and uniform constants in §11.8 remain a real issue. This argument repairs the use of symmetry alone.

## 4. What is clean under the actual laws

### 4.1 The prescribed tilt

Use $h=(1,k,l)=112,123$ with
$$
 E_h=8\operatorname{Im}U_{01}(x)\cdot\operatorname{Im}
 \big(U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)\big),\qquad
 \psi_h=E_h-P E_h(0).
$$
Place $n$ heads at $a_m d_\infty(z_i,z_j)\ge\delta/3$. Write
$$
 Y_i=z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4,\quad d=|Y_i|,\quad
 \sigma_i=32R/c_{h_i},\quad u_i=\epsilon_i\sigma_i,\qquad
 S=\sum_i u_i\sum_{x\in Y_i}\psi_{h_i}(x),\quad
 X=d\sum_i u_i\psi_{h_i}(z_i).
$$
All signs $\epsilon_i=\pm1$ use identical placements and the same observations. Centering always uses $P$. Ordinary and tilted posterior laws start at $P^o=P$ or the one-origin Wilson exterior kernel $Q_{*,W}$ on the radius $2R+1$ ball. The tilt is $e^{tS}$, $0\le t\le1$, with the actual partition at each history. Write $P^o_{t,h}$ or $\nu_{t,h}$ for these normalized posteriors as specified in §5. The use of $h$ for a history is separate from a head label. Exterior likelihoods, the annular cut and exterior pins miss the following core links. The ordinary bit experiment does not itself contain blocked fields. When also holding the first ordinary retained field in this section, I state the additional comparison explicitly.

**Simultaneous maxima and wire means.** Write $x$ relative to a source corner, use the cyclic subgroup generated by $\mathbf i$, and for this box set
$$
 U_0=1,\quad U_1(x)=\mathbf i^{x_0\bmod2},\quad
 U_l(x)=\mathbf i^{-\epsilon(-1)^{x_0}x_k},
$$
with other links one. Use all bases in the core plus its one-step positive wall. The construction is disjoint across boxes. Commutativity gives $A=U_{01}=(-1)^{x_0}\mathbf i$, $B=U_{kl}=-\epsilon A$, and $C=-B$ in the transported frame. Thus $\epsilon E_h=16$ at **all** core sites. At doubled bases of this parity pattern the 192 words in direction 1 split as 96 each of $+1,-1$. The straight part contributes $(-1)^{\xi_0}$ and for $k=1$ the connector across a displacement of two in direction 1 contributes $(-1)^{\xi_l}$. For direction $l$ the straight part contributes $(-1)^{\xi_k}$ and connectors cancel. For $k=2$ direction 2 sees the connector factor $(-1)^{\xi_l}$. The other rows have all words one. The split persists with an offset of the origin by parity, with possible common sign. VerifyMirror.py checks the source residues and the aligned rows. On these saturated configurations the indicated means are zero and their rows perfectly Haar. Normalizing the mean by its length there would be undefined. This is an existence calculation. It does not assert concentration of the Gibbs law on this particular pattern.

**Pressure.** At any allowed exterior record, let $S_{\max}=\sum_i \sigma_i d(16-\epsilon_i P E_{h_i}(0))$. For the full set of source boxes the corresponding uncut or annular-cut partition satisfies
$$
  t S_{\max}-C_c n R^4(1+\beta+\log R)
   \le \log P^o_{0,h}e^{tS}\le t S_{\max}. \tag{86}
$$
For one box use just its term. To prove the lower bound freeze the complement of the displayed construction. The Wilson log oscillation is at most $24\beta$ per varied link. Cap all those links within $1/R$ of the construction, costing at most $3\log R+\log(1/b_H)$ each for $b_H=8/(3\pi^3)$, by the sphere volume formula. Word lengths $4,4,6$ give head loss at most $8(2\cdot4+4+6)/R=144/R$. Compare this cap integral to the full conditional denominator. The exterior factors cancel. If also holding a first retained $V$ with bounded $b$, each varied link costs additionally at most $40b\beta$ by the five weighted occurrences and the log derivative of both parts of the normalized row in the predecessor’s (61). The same estimate holds with this enlarged constant, even for flat $V$. Holding further layers above this fixed first one introduces only constant factors. With $t>0$ fixed, (86) gives
$$
 P^o_{t,h}\{S_{\max}-S\ge x\}\le
 \exp(C_c nR^4(1+\beta+\log R)-t x)
$$
by bounding the tilted numerator. This forbids a positive density of small electric chords in the tilted core except with exponentially small probability on the $R^5$ scale. It does not isolate any specified site.

**Prescribed site, with retained evidence.** At $x_j=z+j\hat0$ free just $U_1(x_j),U_l(x_j)$ for $j=0,1$. A negative displacement in the relevant spatial direction or in time goes outside the positive source box. Hence only the two head terms at $x_0,x_1$ vary. Given the complement solve for $U_1$ in descending time via $A_j=U_{01}(x_j)$ and then for $U_l$ via $B_j=U_{kl}(x_j)$. This is triangular probability Haar, also when $k=1$. In the new coordinates the signed two-term maximum is $16+8(1+|\operatorname{Im}B_2|)$. To attain it choose the unit imaginary $B_1$ opposite the transported vector at 2, $B_0$ opposite the transported $B_1$ and the two electric vectors optimally with sign. The drop dominates $16-\epsilon E_h(z)$. Cap the four new coordinates within $R^{-1}$ of those choices. Each term loses at most $32/R$. With $b=0$ denoting no retained reading in the following bound only, obtain
$$
 \Pr_{t,h}\{|1-U_{01}(z)|\le r\}
 \le b_H^{-4} R^{12}
 \exp\{(96+160 b)\beta+64t\sigma/R-16t\sigma(1-r)\},\quad 0<r<1 . \tag{87}
$$
The direct row price follows from the same log ratio as (86), for any held first field. All terms constant on the four variables cancel in the conditional normalizer. The inequality persists after mixing, including a draw of unobserved deeper levels. No posterior likelihood was discarded. For a repaired first step with fixed local range one would need a bound on the change of its mixture. The $160b\beta$ assertion here uses the original row.

For fixed $t>0$, the right side is $\exp[-512t(1-r)R/c_h+O_{b,c}(\log R)]$. Thus an attempt to use the **same** near-clean fine-field premise in the tilted source region fails even with the retained field exactly flat. The rough probability approaches one at each sign's own physical tilt. In particular this defeats a tilted analogue of a small $hq$ at that site if such an analogue is added as a requirement. Root 2912 itself is an implication for its supplied weight. The ordinary induction makes no such assertion about the physical tilt. Neither (86) nor (87) lower bounds a **difference between noisy endpoint predictions**. The extensive tilted pressure cancels in their ratios.

### 4.2 Bare law, large collars and actual noisy records

At one fixed raw face the global ordinary estimate from 1690 is $P(D_p\ge r^2)\le\exp(C_*/6-\beta r^2/48)$ with $C_*=8+6\log50$. For any fixed finite list this goes to zero. This upper bound is not uniform over interior pins or every incoming history. In particular a simultaneous all-clean annulus is a much stronger requirement.

For a free link with conditional log Lipschitz constant $L\beta$ in chord, map the closing ball of radius $r$ by a left turn of angle $4r$, $0<r\le1/8$. The image misses the ball and Haar is unchanged. The failure probability is at least $\frac12 e^{-4L\beta r}$. Use $L=12$ for bare Wilson or $12+20b$ with a held ordinary first field, in a source-free region with no direct measurements on that link. A fresh retained layer given its input has $L=2b$ per link, and adding the ordinary next reading costs at most $20b_{\rm next}$. In an integrated ordinary posterior, the producing bound persists by mixing. The result holds with arbitrary other values. For a family of $m$ link-disjoint tests, conditioning each time on all but its selected edge gives
$$
 \Pr(\text{all clean})\le \exp[-(m/2)e^{-4L\beta r}]. \tag{88}
$$
The conditions exclude a hard cut depending on the chosen edges, unless it is transferred by a separate estimate. For $m\asymp R^p$ this tends to zero if $4Lc_1r<p$, with exponent of order $R^{p-4Lc_1r}(\log R)^{-(51/121)4Lc_1r}$. A fixed collar around one place, an annulus of $R^4$ tests, and the $O(\log R)$ ancestors of a fixed place have different costs. The deterministic counterexample of §2 needs no assertion that its exact retained field is typical.

There is a record-level version directly on any of the early short squares of §6 below. At completion of its four early blocks use twice the empirical coordinate means, projected to the sphere. A projected link error above $a$ has probability at most $8e^{-s a^2/128}$ for $s$ rounds, uniformly in the true field, by Hoeffding and radial projection. Under the bare law take a true chord at least $2r$ by the preceding lower bound with radius $2r$ for $r\le1/16$. With errors $\le r/16$ on the four links the estimated chord is at least $7r/4$. Thus the record event of estimated chord $\ge3r/2$ has ordinary mass at least $\frac12 e^{-96\beta r}-32e^{-s r^2/32768}$. Its intersection with true chord below $r$ costs at most that last error term. By Markov, except on at most twice that error mass, the posterior chance of failure on these records is at least $1/2$. This is a statement about actual completed prefixes. It survives any allowed ordinary deletion and the cut transfer of §5. Even on the good record event one cannot require every revealed small face to have small posterior failure probability. It gives no forced sign to the projected response.

## 5. Audit of the boundary density in (78)

Let the exact bit likelihood be $L_h=\prod_{(e,a,y)\in h}(1+yU_{e,a}/2)/2$. Throughout use
$$
 \nu_{t,h}(f)=\frac{P^o[L_h e^{tS}f]}{P^o[L_h e^{tS}]},\quad
 Z_t(h)=\frac{P^o[L_h e^{tS}]}{P^o L_h},\quad m(h)=\nu_{0,h} X .
$$
A conditional log increment is $\log Z_t(h')-\log Z_t(h)$, even when earlier increments have been omitted in a score. For a start restricted to $G^+$ the shift of $\log Z_t(h)$ is $\log\nu_{t,h}(G^+)-\log\nu_{0,h}(G^+)$. Subtract the corresponding shift at the initial history when normalizing a likelihood ratio. The ordinary sampling density on records changes by $\nu_{0,h}(G^+)/P^o(G^+)$. If an auxiliary exact outer layer is used in the event, condition on that too for the sampling density alone.

Take $k=\lfloor R/8\rfloor,\ v=6k^4$, and all translates of the cube $\{0,\ldots,k\}^4$ contained in the base annuli $R+1$ through $2R-1$. Each charge $D_C$ counts all six faces based in its smaller $k^4$ cube. Put $T=48(C_*/6+4)v/\beta$, with lower and upper cuts at $T,2T$. Root 1690 gives each ordinary lower failure at most $e^{-4v}$. Fix the external links of any test cube. Comparing two such exteriors costs
$$
 a_c=48\beta[(k+3)^4-(k-1)^4]=o(v)
$$
in log of the normalized conditional density. There are at most six crossing faces per base in this shell, with oscillation $4\beta$ each and a doubling for normalization. All inside bit likelihoods agree at the same history, and the source misses the cube. Mix the outside laws. Stopping the ordinary posterior expected number of lower failures on crossing $e^{-v-a_c}$ leaves failure probability at most $n(4R+1)^4e^{-3v+a_c}$. Off this ordinary event of failure, the sum of lower failure probabilities is at most $e^{-v}$ at every visited prefix for every sign, $0\le t\le1$, and every outer $W$ for the same local records. Fixing the auxiliary layer of radius $2R+1$ for event selection is also allowed. No conditioning on a future cut is used in this stopping proof.

### Pointwise density, including trial motion

Fix $m_0=O(1)$ trial shell links at $z$, disjoint from the source and site, and denote the uncut normalized remaining law by $\nu_z$ at one of these histories and tilts. Its log derivative in any one unit trial rotation, before normalization and dropping the constant direct factors, has magnitude $\le12\beta$. Across two pin choices the remaining densities compare by $e^{48m_0\beta}$. A charge changes by at most $24m_0$. Thus at $z$ the failure of the upper cut costs at most $e^{48m_0\beta-v}$ on the common event.

Here is a pointwise proof at the boundary. A probability bound on a single interval would not suffice. At any active cube choose two unpinned outgoing links $x,y$ at one interior base, different directions. They share a single action face. Given the rest,
$$
 D_C=c-2(x\cdot O y+a\cdot x+b\cdot y),\quad O\ \text{orthogonal}.
$$
The normalized conditional pair density $p(x,y)$ against Haar is continuous and bounded by $C(1+\beta+s_f)^3$, where $s_f=\lceil\beta^2 R^{12}\rceil$ per coordinate. Indeed the second derivative of its log along any product geodesic of unit speed has magnitude at most $C(1+\beta+s_f)$ by the finitely many Wilson incidences and bit denominators bounded below by $1/4$. At the maximum the first derivative vanishes. Integrate a radius $c(1+\beta+s_f)^{-1/2}$ ball in dimension six. This improves the previous sixth power, with no new assumption about direct readings.

For $b_y=|Oy+a|>0$ and $e_y=(Oy+a)/b_y$, parameterize $x=u e_y+\sqrt{1-u^2}\,\theta$ with $\theta$ uniform on the perpendicular unit two-sphere. For any bounded test $f$ the conditional charge density at level $h_*$ is represented by
$$
 \int dy\ \frac{\sqrt{1-u_*^2}}{\pi b_y}1_{\{|u_*|<1\}}
  \int_{S^2} p(x_*,y)f(x_*,y)d\theta,\qquad
 u_*=\frac{c-2b\cdot y-h_*}{2b_y}. \tag{89}
$$
Use zero outside the open polar interval. This is a change of variables from Haar density $(2/\pi)\sqrt{1-u^2}$. The exceptional $b_y=0$ has Haar measure zero. The integral of $1/b_y$ is bounded uniformly in $a$. For $1/2\le |a|\le2$ use $b_y^2=(1-|a|)^2+|a||Oy+a/|a||^2$ and integrability of inverse chord in dimension three. Outside that range $b_y\ge1/2$. If the slice is possible anywhere within one of $2T$, all choices of the pair and the original pins violate the lower threshold as soon as $T>1+24(m_0+2)$. Therefore the remaining variables that can contribute have $\nu_z$ mass at most $e^{48m_0\beta-v}$. After integrating them the density is bounded pointwise by
$$
 C\|f\|_\infty(1+\beta+s_f)^3 e^{48m_0\beta-v}. \tag{90}
$$

For (89) with the other passing indicators, ties have zero mass at the designated boundary. For another translated cube use a base slab extending beyond the active base interval in an axis where they differ. Two parallel unpinned links normal to that slab, separated tangentially by one, are absent from the active charge, since a normal link occurs only at its own normal base coordinate. They occur together in one face of the other charge. There are enough choices to avoid all the pins. The affine coefficient of that charge in the first link contains an isometry of the second, hence is nonzero almost everywhere in the second. Their joint measure in the first slice is absolutely continuous. The second equality has measure zero by sphere projection. This covers disjoint boxes too.

For a smooth bounded trial test $f$ let $J$ be the product of passing indicators, $M=\nu_z(fJ)/\nu_zJ$ and $L$ the trial log derivative above. Telescope the indicator difference one cube at a time. In the starting polar coordinate the affected interval has width at most $C|\Delta z|/b_y$ since $|\partial D_C|\le12$. At each interior slice, rescaling by $|\Delta z|$ gives the signed step displacement $-\partial D_C$ times the density (89). At the polar endpoints the density vanishes. The reciprocal bound gives domination for each fixed schedule, and the tie argument supplies the other indicators. This proves the pointwise formula
$$
 \partial M=\frac{\nu_z[J(\partial f+(f-M)L)]}{\nu_zJ}
 -\frac{\sum_C \nu_z[(f-M)\delta(D_C-2T)\,\partial D_C
                 \prod_{B\ne C}1_{D_B\le2T}]}{\nu_z J}. \tag{78}
$$
For $\partial\log\nu_zJ$ the interior numerator is $\nu_z[J(L-\nu_z L)]$ and the negative flux uses test one. For the log tilt restriction take its difference at $t$ and zero. Direct trial bit factors cancel from these conditional laws. They must be restored along with their derivatives if computing the density of the trial itself. For $X$, the derivative correction is bounded by
$$
 C\,\operatorname{osc}X
 \big[\beta+n(4R+1)^4(1+\beta+s_f)^3\big]\,
 \frac{e^{48m_0\beta-v}}{1-e^{48m_0\beta-v}},
$$
and similarly for log corrections with test bound one. This is $e^{-\Omega(R^4)}$ at the stated schedule. It needs both smoothing links. A history of noisy bits leaves them available. An arbitrary set of exact pins need not do so.

Every score using polynomially many visited prefix values therefore transfers through the fixed cut at cost $\mathrm{poly}(R)e^{-\Omega(R^4)}$ on the common event by the undifferentiated restriction formulas. The start $b_0=\log P e^S$ or $b_0=\log\sup_{W'} Q_{*,W'}e^S$ is changed by at most the uniform change in the log integral. No common maximizer is assumed. The actual sampling density is close to one on that event. For restricted exponentials, intersect with this event in both directions before comparing. For capped objectives, one can also compare directly using their polynomial score ceilings and the superexponential exceptional cost, as detailed in §8.

## 6. A common posterior path for the short loops

### 6.1 Chronology and the two tests

Read the layers $j=1,\ldots,R$ of base radius $b_j=2R+1-j$. Use $s_f$ signs per coordinate with conditional plus probability $1/2+g_a/4$ on a link $g$. On the interface $I_j$ of layer links on faces meeting the strict interior, first take $s=\lceil\beta^2R^8\rceil$ signs per coordinate. Read every early link as a contiguous block, and use the same coordinate order for every sign, cycling through coordinates. Complete every other reading of the layer before going inward. The pilot below is an initial segment of that same ordered block. The cost weight is $\omega_j=(R-j+1)/R$.

Use the preceding paper's forest, then its pendant long closures, short closures, and other nonforest links. For clarity, if $h_0=2b_j-1$ the interface has $28h_0^3+12h_0^2$ links per box. These are the three tangential links at a single high coordinate with all others internal, the four links at one low coordinate with all others internal, and the inward normal at each low-high corner with other coordinates internal. The forest consists of four high-grid trees with one attachment each at a low-high corner and a single incoming normal per interior vertex meeting a low side. Subtracting $4h_0^3+h_0^4-(h_0-1)^4$ leaves $20h_0^3+18h_0^2-4h_0+1$. Summation gives $600R^4+168R^3-72R^2-5R$ per box.

Independent rotations at the fresh nonroot vertices leave all earlier likelihoods and invariant observables unchanged. Rotating in tree order gives independent Haar tree values conditional on the original field. An older link could reach only a low-side vertex, which is not one of the new free vertices. Thus all forest increments vanish including repeats. Their data remain in the posterior. One can keep the long blocks in every test below. To match (79) omit them in both scores as already proved in the predecessor. Briefly, in the high-grid tree one attaches disjoint rectangles by a single tether to a backbone. Remove one end rung, and read such closures first for length $L=\lceil10^5(1+12\beta)\log R\rceil$, then for unit squares. Under the noisy tree parametrization the long closure reads one private raw side once. Earlier closures miss it. Conditional on the complement the $L$ collinear links are independent with log linear coefficient at most $12\beta$, since no two share a plaquette. A unit invariant derivative of a row has Fisher information $\le12\beta$ by integration by parts. Consequently a shift by distance $K^{-1/2}$, $K=1+12\beta$, has overlap at least $1/2$ by the integrated derivative bound. For mean-zero $w$ the averaged translate $T w$ has loss $D=\|w\|_2^2-\|Tw\|_2^2=\int f(g)\|U_g w-Tw\|_2^2dg$. Integrating the squared triangle inequality against the overlap bounds $\|w-U_v w\|^2\le8D$ for these short shifts. Telescope at most $5\sqrt K$ shifts and average over the group to get $2\|w\|^2\le200K D$. Cauchy with the first and last densities, each bounded by $C K^{3/2}$ by a cap at the maximum, gives uniform density error $C K^{3/2} e^{-(L-2)/(200K)}$ for the product. Every noisy prefix likelihood integrates with this relative error against Haar. Since $X,S$ miss the side, the total signed cost is $o(1)$ at fixed tuples. This proof is for the uncut experiment. Section 5 transfers its endpoint comparison.

Let $\mathcal I$ be the early blocks selected in (79). For any assignment $m_i$ of charged initial rounds within these blocks define
$$
 U[m_i]=m(\varnothing)+b_0-\log Z_1(\varnothing)+
 \sum_{i\in\mathcal I}\omega_i
 \left[m(h_i^{m_i})-m(h_i^-)-\log\frac{Z_1(h_i^{m_i})}{Z_1(h_i^-)}\right]. \tag{91}
$$
The letter $m(h)$ is the site mean, distinct from the integer $m_i$. Every incoming $h_i^-$ is the entire true prefix, retaining all $s$ rounds on every earlier early link and all completed older layers. The original $U_s$ has $m_i=s$. The shortened score $U_k$ uses
$$
 B=1+\beta,\qquad L_R=\log(2+R),\qquad
 k_0=\min\{s,\lceil B^2 R^4 L_R^7\rceil\} . \tag{92}
$$
Use $m_i=k_0$ in the joint case. In the common exterior version leave $m_i=s$ on the first layer and use $k_0$ thereafter. This preliminary exception is needed by the uniformity proof below. The start in (91) vanishes for the uncut joint law, while its log part is nonnegative for every held $W$ in the single-origin version. The tilt is always the full signed source. No factor is scaled down by the fraction of rounds.

### 6.2 Exact common-path identity, including the conditional normalizers

Work uncut. At the fresh parent of a selected block let $\mu$ and $\mu_1$ be the two link distributions at $t=0,1$. Write
$$
 f(g)=\omega\{\nu_{0,h,g}X-m(h)\},\qquad
 l(g)=\log\frac{d\mu_1}{d\mu}(g)=\log\nu_{0,h,g}e^S-\log Z_1(h),\quad
 F(g)= f(g)-\omega l(g).
$$
Here $g$ is a trial value of the fresh link, with all other variables integrated. This is a disintegration for the proof, not an added observation. For any unit rotation let $T_g$ be the Wilson log derivative from its six faces, $|T_g|\le12\beta$. Direct differentiation of normalized integrals gives the common-path covariance
$$
 \begin{aligned}
 \partial F(g)
 &=\omega\left[\operatorname{Cov}_{0,h,g}(X,T_g)
    -\int_0^1\operatorname{Cov}_{t,h,g}(S,T_g)\,dt\right]\\
 &=\omega\sum_i u_i\left[
 d\,\operatorname{Cov}_{0,h,g}(\psi_i(z_i),T_g)
 -\sum_{x\in Y_i}\int_0^1\operatorname{Cov}_{t,h,g}(\psi_i(x),T_g)\,dt\right]. \tag{93}
 \end{aligned}
$$
In particular the second term is the change of the mean force under the same tilt. The $t$ integral is of a covariance, with the derivative of its partition included. In a square one must keep the two site factors, both mixed terms, and the double integral over both space indices and both interpolation times. Equivalently carry $F$ intact. For the cut the force formula adds the boundary terms of (78), with the common-event control of §5. Uniform analyticity below is used only before the cut transfer.

Let $\pi_a$ be the posterior of the link after $a$ rounds at this parent under the ordinary law. Put
$$
 J_a=\log\pi_a e^l-\pi_a l=D_{\rm KL}\!\left(\pi_a\middle\|\frac{e^l\pi_a}{\pi_a e^l}\right)\ge0.
$$
The actual record likelihood ratio from the parent through $a$ rounds is $\pi_a e^l$. The exact signed suffix from $k_0$ to $s$ in (91) is
$$
       \pi_s F-\pi_{k_0}F+\omega(J_{k_0}-J_s). \tag{94}
$$
The same identity holds from any within-block prefix. It uses every direct likelihood once, never replacing a noisy short closure by Haar. On the bit tree the corresponding expression for the logit change at a queried coordinate $g_a$ is $\int_0^1\operatorname{Cov}_{t,h}(S,g_a)/[4p_t(1-p_t)]\,dt$ with $p_t=1/2+\nu_{t,h}g_a/4$. The site coefficient is $\operatorname{Cov}_{0,h}(X,g_a)/[4p_0(1-p_0)]$. The positive drift is $\omega D_{\rm KL}(p_0\Vert p_1)$. Replacing the logit by a centered conditional mean alone would lose that drift.

### 6.3 Exact statement of the reduction

Say a score passes at $\lambda,\gamma>0$ if on one ordinary record event of complement $\le C_{n,h,\delta}e^{-\gamma R}$ it has restricted exponential at $\lambda$ bounded by $D^n$ for every sign. $\lambda,\gamma,D$ are chosen before the tuples and separations. For a local start require one local event under the global ordinary marginal, with the restricted integral bounded under **every** outer $W$. The auxiliary exact layer $2R+1$ may be used for this event alone.

**Theorem.** If either $U_s$ or $U_k$ passes, then for each $\gamma'<\gamma$ positive there is one ordinary event of complement $O_{n,h,\delta,\gamma'}(e^{-\gamma'R})$ on which
$$
  \max_\epsilon |U_s-U_k|\le C/L_R . \tag{95}
$$
In the single-origin case replace this by $\max_\epsilon\sup_W |U_s^W-U_k^W|\le C_c$ with a constant uniform in the cutoff and placement. Thus either implies the other at the same fixed $\lambda$ with arbitrarily small deletion slack and a fixed change of base. The theorem also holds for just shortening the short closures. **It is an equivalence of tests.** No success event has been inferred for the physical score without that premise.

## 7. Proof of (95)

We give the details since summing worst one-link estimates, or conditioning each estimate on a future success flag, would give a different result. All absolute constants denoted $C$ may increase. Onsets may depend on the fixed tuple, $c_h$, separation and deletion slack.

### 7.1 Fresh-link smoothness and an integrated derivative estimate

At every fresh selected parent the link densities relative to Haar have the form of mixtures of $e^{v\cdot g}$ divided by their integrals with $|v|\le12\beta$. All old evidence, regardless of its probability, misses this link directly. Both endpoint laws have this property, since the source also misses it. Thus
$$
 e^{-24\beta}\le d\mu/dg,\ d\mu_1/dg\le e^{24\beta},\qquad
 |l|\le48\beta,\qquad \mathrm{Lip}(l)\le24\beta
$$
using the six-face log variation (each density has both bounds). The Lipschitz constant of $l$ here is in chord. One can use a smaller bound for its range, which is unnecessary.

For $u=f,l,F$ or these functions minus their $\mu$ means, use a chart $x\mapsto\exp(x)g$ with $x$ imaginary. There is an absolute $c>0$ so that in the complex polydisc of radii $8\rho$, $\rho=c/B$, these functions have analytic extensions bounded by $C_{n,c_h} R^5$. Indeed the exponential has its convergent complexified real-coordinate power series. Each Wilson coefficient changes its exponent by at most $C\beta\rho$ there. Choose $c$ so that the ratio of either complex integral to its positive value at $g$ is within $1/4$ of one. This justifies both division and the local logarithm. An inserted $X$ costs at most its true supremum times the same absolute weight bound. This argument never bounds the partition below by the inverse exponential of the bulk tilt.

Let $A_u(g)$ be the supremum norm of the invariant gradient of $u$ in an angular ball about $g$ of radius $\rho/4$. The two estimates needed below are
$$
 \begin{aligned}
 \sup A_u&\le C B L_R^2(\|u\|_\infty+R^{-40}),\\
 \int A_u^2\,d\mu&\le C B^2 L_R^5(\operatorname{Var}_\mu u+R^{-60}).
 \tag{96}
 \end{aligned}
$$
For the first estimate restrict at any point to one unit great circle of radius parameter $\rho$, rescale to $[-1,1]$ and Taylor truncate at degree $\lceil C_0 L_R\rceil$. By the complex bound and geometric series the uniform value and scaled derivative errors are $\le R^{-50}$ for sufficiently large absolute $C_0$. Each Chebyshev coefficient is bounded by twice the uniform norm and $|T_j'(0)|\le j$. Sum the coefficients times $j$ at the center. This proves the first line in every unit direction.

For the second estimate center $u$ and use the three-variable Taylor polynomial of degree at most $D=\lceil C_0 L_R\rceil$ in each rescaled coordinate. Cauchy's bounds on the polydisc give the same error by summing $8^{-|a|}$ and $|a|8^{-|a|}$ over omitted multi-indices, increasing $C_0$ if needed. In product Chebyshev probability measure $d\chi$, the squared sum of Chebyshev coefficients is at most eight times the squared $L^2$ norm by cosine orthogonality. In the inner half-cube each basis derivative is at most $2D$ by the sine formula. Cauchy over $(D+1)^3$ entries gives
$$
 A_u(g)^2\le C B^2 L_R^5\left[
   \int |u(\exp(\rho x)g)-\mu u|^2\,d\chi(x)+R^{-90}\right].
$$
The chart and its inverse have bounded distortion there. Integrate over $g$. Each fixed translation preserves Haar and changes the density by at most $e^{12\sqrt3\beta\rho}$. This proves the second line. The ability to shift the fresh marginal, before reading the current link, is essential.

### 7.2 What the actual first rounds learn

For $a=k_0$ or $s$, call a word regular when twice the four empirical means are within $1/256$ of the unit sphere. Failure costs $8 e^{-ca}$ even conditional on a fixed true link. For a regular word with empirical vector $w$, the per-round negative log likelihood has gradient components $(x_b-w_b)/(4-x_b^2)$ and diagonal Hessian between $1/9$ and $1$ on the unit ball. At a nearest point on the sphere its gradient norm is $\le1/(3\cdot256)$. Strong convexity places the spherical minimizer $y$ within $6/256$ of that point. The gradient there is radial with norm below $1/32$. Taylor on the ball gives a rise between $|x-y|^2/32$ and $|x-y|^2$. The prior density changes by at most $e^{12\beta |x-y|}$. Since $a\gg B^2$, Haar integration on a cap of radius $a^{-1/2}$ and the upper radial Gaussian tail give
$$
 \pi_a\exp(ca|g-y|^2)\le C . \tag{97}
$$
For a globally chord-Lipschitz function of constant $D_0$, independent-copy symmetrization, the symmetric even-power expansion and $(2j)!\ge(j!)^2$ give a centered log moment at $\theta$ of at most $C\theta^2D_0^2/a$. In particular $0\le J_a\le C B^2/a$ on a regular word. Summing these deterministic Jensen errors costs $O(n/L_R^7)$ on regular paths.

Two unconditional estimates at a fixed parent will be useful. Denote expectation over its actual $a$ rounds by $E_i$ and let $w_a$ be their word. For the weighted site function with $\mu f=0$,
$$
 \operatorname{Var}_\mu f\le 2 E_i(\pi_a f)^2+R^{-40}. \tag{98}
$$
Indeed $\operatorname{Var}_\mu f=E_i(\pi_a f)^2+E_i\operatorname{Var}_{\pi_a} f$. Given the word take two independent posterior samples $g,g'$. Their squared difference in $f$ averages to twice the latter expected variance. Off irregular words, restrict both samples within $\rho/32$ of $y$. There $|f(g)-f(g')|\le C A_f(g)|g-g'|$. To justify a factor $1/a$ without presuming independence of the gradient and the radius, restrict further to $|g-y|,|g'-y|\le C_1\sqrt{L_R/a}$. The discarded probability can be made $\le R^{-100}$ uniformly by (97). All functions have polynomial range. The expected variance is therefore bounded by
$$
 C B^2 L_R^6(\operatorname{Var}_\mu f+R^{-60})/a+O(R^{-80}),
$$
using (96) and the unconditional marginal of $g$. Absorb the coefficient, which tends to zero. This proves (98).

Let $r_a(w_a)$ be the tilted to ordinary probability ratio of the word, and $\mathfrak h_i^2=E_i(\sqrt{r_a}-1)^2$. Then
$$
 \int l^2d\mu\le C B^2(\mathfrak h_i^2+1/a)+R^{-40}. \tag{99}
$$
Indeed $\log r_a=\pi_a l+J_a$. Using (97) and the Lipschitz bound for $l$, the mean squared difference between $l(g)$ and $\log r_a$ is at most $C B^2/a$ plus the negligible irregular contribution. Finally $|\log r_a|\le48\beta$ and $|\log r_a|\le C B |\sqrt{r_a}-1|$, by splitting at $r_a=1/4$ and using the logarithm inequality on the upper interval.

### 7.3 Prefix bounds and a predictable variance budget

Suppose the selected score for either choice of $a=m_i$ passes. For the single-origin proof first include the actual outer exterior $W$ in the initial filtration, integrating it with its global ordinary marginal. This permits use of the assumed uniform restricted integral. The auxiliary exact layer, if used in the success event, is not in the predictive filtration.

Index blocks in order, keeping all uncharged data as intervening observations. Let
$$
 M_i=m(\varnothing)+\sum_{j\le i}\pi_{a_j} f_j,\quad
 D_i=\pi_{a_i} f_i,\quad
 B_i=M_i+b_0-\log Z_1(\varnothing)-\sum_{j\le i}\omega_j\log r_{a_j}.
$$
Here and below $i,j$ run over selected blocks and $f_i$ includes its weight. Between these endpoints the processes are unchanged except at the charged observations. $M$ is a martingale and $B_i$ a submartingale by conditional centering and reverse KL. Their terminal absolute values are at most $C_{n,c_h}R^9$ by the number of blocks and the ranges of the functions. At all visited prefixes simultaneously outside probability $O(e^{-\gamma_1 R})$ for any $\gamma_1<\gamma$,
$$
 |M_i|\le C R,\qquad B_i\le C R,\qquad
 \sum_i\omega_i\mathfrak h_i^2\le C R . \tag{100}
$$
To see this, the conditional probability of failing the assumed event stays $\le R^{-15}$ except with loss $R^{15}P(\mathrm{failure})$ by stopping its martingale. The conditional mean of the successful terminal exponential stays below $e^{A R}$ except with loss $D^n e^{-AR}$. Jensen on the successful part and the polynomial ceiling on the rest bound each $B_i$ above by $C R$ by submartingality. Also $\prod r_{a_j}^{\omega_j}$ is a nonnegative supermartingale by concavity. Its log stays below $AR$ outside loss $e^{-AR}$. The nonnegative starting log slack gives the upper bound on $M_i$, and reversing every sign at the same ordinary parent gives the lower bound. The log sum is now bounded below by $-C R$. Since $E_i\sqrt{r_{a_i}}=1-\mathfrak h_i^2/2$, the product
$$
 \prod_i r_{a_i}^{\omega_i/2}\exp(\omega_i\mathfrak h_i^2/2)
$$
is another supermartingale by concavity. Its log upper bound and the preceding lower bound prove the last assertion. Use $A$ sufficiently large throughout. These are comparisons on visited histories, not bounds following every prescribed string.

We also need that at visited parents $\sup_g |f_i(g)|\le C R$. Here the supremum is over trial link values. Let $T=\|f_i\|_\infty>1$. The first estimate of (96) implies $|f_i|$ is at least $3T/4$ with one sign in a ball of radius $c/(B L_R^2)$ about an extremizer. Its inner quarter has conditional mass at least $c e^{-24\beta}(B L_R^2)^{-3}$ by the one-link bound. With probability above half given any true point in the inner quarter, the empirical estimate is sufficiently near it for the likelihood maximum to lie in the half ball. This follows from Hoeffding at a small constant times the displayed radius and the convexity estimate with the actual empirical error in place of $1/256$. By (97), $|\pi_a f_i|\ge T/2$ on those words. The chance is thus at least $R^{-C_\delta}$, uniformly over the parent on the cold schedule. If $T$ exceeds a sufficiently large multiple of $R$, (100) must fail at one of the two ends of this increment on those words. Conditioning at the first such parent therefore bounds its visitation probability by a polynomial times the failure probability in (100). This step is where the freshness of the raw link and the exponential deletion allowance enter together.

Now set $v_i=E_i D_i^2$. We claim that off a further deletion of arbitrarily small exponent slack,
$$
       \sum_i v_i\le C R^3 . \tag{101}
$$
Stop predictably before a block if $|M_{i-1}|>C R$ or $\|f_i\|_\infty>C R$, with the bounds enlarged as needed. Set subsequent increments and their variance to zero. With $T_0=C'R$ sufficiently large, all active segments between $M_{i-1}/T_0$ and $M_i/T_0$ lie in $[-1,1]$. In the joint case $M_0=0$. At a sampled exterior where the initial bound fails stop immediately and use zero as initial value for this auxiliary process. On an active segment the second derivative of cosine is at most $-1/2$. Centering gives
$$
 E_i\cos(M_i/T_0)\le\cos(M_{i-1}/T_0)-v_i/(4T_0^2)
 \le\cos(M_{i-1}/T_0)e^{-v_i/(4T_0^2)} .
$$
Thus cosine times the exponential of the accumulated variance divided by $4T_0^2$ is a nonnegative supermartingale. The cosine stays at least $1/2$. Markov gives (101) with additional loss $2e^{-A R}$, then remove the stop on the successful paths. This argument does not replace a conditional variance by a terminal second moment.

By (98)–(101), with $\mathcal V_i=\operatorname{Var}_{\mu_i}(f_i-\omega_i l_i)$,
$$
 \sum_i\mathcal V_i\le C R^3+C B^2(R+nR^4/k_0)+o(1)\le C' R^3 . \tag{102}
$$
The inequality used here is only for the **cost of the removed suffixes**. The surviving projected sum still contains the signed cross term. These bounds hold whether the premise uses $a=s$ or $a=k_0$ on the shortened blocks. If only some blocks are shortened, restrict (102) to those blocks.

### 7.4 Paying the removed suffixes

Take $\theta=R L_R$. At a parent satisfying $\|f_i\|_\infty\le C R$ define $Y_i=\pi_s F_i-\pi_{k_0}F_i$ on a shortened block. Set the auxiliary $Y_i$ to zero on irregular pilot words. At a regular pilot likelihood maximum $y$ use $D_y$ equal to a constant times the supremum of $|\nabla F_i|$ within $\rho/16$ of $y$. On this cap extend $F_i$ with chord Lipschitz constant $D_y$ by the infimum extension and clip to the original range. The geodesic ball is convex at these radii. On the complement the cost in a centered exponential at $\pm\theta$ is negligible because
$$
 C\exp\{C\theta R-c k_0/B^2\}\le e^{-R^2}
$$
eventually, by (97) and the range bound. Conditional Jensen for the subsequent posterior mean of $F_i$ and the centered estimate following (97) therefore give
$$
 E[\exp(\pm\theta Y_i)\mid h_i^{k_0}]
 \le \exp(C\theta^2 D_y^2/k_0)+O(e^{-R^2})
$$
on regular pilots. The extension is only a proof device on the pilot posterior. There is no replacement of the future likelihood.

By (96), $D_y\le C B L_R^2 R$, so $\theta^2D_y^2/k_0\le C/L_R=o(1)$ uniformly. Moreover on a regular pilot, posterior mass at least $1/2$ has distance below $\rho/16$ from $y$. For each such $g$ the derivative supremum used for $D_y$ is inside that for $A_{F_i}(g)$. Integrating over the pilots and then using (96) gives
$$
 E_i[1_{\rm regular}D_y^2]\le C B^2 L_R^5(\mathcal V_i+R^{-60}).
$$
Consequently the log moment at the parent for either sign is at most
$$
      C\theta^2 B^2 L_R^5(\mathcal V_i+R^{-60})/k_0+O(e^{-R^2}) .
$$
Here it is legitimate to average the small exponential excess because its exponent is uniformly small. An expectation bound on the exponent alone would not suffice.

Stop before the first bad parent or before exceeding the predictable budget (102) on shortened blocks. The total compensator is at most
$$
 C\theta^2 B^2 L_R^5 R^3/k_0+o(1)\le C R .
$$
Iterate conditionally with the entire filtration, including omitted data, and use the two signs and Markov at $(C+A+1)/L_R$. This costs at most $2e^{-A R}$ and bounds the sum of the $Y_i$ in absolute value. Remove the stops with (100)–(102), choose intermediate deletion exponents strictly between $\gamma'$ and $\gamma$, union over signs and pilot and full irregularities, then add the two Jensen gaps in (94). This proves (95) for the joint law and the sampled outer law.

### 7.5 One event for every held exterior

For the single-origin test we have left the first layer's score intact. At all later prefixes use its interface $I_1$ separating the strict interior from the rest. On regular first-layer data the direct **full** bit reference $\pi$ on this interface is a product with $s_f$ rounds per coordinate. At a fixed later record the marginal of $I_1$ has density proportional to $e^{W_0}$ over $\pi$, where every separate chord constant of $W_0$ is $\le12\beta$ by comparing all six faces before integrating. This is uniform over outer values. Given $I_1$ the conditional inside functions $m_{\rm in}, f_{\rm in}=\log E[e^S\mid I_1,\text{inside evidence}]$ are independent of the outer values. This uses all later bits at the given prefix. Their separate chord constants are at most $C_c\beta R^5$ and $24\beta$, respectively, by the same comparison of normalized inside integrals.

For any product-reference function $g$, the centered log moment is at most $t^2v(g)$ with $v(g)=C\sum_e \mathrm{Lip}_e(g)^2/s_f$ by the one-link estimate and independent-coordinate exposure. Under $\nu=e^{W_0}\pi/\pi e^{W_0}$, entropy is at most $4v(W_0)$ by convexity at 1 and 2. Optimize the entropy bound on the mean to get $|\nu g-\pi g|\le4\sqrt{v(W_0)v(g)}$. Cauchy above and Jensen below give $|\log\nu e^g-\pi g|\le2(v(W_0)+v(g))$. Since $|I_1|\le2304R^3$,
$$
 v(W_0),v(f_{\rm in})=O(R^{-9}),\qquad v(m_{\rm in})=O_c(R).
$$
Thus different $W$ change any later prefix mean by $O_c(R^{-4})$ and its log partition by $O(R^{-9})$. The initial slack and the first layer cancel from the score **difference**. Sum over at most $O(R^4)$ blocks, with two endpoints each, to obtain an $O_c(1)$ bound between the sampled and worst differences. Define the successful comparison event by the supremum itself, a function of the local records, using continuity of normalized finite integrals or simply the finite record space. Its ordinary loss is bounded by the sampled failure and first-layer irregularity. This gives one event before taking any exterior supremum. Uniform transfer for the actual fixed cut follows by §5, without assuming conditional inside independence after imposing the cut.

The charged count for the joint test is at most
$$
 4n(600R^4+168R^3-72R^2-5R)\,k_0=O_{n,\delta}(R^8\log^9 R).
$$
At a single origin add $O(R^3s)=O_\delta(R^{11}\log^2R)$ on the first layer. The actual total bit count is unchanged, of order $n\beta^2R^{16}$. The result concerns the cost appearing in the signed sum. It is not a faster oracle for computing each prediction.

## 8. The remaining common-path estimate and a quantitative obstruction

### 8.1 A hidden covariance budget loses the source volume

This calculation uses the simultaneous physical source and holds at **each actual incoming annulus history**, including under the fixed cut with positive mass. In the bit experiment, uniformly in the history, signs and outer values,
$$
 \begin{aligned}
 D_h&=D_{\rm KL}(\nu_{0,h}\Vert\nu_{1,h})
      =\log Z_1(h)-\nu_{0,h}S\\
 &=\int_0^1(1-t)\operatorname{Var}_{\nu_{t,h}} S\,dt
   =(16+o(1))\sum_i\sigma_i d . \tag{103}
 \end{aligned}
$$
The variance retains $\sum_{i,j}u_i u_j\sum_{x\in Y_i,y\in Y_j}\operatorname{Cov}_{t,h}(\psi_i(x),\psi_j(y))$, including all cross terms. The equality follows by Taylor's integral formula with the same posterior denominator. To check the asymptotic, enclose the core in the balls of radius $R$. Two exterior assignments change only crossing faces in the inside law. At most $6[(2R+3)^4-(2R-1)^4]$ per ball, oscillation $4\beta$ and a second normalization cost imply comparison by $e^{C n\beta R^3}$ with the global ordinary inside marginal. The observations and cut depend only on the outside. Mix over every such exterior, also under a held outer law. Apply 1690 at $\beta/48$ to the union of the source faces. There are at most $3nd$ distinct ones. Each magnetic face can occur twice, while the electric occurrence is single, so $|E_h|\le8D_{01}+4D_{kl}+4D_{kl}^{\rm shifted}$ gives
$$
 \nu_{0,h}\sum_{i,x\in Y_i}|E_{h_i}(x)|
 \le C(nR^4/\beta+nR^3).
$$
Indeed first take the exponential of the distinct-face sum, compare, then use Jensen. This estimate concerns the **aggregate**. It gives no chosen-site posterior upper bound. In (86) the centering terms cancel against those in $\nu_{0,h}S$, and $\sigma_i=32R/c_{h_i}$. This proves (103), with relative error $O_c(\beta^{-1}+(\beta+\log R)/R)$. It includes any prescribed direct annular observations even when they are extremely improbable.

For comparison, the same normalized surface argument applied to the positive inside integral of $e^{tS}$ gives
$$
 |\log Z_t(h)-\log Z_t(h')|\le C n\beta R^3 \tag{104}
$$
for arbitrary annular records or starts with the same interior Wilson specification. The change between a one-origin $Z_1$ and the exterior supremum has this same bound. The projected reverse entropy on the entire noisy tree is at most that surface cost. If a first retained field is also imposed, one must include it in both specifications. For a fixed common retained field with finite reading range, the same type of surface estimate uses also the crossing rows. The ordinary **aggregate** proof from 1690 cannot be applied directly to that law. Instead, when the first field is $2r$-clean over all the comparison boxes of the source electric faces and $|b-1|\le10^{-6}$, (65) of the predecessor gives the uniform bound $16r+o(1)$ per absolute head at zero tilt. Indeed each of those comparison boxes is eventually inside radius $R$, hence unaffected directly by exterior observations and the cut. Apply its uniform posterior conclusion and disintegrate. Together with (86) this gives $D_h\ge[16(1-r)-o(1)]\sum_i\sigma_i d$ in that separate retained experiment. The stated retained condition is deterministic.

The part of (103) above interpolation $t_0>0$ is at most $C_c nR^4(1+\beta+\log R)/t_0$. In fact $(\log Z_t)'$ is increasing and at $t_0$ is at least $\log Z_{t_0}/t_0$, whereas at one it is at most $S_{\max}$. This bounds the unweighted variance integral on $[t_0,1]$. Thus even a common interpolation which keeps the spatial cross terms but pays the positive hidden variance before projecting onto the observations encounters a volume cost, concentrated near the start on this scale.

For an actual child word $w$ let $p(w),q(w)$ be its predictive probabilities and $\Delta$ the child minus parent difference. The correct signed summand is
$$
 \omega[\Delta m -\log(q(w)/p(w))]
   =\omega[\Delta\nu_{0,h}(X-S)-\Delta D_h]. \tag{105}
$$
There is no charge of $D_h$ itself. For example, replacing each completed $\log Z_1(h)$ by $\nu_{0,h}S$ while keeping the true initial $b_0$ **adds** the quantity (103) to the score at that endpoint. At the joint start even after averaging the actual site terms the ordinary expected error is $\Theta_c(nR^5)$. Every allowed deletion has negligible effect on this mean by the polynomial ranges. Conditional Jensen on what remains rules out this proposed comparison at fixed rate. The same large loss applies to independently majorizing both hidden variances in (105). Subtracting the same approximation at the starting partition would introduce another large term with opposite sign. That operation needs control of the difference. This obstruction applies to a class of common-source estimates, and (87) applies to a clean-class hypothesis. Neither proves failure of the signed record test.

### 8.2 An exact integrated covariance under the optimizing record tilt

Here is a way to state the remaining estimate with neither a supremum over arbitrary histories in each summand nor a separation of the two endpoint log densities. Work first under the joint ordinary finite record distribution $P_0$ and take one sign's **complete** score $U$, either $U_s$ or $U_k$. Fix $L=e^{\kappa R}>1$. For $0\le a\le\lambda$ define
$$
 H_a=\min(L,\exp(aU-c_a)),\qquad E_0 H_a=1,\qquad
 \Phi(a)=\sup_{0\le H\le L,\ E_0H=1} E_0[H(aU-\log H)] .
$$
Here $a$ changes the record tilt only, while $t$ in (93) changes the physical source. Choose $c_a$ separately for each sign. It exists uniquely by continuity and strict decrease wherever the mean is below $L$. The concavity tangent inequality for $x(aU-\log x)$ shows $H_a$ attains the supremum. Its derivative in $x$ at $H_a$ is $c_a-1$ on the free cells and at least that on capped cells, where any permissible variation can only decrease mass.

Let $\mu_a$ be the **subprobability** $H_a1_{H_a<L}\,dP_0$, $m_a=\mu_a(1)>0$, and $\bar\mu_a=\mu_a/m_a$. Then
$$
 \Phi(\lambda)=\lambda E_0 U+
   \int_0^\lambda(\lambda-a)\,m_a\operatorname{Var}_{\bar\mu_a} U\, da. \tag{106}
$$
To prove this without losing a moving threshold, $c_a$ is $\|U\|_\infty$-Lipschitz by monotonicity of the normalization in an additive shift. Differentiate almost everywhere. At equality with the cap, the derivative of the capped value is zero wherever it exists, since it is a local maximum. The normalization gives $c_a'=\bar\mu_a U$ from the strictly free cells. The envelope derivative is $\Phi'=E_0 H_a U$ by comparing the maximizing densities at neighboring parameters and using continuity. This derivative is absolutely continuous on the finite tree. Its derivative is $\int (U-\bar\mu_a U)U\,d\mu_a=m_a\operatorname{Var}_{\bar\mu_a}U$ almost everywhere. At zero $H_0=1$ and $\Phi(0)=0$. Integrating proves (106). The factor $m_a$ cannot be discarded in an equality.

Write $\mathcal F_i$ for every actual chronologically read bit, whether it is charged or not. Under the probability $\bar\mu_a$ put $\pi_{i,a}=\Pr(Y_i=1\mid\mathcal F_{i-1})$ and let $C_i(a)$ be the difference of the two conditional means of $U$ in its children. Set the variance contribution to zero on deterministic branches. In a charged prefix bit use
$$
 \begin{aligned}
 A_i&=\frac{\operatorname{Cov}_{0,h}(X,g_i)}{4p_i(1-p_i)},\qquad
 I_i=\int_0^1\frac{\operatorname{Cov}_{t,h}(S,g_i)}{4p_{i,t}(1-p_{i,t})}\,dt,\\
 C_i(a)&=1_{\rm charged}\omega_i(A_i-I_i)
 +\bar E_a[U_{>i}\mid h,1]-\bar E_a[U_{>i}\mid h,0] . \tag{107}
 \end{aligned}
$$
$Y_i$ is the plus indicator, $p_{i,t}=1/2+\nu_{t,h}g_i/4$, $p_i=p_{i,0}$, $q_i=p_{i,1}$. $U_{>i}$ consists of the actual later signed increments, including the dependence of their normalizers on this bit. The immediate drift has no child contrast, but it enters the later means and the first term of (106). At an uncharged bit the second line still includes the future. Here $\bar E_a$ integrates the tilted terminal records on the strictly free part. It never replaces the physical posterior in $A_i,I_i$. This distinction prevents counting evidence twice.

Martingale orthogonality under $\bar\mu_a$ gives an **exact remaining joint inequality** for the score tested
$$
 \boxed{\displaystyle
 \lambda\sum_{i\ {\rm charged}}\omega_i E_0 D_{\rm KL}(p_i\Vert q_i)
 +\int_0^\lambda(\lambda-a)m_a
  \sum_{i\ {\rm all}}\bar E_a\!
    \left[\pi_{i,a}(1-\pi_{i,a})\,C_i(a)^2\right]\,da\le C n .} \tag{108}
$$
For the uncut joint case $E_0 U$ is precisely the first sum before its multiplier, by conditional centering. For a different start add its actual initial expectation to (106). To verify (108), each increment of the conditional mean of $U$ under $\bar\mu_a$ is $C_i(a)(Y_i-\pi_{i,a})$. Sum the conditional second moments, and apply (106). The square in (108) is **after** summing (107), so both interpolation times and both spatial indices remain coupled to the continuation. A termwise supremum over $a$, signs or parents would be stronger. The free set can depend on all observations. The formulas do not grant access to it in the physical chronology.

For $U_s$, (108) equals the full capped value (79) at its own $\kappa$, not just an upper bound. It includes entropy on every bit by the chain rule. For $U_k$ it is the corresponding reduced test. If it holds at $\kappa>\gamma$, then $H_\lambda$ gives $\Phi(\lambda)\ge c_\lambda$, since $\lambda U-\log H_\lambda\ge c_\lambda$. Deleting the capped cells costs at most $e^{-\kappa R}$, leaving restricted exponential $\le e^{Cn}$. Intersect over signs. Conversely, given a successful restricted test at deletion exponent $\gamma>\kappa$, any capped $H$ gives exceptional weighted mass $O(e^{-(\gamma-\kappa)R})$. Use the entropy inequality on the remaining normalized part, the polynomial ceiling on the bad part and a binary entropy allowance $\le\log2$. This proves the capped bound. Thus (95) allows use of (108) for the shorter score at **unchanged $\lambda$**, with arbitrarily small strict slack in the deletion exponents. There is no claimed identity of the two capped suprema right at a limiting exponent. The former forest and long comparisons connect $U_s$ to (59). If using the earlier full-endpoint comparison (47) its own deletion slack is also required.

For the **cut** this implication through restricted integrals is sufficient. Directly, on good paths the sampling-density error is $\mathrm{poly}(R)e^{-v}$ and the changed base and score differ by that order. On the complement both record laws give mass $e^{-\Omega(R^4)}$ since restriction has bounded density from the empty history. For the entropy objectives at a fixed cap one can transfer any trial density by using the same values and correcting its mean. The mean error is $\mathrm{poly}(R)e^{\kappa R-\Omega(R^4)}$. If the mean is high rescale down, if low interpolate toward the constant cap to reach one. The integrated absolute change is the mean error. The score ceiling is polynomial. The entropy term also changes negligibly, by $|x\log x-y\log y|\le C(1+\log L)|x-y|+C|x-y|^{1/2}$ on $[0,L]$ and Jensen. The remaining change from the base measure itself is bounded using $\sup_{[0,L]}|x\log x|\le1+L\log L$. This proves a vanishing additive difference for the values of the cut and uncut objectives under their own normalizations. If the cut start retains the ordinary centering, keep its actual initial term in (106).

The distinct local requirement remains
$$
 \sup_W E_{Q_{*,W},\,\text{channel}}
      [1_{\mathcal G}\exp(\lambda U_k^W)]\le D_0,\qquad
 \Pr_{\rm ordinary}(\mathcal G^c)\le C_{h,\delta}e^{-\gamma R}. \tag{109}
$$
$\mathcal G$ is one event for every $W$ and sign, with the allowed auxiliary layer. A pointwise version of (108) for each fixed $W$ separately would not produce (109) by deleting its own capped cells. Section 7.5 gives the common comparison of the two scores, without changing (109) into those separate tests.

### 8.3 Scale and outstanding estimates

At fixed rate the integrated sum of the weighted squared contrasts in (108) must be $O(n)$ and so must the ordinary projected drift. In particular over $\Theta(nR^4)$ short edge blocks, grouping bits by their actual block and replacing each binary variance by the conditional variance of the conditional continuation mean, the mean integrated allowance per block is $O(R^{-4})$. Under the same finite measures and weights this is a root-mean-square scale $R^{-2}$, without removing $m_a$ or normalizing by a potentially small subset mass. Across all original bits the corresponding arithmetic average budget is $O(\beta^{-2}R^{-16})$. These are aggregate scales, not pointwise assertions. If a record event has probability $p\ge e^{-\kappa R}$, the test with density $1_A/p$ allows conditional mean at most $(Cn+\log(1/p))/\lambda$. Events of probability $e^{-432\beta-O(\log\beta)}$ exceed every permitted exponential deletion eventually. The allowed signed mean there is $O_{n,\delta,\lambda}(\log R)$, with the history-formation cost included.

### 8.4 A rate without a successful-test premise

For the joint uncut law the shortened score still admits the unconditional bound
$$
 E_0 e^{\lambda_R |U_k|}\le e^{C_c n},\qquad
 \lambda_R=\frac{\beta}{768d\max_i|u_i|}
 =\Theta_\delta((\log R)R^{-5}). \tag{110}
$$
Here is an independent derivation and a restart qualification. With the full endpoint score $B_{\rm end}$, use (104) and conditional Jensen in the joint law for each site prediction. Apply 1690 to the at most $3n$ faces at the sites. The coefficient of each deficit in $(\beta/384)\sum_i |E_{h_i}(z_i)|$ is at most $\beta/48$, and centering costs the same again by Jensen. Thus $P\exp[(\beta/384)\sum_i|\psi_i(z_i)|]\le e^{C_* n}$. Jensen over the endpoints gives
$E_0\exp(2\lambda_R|B_{\rm end}|)\le e^{(C_*+o(1))n}$.

To compare $B_{\rm end}$ to $U_s$, first include all early blocks and then use the negligible long comparison, with forest zero. At a regular early interface its product reference has $s$ rounds. Apply the product estimate of §7.5 with the $O(nR^3)$ links and $C_c\beta R^5$ separate inside site constants (each link affects its own box). The proxies are $C nR^{-5}$ for the posterior log tilt over this reference and $C_c n R^5$ for the projected site. Consequently a late centered site increment has conditional log moment at $\theta$ bounded by $C_c n(R^{-5}+\theta^2 R^5)$ by Cauchy, the entropy mean shift of §7.5, and conditional Jensen for completion. Zero it at an irregular entrance for this estimate. Iterate over $R$ layers. At $\theta=\pm4\lambda_R$ the cost is $o(n)$. The late log differences total at most $C n\beta R^4$ by (104). The unmodified full and contiguous-early scores have range $O_c(nR^6)$, so the loss on any irregular entrance, of probability $\le C nR^4e^{-cs}$, is negligible at these rates.

For the further comparison to $U_k$, (93) and the bounded range of $X$ give the crude Lipschitz bound $C_c n B R^5$ for $F_i$ at **every** fresh uncut parent. There is no need for (100). On regular pilots use (97) and conditional Jensen in (94) for the centered suffix, giving log cost $\le C_c\theta^2 n^2 B^2 R^{10}/k_0$ per block, taking this increment zero at irregular pilots. After summation at $|\theta|=4\lambda_R$ this is $O_c(n^3\beta^2/L_R^7)=o(n)$ for each fixed tuple. The two $J$ terms cost $O(n/L_R^7)$ unscaled on all regular endpoints. The probability of any pilot or full irregularity is at most $CnR^4e^{-ck_0}$. Even the crude unscaled $O_c(n^2R^9)$ ceiling for the shortened score costs $e^{O_c(n^2\beta R^4)}$ after scaling, dominated by that tail. Apply Hölder with exponents $2,4,4$ to the full score and the two comparisons, treating both signs of each error. This proves (110). For the fixed cut the same argument through §5 yields a restricted bound off its common exceptional event. There is no need to exponentiate the crude ceiling on a cut exception using (110).

At an **arbitrary incoming uncut history**, take rate $R^{-5}$ instead. For a continuation with the actual starting terms, the full future sum is a decreasing-weight transform of consecutive differences. Summation by parts costs at most twice the deterministic ranges, $O_c(nR^5)$. In the incomplete layer the remaining contiguous early part has this same bound, and any partly observed block may be bounded by its range. All later fresh blocks have (97) at regular pilots, and all wholly fresh layers have the preceding late estimate under the actual incoming law. Thus the same proof at $R^{-5}$ gives log cost $O_c(n)$ after the allowed onset, also under any fixed exterior start. This does not bound a score already accumulated before the restart. Ordinary exceptional probability at an arbitrary prescribed record cannot be used as a conditional deletion guarantee. In particular neither (95) nor (103) proves (108) at fixed $\lambda$.

## 9. Downstream accounting and verification

The root 2912 resampling bound needs the actual held $V$, positivity and regularity, $B(p)\subseteq S$, measurable failures and no-read cover events $E(p)$ with $F_{\rm big}\cap R(p)\subseteq E(p)$, invariance of each $E(p)$ under every patch on $B(p)$, and both clean shares $\le\phi$. Its $hq$ is over **every** held complement. A small exterior-only marginal is a different conditional. With $N_0\ge1$ places, $q\le2g$, $\nu+\phi\le g$, $10N_0^2g\le1$ and nonnegativity,
$$
 \nu+\phi+N_0q(\phi+N_0q)+N_0^2q^2
 \le g+10N_0^2g^2\le2g .
$$
Indeed $\phi\le N_0g$. For the ordinary comparison (81) the choice $g=e^{-\beta\sigma}$ with $\sigma\le d_*/16$ leaves room for fixed polynomial losses if $Q(F\cap\mathcal D)\le g^2$. The handoff noise bound $(2\sqrt2)^{N'}\exp[-(2\beta b_{\min}t_{\min})\epsilon/4]$ further allows $\sigma\le b_{\min}t_{\min}\epsilon/4$ provided $\beta\sigma\ge N'\log(2\sqrt2)+\log2$. This pays at most $g/2$ for the noise. It still needs the clean parts and geometry. The prescribed smaller threshold $\simeq1.9\cdot10^{-49}$ falls within §1 only if the retained chord bound is also at that smaller scale. The larger ask threshold $\simeq3.8\cdot10^{-14}$ does not. The rate is $\Theta_\delta(R^{-c_1\sigma}(\log R)^{-(51/121)c_1\sigma})$. It sums over $O(\log R)$ levels at fixed parameters but generally cannot supply an ordinary $e^{-\gamma R}$ deletion. For growing counts or varying couplings those numerical checks must be redone. Nothing in root 2917 turns a repair support dichotomy into an integral bound for (81).

The new obstruction (84) and the conditional replacement (85) pertain to the physical step of the class. The unpaid inputs are the uniform level exchange and slope with sufficient margins, the work term (81) and the remaining cover/clean estimates, and the actual projected inequalities (108) and (109). The source obstruction in (87) shows why imposing the same clean class inside the tilted core is untenable. It gives no counterexample to the ordinary induction or to (59).

**Proof status.** The archive includes the nine-class replay, explicit word counts, a free-word check of all normal positions at the diagonal seam, the exact reflection and saturation check, and a standalone Lean module. Its twelve declarations check the rational gap and real-cosine margin, fold step and seam coordinates, folded cost arithmetic, signed suffix algebra, a bracket implication and the finite centered square identity, and four scale and closure implications in §10. The audit builds one isolated module, reimports it, checks each axiom list and requires a proof error for each altered control. The analytic and probabilistic arguments above are paper proofs. The lattice certificate is a separate computer-assisted calculation. These checks do not constitute a full III build. There is no assertion of the LevelBounds induction or of a continuum gap.

## 10. Later repository check and a repair of the conditional exchange estimate

During this audit the [updated recursion note at 70fceda8](https://github.com/edwinboston1-svg/III/blob/70fceda8413fee177605e918e044fd03e701b9bb/DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md) added §§11.8–11.10. The import list still ended at 2917. The updated note proposes to reproduce exchange from a finer exchange bound (b'), the clean-field class (N), rare rough places and positive running. It now calls the last arrow to (N) open. I get a conditional estimate for the intervening probability argument. Here $S,L,D$ denote lengths as on that page, unrelated to the physical signed source or terminal cap.

### 10.1 Two checks that affect the proof

The displayed choices in §11.8 require
$$
 c_F L/8\ge(4C_0+C_F)\log\kappa+4c S,\qquad
 c_1 S/2\ge(C+3C_0)\log\kappa+5c L .
$$
At the admitted endpoint $c_F=c_1=16c$ even dropping the nonnegative log terms gives $L\ge2S$ and $L\le8S/5$. This is impossible for $S>0$. Here $c_1$ denotes the local decay rate of (B2), independent of the two-loop slope. One can take a smaller $c$ and a sufficiently large group of steps. This calculation concerns these choices, not a refutation of decay.

For a normal target $a$ the proposed reveal leaves its free $S$-ball unobserved. At the first disagreement a tail bound requiring all other cells up to the gap held cannot be applied to the singleton $a$ at distance $g_k$ as written. Apply it to the entire retained free part of that ball, whose separation is at least $g_k-S-1$. There is also a quantifier to track. In the terminal comparison the original far assignments can already be different. A theorem solely about two further disintegrations of one fixed exterior requires an extension to these two original assignments.

### 10.2 A conditional estimate with only single-cell predictions in the recursion

Let $M$ bound the number of cells in the finite region, $1\le M\le\kappa^{C_0}$, with the sup lattice metric. Use probability kernels consistent under holding draws, and measurable maximal couplings, as for finite products with positive continuous densities. All statements about draws can be restricted to their supported values. Let $S,L$ be positive even integers, $D=S+L/2+1$, $0\le D_F\le L/8$. Use $\phi,\phi^1$ measured at the original first held state $\zeta$, discounting steps inside balls about its bad cells of radii $D,S+D_F$, respectively. Thus $\phi\le\phi^1\le$ ordinary distance. Count a step at zero if inside any such ball. Let $\mathfrak D$ contain the original disagreements and all cells off the region. For any free target put $d=\phi(a,\mathfrak D)$.

Use (B1) as in the note. New bad cells can occur only within $S/2$ of a drawn cell. For every set of $j$ candidate new bad sites separated by more than $3S$, the probability of their joint appearance is $\le\widehat q^j$ if all draws are farther than $S/2$ from old bad sites. For any draws require the same for candidates farther than $S$ from old bad sites. Use the union bounds below over at most $M$ candidate locations, enlarging $M$ by a polynomial halo if necessary. Require $\widehat q$ smaller than every power of $\kappa$. Use (B2) with $\widehat p\le\kappa^C e^{-c_1 S}$ for a target with no bad site within $S/2$ when the held states agree within $S$.

Here is the precise tail version needed, denoted (B3*). For either initial pair $\zeta,\zeta'$ under comparison, after holding a common earlier list of equal draws and possibly one more pair of unequal draws, suppose all cells outside the protected free set $Q$ within $\phi^1$-distance $g$ of it are held equal. Require that the two remaining marginals on $Q$ have total variation distance at most
$$
  \kappa^{C_F}|Q|\exp[-c_F\min(g-6S i,w_F)] , \tag{111}
$$
where $i$ is the largest $3S$-separated count (strict separation above $3S$) of new bad cells farther than $S$ from the old bad set on the first side. This must include the case of no new unequal draw with different old far values. The proof also works with the count from both sides if the corresponding exponential moment is supplied, with its own constants. In (111) there may be other free variables farther away. This is an explicit sufficient version of the tail input. I do not derive it for the physical integrated laws from a nearest-neighbor statement. A uniformly valid bound on changes of the conditional log weight on $Q$, modulo an additive constant, is one route. If the oscillation of the log ratio is at most $a$, normalizing and comparing probabilities gives TV $\le\min(1,e^a-1)\le2a$ for small $a$ and $\le 2a$ for $a\ge1/2$ as well. The comparison must still allow mixing over the remaining far variables.

Take $c_F\ge32c$, $c_1\ge512c$, $A=C_F+3C_0+1$, $B_0=C+2C_0+1$, and assume
$$
 \begin{split}
 L&\ge32(S+1),\quad c_F L/8\ge A\log\kappa,\qquad
 c_1 S\ge B_0\log\kappa+4cL,\\
 c_F w_F&\ge c w_1+A\log\kappa+3cL .
 \end{split} \tag{112}
$$
For $D_F=O(\log\kappa)$ these choices with $S,L=O(\log\kappa)$ are feasible for sufficiently large $\kappa$ if the floor inequality holds. For example round up to even values, choosing $S$ first and $L$ second, with
$$
 S=\left\lceil\frac{2}{c_1}
  [B_0\log\kappa+4c(66+8A\log\kappa/c_F+8D_F)]\right\rceil_{\rm even},
 \quad
 L=\left\lceil32(S+2)+8A\log\kappa/c_F+8D_F\right\rceil_{\rm even}.
$$
Indeed $4c\cdot32 S\le c_1 S/4$ and the remaining terms use at most $c_1S/2$ including $B_0\log\kappa$.

**Conclusion.** For large $\kappa$, uniformly over the free sets and both original held assignments,
$$
  \|\mu^\zeta(x_a\in\cdot)-\mu^{\zeta'}(x_a\in\cdot)\|_{\rm TV}
  \le 2\Psi\,e^{cG}e^{-c\min(d,w_1)},\qquad
  \Psi=8M e^{c(L+2D)},\quad G=L/2+2D . \tag{113}
$$
The conservative prefactor here includes the pocket weight. It remains polynomial in $\kappa$.

**Proof.** Cluster the old bad centers by joining distances $\le2S+L$. A pocket consists of all free cells within $S/2$ of one cluster. Each such set has $\phi$-diameter zero, since the $D$-balls of adjacent centers overlap along lattice paths. Distinct pockets have $\phi^1$-distance at least $L-2D_F$ up to a lattice step. Indeed any path first passing between different clusters must pay the gap between their $S+D_F$ balls. Use weight $\psi(a)=\Psi$ on pocket cells and one elsewhere. Let $R_*$ be the supremum over all allowable pairs, disagreement sets, free sets and **single** free cells of TV times $e^{c\min(d,w_1)}/\psi(a)$. It is finite by the floor. If $d\le G$, the quantity is at most $e^{cG}$.

Otherwise protect $Q$ equal to the target's whole free pocket, or the free part of its $S$-ball if normal. In the pocket case use $Q$ as distance origin for $\phi^1$. In the normal case use $\{a\}$. In either case call this origin $O$, and let $g_{\rm end}=\phi^1(O,\mathfrak D)\ge d$. List **single cells** outside $Q$ in increasing $g_k=\phi^1(O,b_k)$, with deterministic ties, stopping before $g_{\rm end}$. Couple the two copies until the first unequal cell by maximal coupling of the conditional marginals. At equality up to a prefix the subprobability on the common prefix is dominated by its ordinary first-side law. At first inequality, the remaining cost for the target is bounded by the applicable conditional TV. If the list agrees, compare the remaining laws by (111). This follows by coupling those remaining marginals at each branch, or by subtracting conditional expectations of a test in $[0,1]$.

Given the common prefix $v$, the TV price for the next single draw is at most
$$
 R_*\psi_{\zeta,v}(b_k)\exp[-c\min(\phi_{\zeta,v}(b_k,\mathfrak D),w_1)] .
$$
There is no need for a pocket to persist as one unit after some of its cells are held. For any earlier cell its old $\phi$-distance from $a$ is at most $g_k$. All new free-of-cost balls are within old $\phi$-distance $g_k+S/2+D$ from $a$ by (B1). Truncate a path to $\mathfrak D$ at its last visit to these balls. Subsequent cost cannot be lower than its old cost, even if old bad sites disappeared. The same triangle inequality if there is no visit gives
$$
 \phi_{\zeta,v}(b_k,\mathfrak D)\ge d-g_k-2D .
$$
In particular dividing by the target exponential costs at most $e^{c(g_k+2D)}$, or at most $e^{cw_1}$ absolutely.

For a normal target, when the first difference appears, (B2) still applies. All newly held cells miss the $S$-ball and no new bad cell can reach its inner $S/2$. For $g_k\le L/2$ the resulting normalized sum is at most $R_* M\widehat p\Psi e^{cG}$. For a pocket target every such near draw is an old normal cell and so are the earlier draws. The chance that a specified next cell has become a pocket cell is at most $M\widehat q$ by (B1). Hence its expected weight is $\le1+\Psi M\widehat q\le2$. Bound the remaining conditional TV by one. The normalized near sum is at most $R_* 2M e^{cG}/\Psi\le R_*/4$. For the normal near sum (112) gives coefficient at most $8/\kappa$ since $3L/2+4D\le4L$.

For $g_k>L/2$ apply (111) to **all of $Q$** with gap $g_k-S-1$. All other cells within that distance are already held equal, by the ordering, the triangle inequality and the cutoff at $g_{\rm end}$. Write $i_v$ for the count before the new draw. Adding the one unequal cell creates new bad sites within $S/2$ of it, contributing at most one more to a $3S$-separated set. This uses consistency of the bad-set locality under each further reveal. Under the first-side prefix law
$$
 E e^{6c_F S i_v}\le \sum_{j\ge0}(M\widehat q e^{6c_F S})^j\le2
$$
by (B1) for arbitrary draws. The prefix list is deterministic at the fixed initial state. Since $g_k-S-1-6S\ge g_k/2$, the mean remaining TV is at most $M\kappa^{C_F}(2 e^{-c_Fg_k/2}+e^{-c_F w_F})$. Use the deterministic upper bound $\Psi$ on the new weight. After normalization the far sum is bounded by $R_*$ times
$$
 2M^2\kappa^{C_F}\Psi e^{2cD}e^{-(c_F/2-c)L/2}
 + M^2\kappa^{C_F}\Psi e^{cw_1-c_F w_F}.
$$
The same expressions without $R_*$ bound the terminal comparison, with $g_{\rm end}\ge d>G$ and no new unequal draw. In the first exponent use $c(L+4D)-(c_F/2-c)L/2\le-c_F L/8$ by (112). In the second use $L+2D\le3L$. Thus these two coefficients sum to at most $24/\kappa$. For large $\kappa$ the nonterminal terms total at most $R_*/2$ and the terminal term is at most one. Taking the supremum yields $R_*\le R_*/2+e^{cG}$. This gives (113).

### 10.3 What this does and does not reproduce

In (113) the logarithm of the prefactor is at most $\log(16M)+c(3L/2+4D)$. The explicit choices yield a power bounded by a constant plus $O((c/c_F)C_F+c D_F/\log\kappa)$ for fixed other exponents. With $c_F=2^{m-1}c$, grouping $m\ge6$ meets the first rate comparison. If $D_F=O(2^{-m}D^*\log\kappa)$ the contribution of the previous radius coefficient also contracts for large enough fixed $m$. Passing a factor $\kappa'^{C^*}$ into a $\kappa$ power needs an upper comparison of $\log\kappa'$ to $\log\kappa$ as well as a lower running increment. The proposed $w_F=\kappa'^2/2^{m-1}$ and $w_1=\kappa^2$ yield slack $c(\kappa'^2-\kappa^2)\ge2cb\kappa$ if $\kappa'\ge\kappa+b$ with fixed $b>0$ here denoting the running increment. This pays the logarithms in (112) at fixed grouping. It is conditional on that sign of running. The two-loop relation for the **bare** $\beta$ alone supplies no such bound for these effective potentials.

In particular (113) is not a proof of (B1), (B2), (B3*) for integrated Wilson cells. Checking (B3*) from (b') needs the comparison of the actual fine-field path metric with the held-state bad set, including the still-free far region and both original exterior values. Checking (B1) and (B2) needs the clean minimizer and conditional convexity estimates on the actual admissible balls. The tilted-core obstruction applies if one inserts a strong physical source into such a clean class. It is distinct from the unmodified tower problem. The general clean class (N) of §11.10, the running and the signed budget (108) remain unproved here.

The updated isolated Lean audit also covers the endpoint inconsistency, the buffer distance loss, the exponential margin inequalities and the scalar closure in (113). It does not verify the coupling argument or instantiate the physical laws.
