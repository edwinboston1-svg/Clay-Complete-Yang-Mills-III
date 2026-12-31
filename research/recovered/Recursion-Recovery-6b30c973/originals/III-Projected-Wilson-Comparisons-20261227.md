# A two-crossing comparison and the early noisy Wilson readings

**III · 27 December 2026 · Continuation of ProjectedWilson (17) and (33)**

The two tests involve different conditional laws. In the integrated reverse transition I get a positive linear-field mixture, a single-face lower bound uniform in the number of finer levels, and a lower bound on the probability that the *actual projected mode gap is zero* for at least one of two tests. In the signed observation problem I get an equivalence which removes late increments **from the sum**, preserving the full original history for every remaining term. It reduces the number of charged scalar readings from order $\beta^2 R^{16}$ to $O_n(\beta^2 R^{11+\eta})$ for any fixed $0<\eta\le1$. The total data and the entropy in the variational test still include every bit. The proof gains its small error from an implication of either successful signed test. It does not assume a Wilson fixed-rate estimate as an unconditional fact.

The obstruction concerns a specific class of projected roughness estimates. The signed test on the remaining early readings, even its ordinary weighted entropy consequence at constant scale, is open. The two conclusions do not assemble a mass gap or LevelBounds.

## 1. Sources and conventions

I use [the III import list through 2917](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton.lean), in particular the following declarations.

* [469](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/CovariantStapledBlockGauge4D.lean) and [845](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D.lean) give the original normalized kernel and iterated input.
* [2912](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/AnEventWithRoughPlacesIsRareAsSoonAsTheSameEventWithoutOneIs4D.lean) asks for a resampling bound at every permitted held assignment. [2917](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D.lean) concerns the supported draws of a repair rule.
* For the observation problem I use WQ916 §§1–4,7 and 6C4C54 §§2,6–7, especially their distinct (1) and (19). The charge input for the hard cut is [1690, joint_moment](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean). The spacing and coupling are those of [471](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean).

All Haar measures are probabilities on the sphere of unit quaternions. A face uses $D=|1-U_p|^2=2-\operatorname{ReTr} U_p=2d_p$. There is one orientation per increasing coordinate pair. In §2–4 the step is ordinary and unrepaired unless explicitly specified. Noisy bits enter only in §5 onward.

## 2. Removing the polynomial slack in the local row test

Fix the held field $V$ and the prescribed exterior of the resampled input $U$. Call the resulting normalized law $Q$. The remaining finer levels have all been integrated. At a free edge $x$ of a designated face let $z$ be all its other layer values, $T=T(z)$ its closing quaternion, $F=\{|x-T|\ge d_0\}$, $0<d_0\le1$. Write $l_z$ for the conditional log density relative to its value at $T$ and $\Delta_z$ for the unrestricted maximum of $l_z$ minus its maximum on $F$. The earlier (17) compares $Q(F)$ with $E_{Q_{-x}}\exp(-\Delta_z)$ up to powers $(1+\beta)^{\pm3}$. The following gives another exact positive integral with a directional test. The gap itself is addressed in §4.

A current row with sharpness $a=\beta b$ has numerator $\exp(2a V_\ell\cdot A_\ell)$ and denominator
$$
 Z_a(|A_\ell|^2)=\int_{S^3}e^{2a A_\ell\cdot v}\,dv .
$$
Here $A_\ell$ is the unprojected arithmetic mean of the 192 words. On an embedded step each reading row has $A_\ell=C_\ell+D_\ell x$ in real coordinates. Each individual word uses the variable at most once, and inversion on this sphere is linear conjugation. The diameter or wrap hypotheses must ensure this property. A nonreading row can be absorbed into the measure on the remaining variables.

**Positive representation of the reciprocal.** There is a probability $\sigma_a$ on $[0,\infty)$ with
$$
             1/Z_a(s)=\int e^{-\tau s}\,d\sigma_a(\tau),\qquad s\ge0.       \tag{34}
$$
Here is an elementary construction. Start at zero in $\mathbb R^4$, take independent uniform spherical steps of length $h$, and stop at the first radius at least one, at time $N$. This is finite almost surely by independent blocks with a fixed positive probability of a run of sufficiently many steps in one cone. The stopped squared radius minus $h^2$ times the stopped time is a martingale, so $E h^2 N\le(1+h)^2$ by bounded stopping then monotone convergence. For fixed $s$, averaging $Z_a(s|x|^2)$ over one step multiplies it by $Z_a(sh^2)$ by its defining spherical integral. Thus
$$
  1=E\,[ Z_a(s|X_N|^2)\,Z_a(sh^2)^{-N}].
$$
Bounded stopping followed by dominated convergence works because the radius is at most $1+h$ and the multiplier is at least one. Since $|X_N|\in[1,1+h]$ and $\log Z_a(sh^2)=a^2 s h^2/2+O_{a,s}(h^4)$ by the coordinate variance $1/4$, any weak subsequential limit of $(a^2/2)h^2 N$ gives (34). Tightness follows from the displayed first moment. The same limit works for every fixed $s$. This construction does not change a Wilson transition.

Condition on the next finer field $W$ in the defining integral. The row producing $x$ contributes $\exp(2a' B_e(W)\cdot x)/Z_{a'}(|B_e|^2)$. Keep the denominator in the base weight, along with its true finer input and all other producing rows. At the finest input replace the linear vector $2a' B_e$ by $2\beta$ times the six oriented staples and retain all $x$-independent factors. For each current reading row take an independent $\tau_\ell$ from (34) and a standard real four-dimensional Gaussian $g_\ell$ under the initial integration measure. Put $d_\ell=\|D_\ell\|_{\rm op}$ and $K_\ell=(d_\ell^2 I-D_\ell^* D_\ell)^{1/2}$. The identity $|x|=1$ and the Gaussian integral give the vector
$$
  H=2a' B_e+
  \sum_\ell \left(2aD_\ell^*V_\ell-2\tau_\ell D_\ell^* C_\ell+
                       \sqrt{2\tau_\ell}\,K_\ell g_\ell\right).               \tag{35}
$$
Multiply the base weight, for each such row, by
$\exp[2a V_\ell\cdot C_\ell-\tau_\ell(|C_\ell|^2+d_\ell^2)]$.
Indeed the Gaussian adds $\tau_\ell(d_\ell^2-|D_\ell x|^2)$ in the log. All integrands are positive, so Tonelli gives exactly the old integral after this expansion. Finally **multiply by** $Z_1(|H|^2/4)$ and normalize this entire measure on $z,W,\tau,g$. Call the result $\mathcal M$. Its marginal on $z$ is the actual $Q_{-x}$. In particular the auxiliary fields are no longer independent. For a crossing with one fixed path up to multiplicity $D_\ell$ is $1/8$ times an isometry, so $K_\ell=0$.

Let $\alpha=\arccos(\widehat H\cdot T)$, $\theta=2\arcsin(d_0/2)$, $s=|H|$ and $\operatorname{sinhc}(v)=\sinh(v)/v$ with value one at zero. When $s=0$ take any $\widehat H$. The exact remaining inequality for a target $q$ is
$$
 E_{\mathcal M}\,
 \frac{\int_\theta^\pi \sin^2 r\,e^{s\cos\alpha\cos r}
                   \operatorname{sinhc}(s\sin\alpha\sin r)\,dr}
      {\int_0^\pi \sin^2 r\,e^{s\cos\alpha\cos r}
                   \operatorname{sinhc}(s\sin\alpha\sin r)\,dr}
                    \ \le\ q .                                               \tag{36}
$$
The left side equals $Q(F)$. Given the auxiliaries the density is proportional to $e^{H\cdot x}$. Polar integration at $T$ leaves the uniform coordinate of $S^2$ on $[-1,1]$, proving the formula.

For a simpler sufficient comparison put $w=|\widehat H-T|$. For any $0<r\le d_0$,
$$
 Q(F)\le\mathcal M(w>d_0-r)
       + C E_{\mathcal M}[1_{w\le d_0-r}e^{-s r^2/4}].                      \tag{37}
$$
For $s=0$ keep the constant at least one. For $s>0$ the chord $v$ from the mode has density proportional to $v^2\sqrt{1-v^2/4}\,e^{-s v^2/2}$ on $[0,2]$. Integrate the denominator up to $(1+s)^{-1/2}$ and use half the exponent in the numerator for the tail. The residual integral is at most $C(1+s)^{-3/2}$. This proves (37) by the triangle inequality. Conversely on $w\ge d_0+r$ the conditional failure probability is at least $(1-Ce^{-sr^2/4})_+$. Also the conditional clean probability is at most $C(1+s)^{3/2}d_0^3$ by the same denominator. Hence a sufficient input at $q=2g$ would be a bound $g$ on $\mathcal M(w>d_0/2\ \text{or}\ s<s_*)$ and $Ce^{-s_*d_0^2/16}\le g$. All of this is independent of a volume replacement cost. It leaves a genuine signed field-direction estimate under the normalized law. A mode of a mixture need not be a mixture of modes.

## 3. A two-link obstruction on one specified face

Take a block $2p+\{0,1\}^4$ and direction $\mu$. The odd $\mu$ crossings based at $2p+\hat\mu+\xi$, with $\xi=0$ or a single transverse bit, give four special links. Each occurs in exactly one current row, the same row $(p,\mu)$, in 24 of its 192 words. Indeed all transverse edges have even coordinate along their own axis. The second longitudinal step has odd coordinate and its base determines the unique parent and mask. For these four masks the selected transverse steps have a unique order. Thus each of the four variables can be replaced by its path product using fixed left and right unit factors. These factors use none of the four crossings. This is a product Haar change conditional on the other links, valid also across periodic seams on doubled tori with distinct local links.

Choose two of these variables $x,y$ free, written in path frames, and condition on all other links of this layer. The reading mean is $A=C+(x+y)/8$. Test $|x-T|\ge d_0$ where $T$ is fixed by the other links. In particular take the face based at $2p+\hat\mu$ in the $\mu,\nu$ plane, pivot the zero-offset edge and use a singleton offset *other* than $\nu$ as compensator. The opposite edge of the tested face can be held. We assume at least one more producing step with sharpness $a'=\beta b'$ and current sharpness $a=\beta b$, bounded above by $B\beta$ independently of depth.

For any $0<t<\pi/2$, write $u=\cos t$, $v=\sin t$. Given $x,y$ off the Haar-null parallel pairs, choose a uniform unit vector $n$ in their common orthogonal plane. Send the pair to
$$
                 x'=ux+vn,\qquad y'=uy-vn .                               \tag{38}
$$
Write $f$ for its original conditional density against product Haar. For either fixed choice of the other layer links and the integrated finer evidence,
$$
 E_n f(x',y')\ \ge\ e^{-K} f(x,y),\qquad K=(4a'+a)(1-u).                    \tag{39}
$$
To see this first fix the entire finer field. The two producing row numerators are exponentials of linear functions of the two path variables with coefficients of norm at most $2a'$ each. Their denominators are independent of $x,y$. The mean log loss is at most $4a'(1-u)$ since $E n=0$. In the reading row the mean changes by $(u-1)(x+y)/8$. Both the numerator log and the denominator log are $2a$-Lipschitz in $A$, hence together lose at most $a(1-u)$. This includes $A=0$. Apply Jensen then integrate the finer evidence with its full weight. At a bare finest step the same proof works with $4a'$ replaced by $24\beta$ if no Wilson face uses both selected variables. The producing-step assertion does not require this last restriction.

**Jacobian and reverse angular bound.** Define $c=x\cdot y$, $b_0=\sqrt{(1-c)/2}$, $c'=u^2(1+c)-1$ and $b'_0=\sqrt{(1-c')/2}$. Under product Haar the density of $c$ is proportional to $\sqrt{1-c^2}$. Conditional on $c$, the orthogonal frame of midpoint and difference directions is uniform by orthogonal invariance. The same is true at $c'$ after (38). Thus the pushed product Haar density relative to product Haar on the image is
$$
 \frac{\sqrt{1-c^2}}{u^2\sqrt{1-(c')^2}}
       =\frac{b_0}{u^3 b'_0}\ \le\ u^{-3}.                                \tag{40}
$$
It is zero outside the image. The midpoint contracts by $u$. In the three-space perpendicular to that midpoint the difference direction changes by an angle with sine $v/b'_0$ and cosine $u b_0/b'_0$. Given the new pair the old difference direction is uniform on the reverse circle by invariance under rotations fixing the new frame. Thus the old $x$ runs on a circle of radius $b_0 v/b'_0$. Its fraction in any radius-$d_0$ ball is at most $C\min(1,d_0 b'_0/(b_0v))$. Indeed if nonempty, all those points are within $2d_0$ of one of them, and the chord formula gives the arc bound. The small reverse radius cancels against the numerator in (40). The push of Haar restricted to $|x-T|<d_0$ has density at most $C d_0/(u^3 v)$ everywhere, up to null sets.

Write $p=Q(|x-T|\ge d_0)$, still allowing conditioning on the other layer links. Integrating (39) over the clean set and using the last estimate gives
$$
   1-p\le C e^K d_0/(u^3\sin t).
$$
If $2\sin(t/2)\ge 2d_0$, its images all lie in the rough set. Now (40) gives $e^{-K}(1-p)\le u^{-3}p$. Take respectively $t=(1+\beta)^{-1/2}$ and $t=3d_0$ (the second for $d_0\le1/4$). We obtain
$$
 \boxed{\quad 1-p\le C_B\sqrt{1+\beta}\,d_0,\qquad
 p\ge\frac{u^3 e^{-K}}{1+u^3 e^{-K}}\ \ge\ c\,e^{-(9/2)(4b'+b)\beta d_0^2}.\quad} \tag{41}
$$
In the middle expression use $t=3d_0$. The lower constant may be taken as $\cos^3(3/4)/2$. Both estimates hold after averaging and with arbitrary held retained field. They concern a prescribed face and do not add any auxiliary rough strip. They require the indicated *pair* free. In particular there is no assumption that all the unseen means are close to a unit vector.

## 4. Consequence for the actual maximum gap in (17)

Use the zero-offset edge as pivot for two positive faces $\mu\nu_1$ and $\mu\nu_2$ at its base. In their common pivot frame let the respective closing values be $T_1,T_2$. The row density of the pivot is identical for the two tests. For any $z$ with $|T_1-T_2|\ge 2d_0$ at least one of the two gaps is exactly zero, since an unrestricted maximizer cannot lie in both open clean balls. In the marginal law of $z$, the distance of these closing values can itself be tested by (41). Indeed hold the pivot temporarily as well, take the $\nu_1$ opposite crossing as $x$ and the third singleton $\nu_3$ as $y$. They have precisely the form in §3. The target for $x$ is fixed because $T_1$ is an isometry of that crossing and $T_2$ uses neither variable. Integrate back over the pivot. Consequently for $d_0\le1/8$
$$
 \begin{split}
 Q_{-e}(\Delta_1=0\ \text{or}\ \Delta_2=0)
 &\ge \max\{1-2C_B\sqrt{1+\beta}\,d_0,\
                     c\,e^{-18(4b'+b)\beta d_0^2}\},\\
 \max_{i=1,2} E_{Q_{-e}}e^{-\Delta_i}
 &\ge \tfrac12 Q_{-e}(\Delta_1=0\ \text{or}\ \Delta_2=0).                   \tag{42}
 \end{split}
$$
This obstruction is on the projected gaps themselves. The second line need not hold for a preassigned member with the same right hand side. For the actual probability each member separately has (41). With equal transverse sizes, flat retained and symmetric held data, a patch invariant under swapping $\nu_1,\nu_2$ gives equality of the two marginal gap laws by the uniform order average. Even with flat retained data a strictly positive all-$z$ gap simultaneously for these tests is impossible.

On the physical schedule $R=\lfloor\delta/(16a_m)\rfloor$, $a_m=\ell/(2^m M_1)$, $N=2^{1+K(m)+m}M_1$, $K(m)\ge m$. At fixed separation
$\beta=c_1\log R+O_\delta(1+\log\log R)$, $c_1>0$. At depth $J$ with $L=2^J\asymp R$, a propagated cutoff $d_0=O(R^{-a})$ for any $a>0$ gives $p\ge1-O_B(R^{-a}\sqrt{\log R})$. A fixed cutoff has the lower bound $cR^{-(9/2)(4b'+b)c_1 d_0^2+o(1)}$ for fixed sharpnesses. Thus a requirement $p\le2g$ with $g\to0$ and bounded $\beta d_0^2$ fails on this geometry. A fixed threshold with $g$ decaying more slowly than the floor is undecided. The numerical choice of $g$ and the admissible threshold schedule are separate inputs. An event comprising additional tests in intersection need not contain this single-face failure. Root 2912's cover, clean estimates and arithmetic conditions still have to be provided separately.

The 192-path adjoint contraction in the earlier paper is an energy estimate on small cones with a deterministic large-energy branch. Nothing in (34)–(42) applies its small-cone hypotheses to an integrated posterior. Conversely the estimates here use no $L^{16}$ volume price and do not turn that energy theorem into an upper probability estimate.

**Repairs.** For a replacement $K'(U,V)=\sum_i w_i(U)K(R_iU,V)$ the correction to the ordinary reverse law, with input ratio $I(U)$, is
$$
 D'(U)=I(U)\sum_i w_i(U)K(R_iU,V)/K(U,V),\qquad
 Q'(F)=Q[1_F D']/Q D'.
$$
This identity needs the input ratio to exist. A further forward reweighting by $c(V)$ includes the reciprocal forward row integral of $c$ at $U$. Conditional on both fields the draw weights are proportional to $w_i(U)K(R_iU,V)$. The ordinary calculations transfer unchanged if the relevant density ratio is constant in the variables being compared, or with the corresponding loss if its oscillation is bounded. Clean or unchanged at one configuration is insufficient for (38)–(39). I have no general such oscillation estimate for the repaired posterior. There is no repair in the noisy experiment below.

The support hypotheses matter. In [the subsequent four-point handoff](https://github.com/edwinboston1-svg/III/blob/1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743/STDLIB/build/aperanton/exothen2/unify/hand_20261210b/handoff_1227/c917_signatures.md) the import remains 2917. In its regional theorem one needs $2(s+1)+1<N_\mu$, $2s+4\le q$, a conjugation length, $0\le r'\le r$, the threshold probabilities, a draw of nonzero weight, $2\rho\le q$, $\rho+q\le R_{\rm loc}$ and the bound $r'/2$ outside the radius-$\rho$ core through $R_{\rm loc}$. The unchanged-link alternative is only for links with margin $s+1$. The additional no-large-face conclusion in that alternative needs $2\rho\le s$. I do not infer an integral bound from this dichotomy alone.

### A local extension to the actual mark rule

Here is one case in which we can sum the marks **before** comparing the integrals. Use 2914's product markWeight and 2917's cubesOf with $2s+4\le q$, $2(s+1)+1<N_\mu$, chord length and the stated Thresholds with $r>0$. Use an original 192-path kernel evaluated after this repair. Allow the producing kernel at the next finer layer also to apply a random repair to its own input before the ordinary row. This does not affect (39)'s producing calculation since, given that input and its draw, the log is still linear in the output pair. The finer evidence may otherwise be arbitrary positive input. No extra output cost is assumed.

Use the pair and face of §3 in the **unrepaired** input, with both variables free. Let $\mathcal B$ include every face based within sup distance $q+6$ of $2p$, and let $C_d$ mean all those chords are less than $d$. For $0<d\le\min(1/16,r/32)$,
$$
 \begin{aligned}
 Q'(C_d)&\le C_B d\,(\sqrt{1+\beta}+1/r),\\
 Q'(|x-T|\ge d)&\ge
   \cos^3(3d)\exp[-(4a'+a)(1-\cos(3d))]\ Q'(C_d).                          \tag{42a}
 \end{aligned}
$$
Here $C_B$ can be taken independent of $s,q$ for the indicated patch, and the ordinary pair coordinates $x,T$ use the original frame. No condition is put on held values outside the patch.

To prove this, start on $C_d$ and use (38) with $t=\min((1+\beta)^{-1/2},r/8)$ for the first line or $t=3d$ for the second. A changed face meets at most two moved links, each of chord change at most $t$. The entire patch stays below $r/2$ since $d+2t<r/2$. In particular no site of it asks, in any supported draw on either side. Only mark factors on the incident faces can change, at bases within distance three of $2p$. Fix all the other mark bits. No remaining asking site is within $q$ of any changed mark. Therefore the set of isolated asking sites is identical for all possible completions of these bits on both sides. The sets of friends and the representatives selected from those sets are identical as well. The cube list depends only on these centres. This uses the definition of friends.

All centres are outside the patch. Their repair cubes of half side $s+1$ miss the two moved links and every link of the reading row, whose bases are within distance two of $2p$. The cube separation follows from centres_far. By repairAt_inside, cubeRepair_congr and repairAt_outside, the repaired inputs on the two sides agree except for the two original changes. In particular the path frames are unchanged. For fixed other bits the conditional kernel integrand is independent of the remaining allowed mark choices, whose product probabilities sum to one. The factors of all fixed bits are the same on both sides. Thus (39) holds on the starting clean set with the full **repaired** density, including its normalization. Integrating there and bounding the reverse circle as in (40) gives the first line of (42a), since $K=O_B(1)$ and $\sin t\ge c\min((1+\beta)^{-1/2},r)$. For the second all images are in the specified face failure and (40) suffices. This proves both bounds. With an ordinary current step and only the producing input repaired, even (34)–(42) still work by including the finer draw in the latent variables.

Thus for bounded repair parameters and fixed positive ask threshold, a common-patch estimate that makes **all** these individual raw failures $o(1)$ at $d=o(\beta^{-1/2})$ is impossible by a union bound. More generally $\sum_{p\in\mathcal B} Q'(D_p\ge d^2)\ge 1-C_B d(\sqrt{1+\beta}+1/r)$. The same applies to separate resampling bounds within a common larger free region if they hold for *every* held complement and the same kernel, by conditional averaging. At $d\asymp r$ the first line can be vacuous. The proof does not estimate a postrepair-only failure or a test restricted to a special bad cluster. In particular the two-threshold rule in the handoff is not disproved.

## 5. Signed observations without changing the experiment

Let $P$ be the ordinary torus probability proportional to $\exp(-\beta\sum_p D_p)$ against product Haar. For $h=(1,k,l)=112,123$ set
$$
 E_h(x)=8\operatorname{Im}U_{01}(x)\cdot
 \operatorname{Im}\big(U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)\big),
 \qquad \psi_h=E_h-P E_h(0).
$$
Use the separated placements $a_m d_\infty(z_i,z_k)\ge\delta/3$ of WQ916, all repetitions and mixtures of the two heads. Put
$$
 Y_i=z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4,\quad d=|Y_i|,\quad
 u_i=\epsilon_i32R/c_{h_i},\quad H_i=\sum_{Y_i}\psi_{h_i},\quad
 S=\sum_i u_iH_i,\quad X=d\sum_i u_i\psi_{h_i}(z_i).
$$
Write $P^o=P$ for the joint start. For the distinct single-origin test take $P^o=Q_{*,W}$ with the radius $2R+1$ ball and held outer field $W$. Always center using the original $P$. Set $b=\log P e^S$ in the joint case and $b=b_u=\log\sup_{W'}Q_{*,W'}e^S$ in the one-origin case. In either case $b-\log P^o e^S\ge0$.

For a record $h$ use exactly
$$
 L_h=\prod_{(e,a,y)\in h}(1+yU_{e,a}/2)/2,\quad
 P^o_{t,h}f=\frac{P^o[f e^{tS}L_h]}{P^o[e^{tS}L_h]},\quad
 Z_t(h)=\frac{P^o[e^{tS}L_h]}{P^o L_h},\quad
 F_t(h)=\log\frac{Z_t(h)}{P^o e^{tS}},\quad m(h)=P^o_{0,h}X .                \tag{43}
$$
All $y$ are signs. A continuation uses the ratio of its $Z_t$ to the incoming $Z_t$. Every interpolation uses the same record and simultaneous tilt. In particular the denominator for an incoming history persists if a whole group of increments is skipped in a sum. For extra initial evidence reweight and normalize the starting law in all these expressions. The estimates below require that such evidence miss the newly tested interface and its interior, with the special cut treated separately.

Read layers $j=1,\dots,R$ of base radii $2R+1-j$ in all boxes. Each positive link there is queried $s_f=\lceil\beta^2 R^{12}\rceil$ times per quaternion coordinate, independently conditional on the field. Let $I_j$ be the union of layer links on faces using at least one base strictly inside the layer. It has at most $2304 nR^3$ elements. Indeed the entire layer has $4[(2b_j+1)^4-(2b_j-1)^4]$ per box for $b_j=2R+1-j$. Crossing faces use only the inside and $I_j$, since their bases differ by at most one in sup distance. At exact $I_j=y$, write
$$
 M_j(y)=E[X\mid I_j=y],\qquad f_{jt}(y)=\log E[e^{tS}\mid I_j=y].
$$
These are the ordinary interior mean and log integral, given by normalized Wilson kernels. All exterior factors cancel at the fixed interface, also in the one-origin version. The balls have disjoint crossing faces eventually. At any prefix in that layer with ordinary posterior $\nu$ of $I_j$ one therefore has $m=\nu M_j$ and $\log Z_t=\log\nu e^{f_{jt}}$. This identity includes previous layers even when only noisy. No factorization of their posterior has been used.

Choose any fixed $0<\eta\le1$. Within each layer use the common fixed order allowed in WQ916 line 75. First read
$$
          s=\lceil\beta^2 R^{7+\eta}\rceil                                  \tag{44}
$$
times per coordinate of every link in $I_j$. Complete the remaining interface readings and all other links of this layer before moving inward. Write $h_j^s,h_j^f$ for the early and full endpoints and $\mathcal E$ for the union of the early bit indices. The order is a permutation of the full labeled experiment, with unchanged completed endpoints.

Let $\omega_j=(R-j+1)/R$ be the weight of a bit here. Define
$$
 \begin{aligned}
 B&=R^{-1}\sum_j\{m(h_j^f)+b-\log Z_1(h_j^f)\},\\
 U&=m(\varnothing)+b-\log P^o e^S+
               \sum_{i\in\mathcal E}\omega_{j(i)}(\Delta m_i-\Delta F_{1,i}).
 \end{aligned}                                                            \tag{45}
$$
Replacing $\mathcal E$ by all bits gives $B$ by summation. In particular
$$
 B-U=\sum_{j=1}^R\omega_j
  [m(h_j^f)-m(h_j^s)-\log Z_1(h_j^f)+\log Z_1(h_j^s)] .                      \tag{46}
$$
These are chronological late increments. The score $U$ is evaluated on the **full** record. Unlike the older endpoint thinning, the omitted readings are still used to choose later conditional laws.

### A compatible zero contribution at the beginning of every layer

One can shorten the sum further without changing the order across layers. Here are the exact counts, including the low and high corner. In one box abbreviate the base radius by $b_j$ and write $h=2b_j-1$, $J=\{-b_j+1,\ldots,b_j-1\}$. The separator $I_j$ consists of the following disjoint sets.

* At a base with one coordinate $+b_j$ and all others in $J$, take the three tangential links.
* At a base with one coordinate $-b_j$ and all others in $J$, take all four links.
* At a base with one coordinate $-b_j$, one $+b_j$, and all others in $J$, take only the link in the positive direction of the negative coordinate.

Indeed a face has bases $x,x+\hat\mu,x+\hat\nu$. If $x$ is inside, any layer link in that face is tangential on a high side. If $x$ is outside and $x+\hat\mu$ is inside then $x$ has a single low coordinate $-b_j$ and the link with base $x+\hat\nu$ points in direction $\mu$. This gives exactly the last two cases, including the high corner when $x_\nu=b_j-1$. The converse follows by taking the indicated face with its base inside or one step before the interior in the low direction. Consequently the count is $28h^3+12h^2$.

For each of the four high sides use a spanning tree of its $J^3$ tangential grid. Attach it to one low-high corner by a link of the third kind, entering at a vertex with one of its other coordinates $-b_j+1$. This gives $4h^3$ links. In addition for each vertex of $J^4$ with at least one coordinate $-b_j+1$, choose one of those coordinates and read the incoming link from that low side. This adds $h^4-(h-1)^4$ links. Call their union $\mathcal T_j$. The two sets have disjoint free vertex sets. The low-side tails can serve as fixed roots. A corner tail serves as a fixed root for a high component. One can order the readings from those roots outwards, taking all $s$ repetitions of each selected link before the remaining early links.

Every nonroot vertex in this forest is free of earlier observations. A previously read link based at radius greater than $b_j$ can reach radius $b_j$ only at a low coordinate $-b_j$. The high grid vertices have none and the new interior heads are strictly inside. The outer pins in the one-origin test miss these vertices as well. This is also why a low corner cannot just be counted as a new unobserved vertex.

Conditional on the incoming data, independent Haar vertex rotations at all the nonroot vertices preserve the ordinary and tilted actions, all previous likelihoods, the heads and the fixed charge cut. Given the old field, applying these rotations makes the selected link values independent Haar. To see this expose the rotations in tree order. Each next edge has a new independent endpoint rotation, even with the old field and all earlier rotations fixed. Integrating this invariance identity against any gauge-invariant observable shows that the entire forest is independent of that observable under the incoming law. Hence at **every** history within these readings $p_i=q_i$ and $a_i=0$, including after any number of previous repetitions of the same link. The prediction of the next bit itself need not be fair. This exact vanishing holds for both signs of each head and for every interpolation. It uses gauge invariance of the fixed cut. It need not persist under a trial pin touching a nonroot vertex.

Define $\mathcal E^\circ$ by deleting these forest readings from $\mathcal E$ only in the sum. Their data remain in all histories. The exact number of possibly charged links per box and layer is now
$$
    20h^3+18h^2-4h+1 .
$$
Summing over $b_j=R+1,\ldots,2R$ gives exactly $600R^4+168R^3-72R^2-5R$ links per box by taking the difference of the primitive $40x^4+24x^3-24x^2-5x$ at $2R$ and $R$. Thus the bit count in the remaining sum is $(2400+o(1))n\beta^2 R^{11+\eta}$, since $\sum_{b=R+1}^{2R}(2b-1)^3=(30+o(1))R^4$. The complete experiment has $(3840+o(1))n\beta^2 R^{16}$ bits by summing $4[(2b+1)^4-(2b-1)^4]$ links per layer and four coordinates each. The remaining fraction is $(5/8+o(1))R^{-5+\eta}$. This is an exact use of a gauge forest and the separator in one chronology. No zero price is claimed on subsequent cycle closures.

### The signed comparison theorem

Fix $\lambda,\gamma>0$, the two positive head constants and separation cutoff before the tuple. Say a score passes if on one common success event, of ordinary complement probability at most $C_{n,h,\delta}e^{-\gamma R}$, its restricted exponential at $\lambda$ is bounded by $D^n$ for every sign choice, with $D$ fixed before the tuple. Onsets may depend on the tuple and separation. For the one-origin version the success event is one local event independent of the exterior, its deletion measured under $P$ and the readings, and the restricted integral bounded under **every** $Q_{*,W}$ and its channel. One may include the auxiliary exact layer $2R+1$ solely for the local event as in the earlier §10. It is never used as an incoming observation.

If either $B$ or $U$ passes, then off an additional ordinary deletion $\le C_{n,h,\delta,\eta,\gamma'}e^{-\gamma'R}$ for **any** $0<\gamma'<\gamma$,
$$
              \max_\epsilon |B-U|\le C_{n,c,\eta,\lambda,\gamma} R^{-\eta/4}.
                                                                            \tag{47}
$$
For the one-origin version the maximum includes the supremum over all outer exteriors, on the same record event. Thus either test implies the other at the same $\lambda$ with arbitrarily small slack in the deletion exponent. The new base can be taken as $2D$ after the allowed onset. The estimates allow $\lambda=1$. They do not say that (47) holds at arbitrary histories or without a premise. The deterministic conditional estimates and the precise premise used to get (47) are proved next.

## 6. A local bound at an early prefix

For a regular $s$-round interface record each vector of twice the empirical sign means lies within $1/256$ of the unit sphere. Let $\pi$ be the product measure on the interface given by the direct bit likelihoods there against Haar, normalized one link at a time. Write $y_*$ for the product of the link likelihood maxima. Under every fresh field law irregularity costs at most $8|I_j|e^{-s/(8\cdot512^2)}$ by Hoeffding. This is not a conditional estimate after prescribing the bits.

Here are details of the concentration used below. The negative log likelihood per round in the unit ball has gradient entries $(x_a-w_a)/(4-x_a^2)$ for the empirical vector $w$, with diagonal Hessian between $1/9$ and $1$ by differentiating the two logs. At a unit point within $1/256$ of $w$ the gradient norm is at most $1/(3\cdot256)$. Strong convexity places a spherical minimum within $6/256$ of that point. Its gradient is radial of norm $<1/32$. Taylor with the radial component gives lower and upper bounds $|x-x_*|^2/32$ and $|x-x_*|^2$ on the rise. In chord radius the Haar density is proportional to $r^2\sqrt{1-r^2/4}$. A denominator cap of radius $s^{-1/2}$ and Gaussian integration give $\pi_e e^{s|x-x_*|^2/64}\le C$. For a function with separate chord Lipschitz constants $L_e$ it follows that
$$
 \log\pi e^{t(g-\pi g)}\le t^2 v(g),\qquad
 v(g)=C s^{-1}\sum_e L_e^2.                                                \tag{48}
$$
Indeed the difference of two independent copies at one link is symmetric and has bounded exponential of its square divided by $256 L_e^2/s$. Expand in even powers, using $(2k)!\ge(k!)^2$, then use Jensen against the second copy. Iterate on independent links by exposing their conditional means. The zero Lipschitz case is constant.

The actual posterior is $\nu=e^W\pi/\pi e^W$ with $L_e(W)\le12\beta$. All other links are integrated with their observations and the chosen outer law. Six faces change by at most twice the chord each. This pointwise ratio bound survives integration. Similarly $L_e(f_{jt})\le24\beta$ by comparing the two interior log integrals, for every $t$. No bulk source factor was bounded by its range. Write $v_0=C_n R^{-4-\eta}$, so $v(W),v(f_{jt})\le v_0$. Useful consequences are
$$
 \begin{aligned}
 \nu(A)&\le e^{2v(W)}\pi(A)^{1/2},\\
 |\nu g-\pi g|&\le4\sqrt{v(W)v(g)},\\
 |\log\nu e^g-\pi g|&\le2(v(W)+v(g)),\\
 \log\nu e^{t(g-\nu g)}&\le C(v(W)+t^2 v(g)).
 \end{aligned}                                                            \tag{49}
$$
Use Cauchy and Jensen for the first inequality. For the second, the entropy of $\nu$ relative to $\pi$ is at most $4v(W)$ by convexity of the log partition at 1 and 2. Apply the entropy inequality with both signs and optimize. For the third use Cauchy above and Jensen with the second below. Apply it also to $tg$ and shift the mean using the second to get the fourth. All these statements hold at **every** regular entrance regardless of the old exterior information. They apply again at completion with $s_f$ and the corresponding new reference.

Fix a large $A$ independent of $R$. Use the cap
$$
   \mathcal C_s=\{y:\max_e |y_e-y_{*,e}|\le D_A\sqrt{R/s}\}.
$$
Taking $D_A$ sufficiently large gives both $\pi(\mathcal C_s^c),\nu(\mathcal C_s^c)\le e^{-AR}$ eventually by (48) or the radial bound and (49). All uses below may take $A$ as large as needed. A larger $A$ changes constants only. The same construction works at $s_f$.

### Interpolation using the projected site itself

Set $a=\eta/4$, $\rho=\beta^{-1}R^{-a}$ and take an integer $k\ge 40/\eta+4$. Fix one layer, sign and weight. Write $G(y)=\omega_j M_j(y)$ and $d_j=|I_j|$. There is a deterministic list $\mathcal D_j$ of at most $C_k(1+d_j)^k$ left translations, each supported on at most $k$ links by angles at most $C_k\rho$, including the identity, with the following property. If at **one** $y\in\mathcal C_s$
$$
                  \max_{\tau\in\mathcal D_j}|G(\tau y)|\le T,                \tag{50}
$$
then throughout this cap $G$ has separate Lipschitz constants at most
$$
                  C_{n,c,k}\,\beta R^a(1+T).                                \tag{51}
$$
The same lemma holds at the full cap. This is a condition on a function of an exact interface, independent of any incoming record or exterior.

Here is a proof. Use charts $y'_e=\exp(v_e)y_e$ with three real coordinates per link on a fixed small ball. All mixed coordinate derivatives of $G$ of order $l\le k$ have absolute value at most $C_{l,n,c}\beta^l R^5$. Indeed each positive-order derivative of the log unnormalized interior weight involves at most the six faces meeting its first differentiated link, with bounded word derivatives. Differentiate the numerator and denominator of the conditional mean, bounding the differentiated positive weight by $C_l\beta^l$ times itself. Apply the product rule to the quotient times its denominator, inducting on the order and using $|X|\le C_{n,c}R^5$. This works uniformly in the remaining volume.

At the chart origin restrict to any subset of at most $k$ scalar coordinates. Take translations with coordinate values $\rho i$, $0\le i<k$, in this subset and zero elsewhere. Their union gives the stated list. The Taylor polynomial through degree $k-1$, rescaled by $\rho$, has values bounded there by $T+C_{n,c,k}R^5(\beta\rho)^k\le T+C_{n,c,k}$. Tensor interpolation on the fixed grid bounds every coefficient by $C_{n,c,k}(1+T)$, since the one-variable Vandermonde matrix is invertible. Every derivative of order $l<k$ at the origin therefore costs at most $C_{n,c,k}(1+T)\rho^{-l}$, including mixed derivatives.

For any point in the cap the chart $\ell^1$ distance from the witness is at most
$$
       C d_j D_A\sqrt{R/s}\le C_{n,A}\beta^{-1}R^{-\eta/2}=o(\rho).
$$
Taylor expand each first derivative through order $k-2$. The sum at order $l$ costs at most $C_{n,c,k}(1+T)\rho^{-1}(\|v\|_1/\rho)^l$. The remainder costs at most $C_{n,c,k}\beta R^5(\beta\|v\|_1)^{k-1}$. The choice of $k$ makes this bounded by (51). The bounds also apply along the straight chart segments between cap points by the same distance estimate. Local chart distances are comparable with chords by the explicit spherical exponential and its smooth inverse at zero. This proves (51), including the joint bound in the sum of chord distances. The proof pays a polynomial count only in a probability estimate, never as an exponential multiplier in the signed moment.

When (50) holds, extend the restriction of $G$ from the closed cap by the infimum of its values plus (51) times the sum of chord distances to the cap point. Clip the result to $[-C_{n,c}R^5,C_{n,c}R^5]$. Denote this function by $\widetilde G$. It agrees on the cap and satisfies (51) everywhere by the triangle inequality. Its variance parameter from (48) obeys
$$
            v_T=C_{n,c,k}(1+T)^2 R^{-4-\eta/2}.                              \tag{52}
$$
Here and below constants can also depend on the fixed cap parameter. Only the *auxiliary estimate* is extended and clipped. Neither likelihood nor score is altered.

## 7. Obtaining the witness from either signed test

Only in this section and the next do we use a successful signed test. Work under the original joint ordinary law of field and noise. For the one-origin case reveal the actual outer exterior $W$ at time zero, so the conditional experiment starts at $Q_{*,W}$. An assumed restricted supremum bound implies the needed integrated restricted bound by averaging. The optional auxiliary exact layer is never in the predictive filtration. A success event can use it, since the only martingale involving that event below is its conditional probability.

For either selected sum (all bits, or early bits), let $U_i$ be the score through bit $i$ starting with the constant in (45). At an ordinary parent let $p,q$ be the plus probabilities under (43) at 0 and 1, respectively. The likelihood ratio jumps by $q/p$ or $(1-q)/(1-p)$. Hence $U_i$ is a submartingale, with selected drift $\omega D_{\rm KL}(p\Vert q)\ge0$. Further, $\exp(\sum_{\rm selected}\omega\Delta F_1)$ is a supermartingale from one, since raising an ordinary mean-one likelihood increment to a power in $[0,1]$ gives mean at most one. Selection is deterministic. These statements use the full filtration, including every uncharged observation.

Let the assumed good event be $\mathcal G$. All terminal and partial scores have deterministic absolute value bounded by $C_{n,c}R^6$, by the endpoint telescopes in each layer and the ranges of $X,S$. Except with probability at most $R^9 P(\mathcal G^c)$ the conditional probability of failure at every prefix is at most $R^{-9}$ by the nonnegative martingale maximal inequality. Except with probability $D^n e^{-A R}$ the conditional mean of $1_{\mathcal G} e^{\lambda U_{\rm end}}$ never exceeds $e^{A R}$. Both claims follow by stopping at the first crossing and using the terminal expectation. On their intersection
$$
 U_i\le E[U_{\rm end}\mid h_i]\le C_{\lambda,A} R
$$
eventually. For the last inequality use conditional Jensen on $\mathcal G$ divided by its conditional mass, then the polynomial bound on its complement. The selected log sum never exceeds $A R$ except with probability $e^{-AR}$ by the supermartingale. Since $b-\log P^o e^S\ge0$, we conclude simultaneously for all prefixes that
$$
          \left|m(\varnothing)+
                    \sum_{\rm selected,\ l\le i}\omega_{j(l)}\Delta m_l\right|
                      \le C_{\lambda,A} R .                                \tag{53}
$$
The other side follows by using the globally reversed sign vector. This reverses the site mean exactly at the *same* ordinary parent. It does not reverse the log partition, so a separate supermartingale was used for that sign. Union over the finite sign list. Constants in the exceptional prefactor may depend on the tuple.

Set $Z=\max_{j,\epsilon}|\omega_j M_j(I_j)|$ on the true ordinary field and $p_T=P(Z>T)$. The following implication is the main point of the argument. For suitable constants independent of $R$,
$$
 \begin{aligned}
 T'&=C_1 R+C_2(1+T)R^{-1/2-\eta/4},\\
 p_{T'}&\le C R^{C_k}\big[p_T+P(\mathcal G^c)+e^{-A R}\big].                \tag{54}
 \end{aligned}
$$
Here $A$ can be chosen larger than $\gamma+2$ by increasing auxiliary constants. We prove it without conditioning on future success.

For each layer the exact ordinary interface marginal has log change bounded by $12\beta$ times the sum of individual chord changes, by integrating the Wilson weight over the complement. Each translation in (50) has Haar Jacobian one and costs at most $e^{C_k\beta\rho}\le e^{C_k}$. Thus except on probability $C R^{C_k}p_T$ every true interface serves as a witness for (50), for all signs. The true values lie in both their early and full caps off $C R e^{-AR}$ plus irregularity, by (49) in the actual ordinary posterior. No density ratio for the altered *bit likelihood* is taken. The shifts are applied to an unconditional field event before the record is used.

The existence of a witness in a cap is a function of that prefix, with no access to the future. For each regular prefix with a witness, (48)–(52) give
$$
  |\omega_j m(h_j^d)-\omega_j M_j(I_j)|\le
   C_A\sqrt{R v_T}+C_{n,c}R^5 e^{-A R}
   \quad(d=s,f) .                                                         \tag{55}
$$
This holds outside conditional probability $O(e^{-A R})$ at the indicated endpoint, increasing constants as necessary. Indeed use the centered exponential in (49) for the extension, then account for its cap complement in probability and in the conditional mean. The $s_f$ proxy is at most (52). When a witness does not exist we simply charge the preceding unconditional failure estimate. This is a conditional probability bound followed by averaging, with no use of a future-dependent cutoff in the tilt.

For a decreasing positive weight sequence $w_i$ and $T_i=w_0 m_0+\sum_{l\le i}w_l(m_l-m_{l-1})$, one has
$|w_i m_i|\le2\max_{l\le i}|T_l|$. Indeed $T_i-w_i m_i$ is the convex combination of $T_{i-1}-w_{i-1}m_{i-1}$ and $T_{i-1}$ with coefficients $w_i/w_{i-1}$ and its complement. Start with $w_0=1$. Restore the unselected site increments in (53) up to an early endpoint. If the assumed score was $U$, their sum is a sum of earlier late differences, each bounded by twice (55). If it was $B$ there are no missing differences. For the decreasing-weight argument when starting with $U$, take the sequence of *early and full endpoints* with the same weight repeated twice for each layer. No within-late supremum is required. Apply the bound, then (55) once more to get the true weighted mean. Since $R\sqrt{R v_T}\le C(1+T)R^{-1/2-\eta/4}$, this proves (54).

Start at $T_0=C_{n,c}R^5$, with $p_{T_0}=0$. Iterate (54) nine times. The affine slope is at most $1/2$ eventually and its ninth power times $T_0$ is $O(R^{1/2})$. The accumulated intercept is $O(R)$. Each loss in probability is polynomial, with a fixed total degree. We have proved
$$
 P(Z>C_3R)\le C R^{C'_k}[P(\mathcal G^c)+e^{-A R}].                       \tag{56}
$$
In particular at every measured entrance there is a witness with $T=C_3R$ simultaneously, outside a deletion of the same form with a possibly larger polynomial. This use of fixed many iterations explains the arbitrarily small loss in the deletion exponent. An ordinary deletion $e^{-\gamma R}$ cannot simply be converted to a conditional statement at all parents.

## 8. Summing the late increments at fixed exponential rate

A direct sum of the pointwise errors in (55) would now cost $O(R^{1/2-\eta/4})$. The site differences in (46) have a martingale structure, and this extra square root can be saved.

At each early endpoint use its extension with $T=C_3R$ if regular with a witness. Use zero otherwise. This rule is measurable at that endpoint. For instance each layer has a finite record set, and (50) tests the minimum of a continuous function on a compact cap. Write the resulting function as $g_j$, already weighted by $\omega_j$. Use the martingale difference
$$
        D_j=E[g_j(I_j)\mid h_j^f]-E[g_j(I_j)\mid h_j^s].
$$
The expectations use the actual ordinary start, including the actual exterior if revealed. By conditional Jensen and (49), for all real $t$ at every early endpoint
$$
       \log E[e^{tD_j}\mid h_j^s]\le C(v_0+t^2 v_T).
$$
Here $v_T\le C R^{-2-\eta/2}$. Iterating over completed layers gives a log bound $C R v_0+C t^2 R v_T$ for their sum. Thus except with probability $2e^{-AR}$ its magnitude is at most $C_A R\sqrt{v_T}\le C_A R^{-\eta/4}$ by optimizing in $t$. The comparison to the real site difference is exact up to the two conditional means of $G-g_j$. On a successful entrance the first is bounded by $C R^5e^{-A'R}$ and the conditional expectation of the absolute second is bounded by the same number by the tower property. Take $A'>2A+2$ for cap tails and use Markov at $e^{-A R}$. Union over $R$ layers, adding the failure probability of (56) and the witness comparison. This proves the required site bound without stopping an original posterior at a future success flag.

For the log part at either endpoint, (48)–(49) give
$$
 \left|\log Z_t(h_j^d)-f_{jt}(I_j)\right|
          \le C_A(\sqrt{R v_0}+v_0),\qquad d=s,f,                            \tag{57}
$$
except with ordinary probability $O(e^{-A R})$ plus irregularity. This uses $\log\nu e^{f_{jt}}$ including its normalization. Both functions have $t$-Lipschitz constants at most $\|S\|_\infty=O_{n,c}(R^5)$, so a mesh of spacing $R^{-10}$ and a union bound suffice simultaneously for $0\le t\le1$. Their total late difference costs $O(R^{-1/2-\eta/2})$. This proves (47) for the joint case and the sampled outer exterior.

**One common outer event.** At a fixed regular endpoint with a witness, the same $\pi$, cap, extension and exact functions work for every outer $W$. Each posterior is a different tilt of $\pi$ with the same bound $v_0$. By (49) their weighted means differ by at most $8\sqrt{v_0 v_T}+C R^5e^{-A'R}$ and their log partitions by at most $8v_0$. The starting constants in (45) cancel from (46). Summing these endpoint comparisons gives $O(R^{-2-3\eta/4}+R^{-3-\eta})$ plus a negligible term, uniformly in $W$. Combined with the sampled bound this controls $\sup_W |B^W-U^W|$ in ordinary probability. The event defined by this supremum is a function of the local record alone, with no reference to the sampled $W$. One may use compactness and continuity of the finite-volume integrals or simply the finiteness of the record space for measurability. Intersect the original event with this event before taking any outer supremum of restricted exponentials. This proves the local assertion without transferring the probability of a deletion to a worst exterior.

The proof is uniform in $N$ above the geometry threshold. On the physical schedule the error at $\eta=1$ is $O_\delta(2^{-m/4})=R^{-1/4}O(1)$ and the deletion is $O_{n,h,\delta}(e^{-\gamma'R})$. The early sum then has at most $8\cdot2304\, n\beta^2 R^{12}$ scalar readings. General fixed $\eta$ gives $O_n(R^{11+\eta}\log^2 R)$ at fixed separation and error $O(R^{-\eta/4})$. The fraction charged is $O(R^{-5+\eta})$. This is a reduction of the inequality to be proved, with no savings claimed in the number of predictions needed to compute it exactly.

## 9. Hard cut, restarts and normalizers

For the fixed annular charge cut of the earlier §9 take $k=\lfloor R/8\rfloor$, $v=6k^4$, $C_*=8+6\log 50$. In each base annulus $R+1$ through $2R-1$ take the contained translates of the side-$k$ cube including its high wall. Sum the six $D$ at each base in its smaller $k^4$ cube. Let $G^-$ require all sums at most $48(C_*/6+4)v/\beta$ and $G^+$ twice this. By the joint moment of 1690, each lower failure has ordinary probability at most $e^{-4v}$ for $4\mid N$, $0\le\beta\le N$, as holds eventually.

At a fixed local record freeze links based outside a test cube. Likelihood factors of the inside links are identical for every choice of outside values, including at a partially measured block. No source reads them. Only crossing faces can change the conditional action, at most $6[(k+3)^4-(k-1)^4]$. Each costs at most $4\beta$ in the log and normalization doubles it. Thus an inside event has probabilities comparable by
$$
 \exp(a_c),\qquad a_c=48\beta[(k+3)^4-(k-1)^4]=o(v)
$$
between any two such outsides at the same record. Mixing over exterior laws preserves the comparison, even under the simultaneous tilt and uniformly for every outer $W$. The ordinary conditional expected number of lower failures, evaluated under the global ordinary law and record, is a nonnegative martingale. Its probability of ever exceeding $e^{-v-a_c}$ is at most $n(4R+1)^4e^{-3v+a_c}$. On the complementary record event every visited upper-cut failure probability is at most $e^{-v}$ under all these laws, including at the empty start. This comparison is valid for a local one-origin record with the global marginal as the reference.

If $C=G^+$ is imposed as a fixed initial restriction, the conditional log $Z_t$ changes by $\log[P^o_{t,h}(C)/P^o_{0,h}(C)]$ and $F_t$ by
$$
 \log\frac{P^o_{t,h}(C)P^o(C)}
          {P^o_{0,h}(C)P^o_{t,\varnothing}(C)}.                             \tag{58}
$$
The latter is bounded in absolute value by $-2\log(1-e^{-v})$. The supremum defining $b_u$ changes by at most the uniform change of its log integrals. The ordinary site mean changes by at most $\operatorname{osc}(X)e^{-v}$. Hence the scores in (45), including the initial value and every endpoint used in the early sum, move by $O_{n,c}(R^6 e^{-v})$. If both children of a visited parent are needed, their failure bounds are at most $4e^{-v}$ by the minimum branch probability $1/4$. The changes of the bit probabilities and conditional site contrasts are therefore $O((1+\|X\|_\infty)e^{-v})$ on this event. In a restricted exponential with the cut also affecting the sampling law, its record density relative to the old start is $P^o_{0,h}(C)/P^o(C)$, uniformly near one here. The same comparison for an event including the auxiliary layer holds by conditioning additionally on that exact layer in the cube argument, since it is outside the cubes. Ordinary marginal deletion measured before imposing the cut is retained throughout. This establishes transfer by intersection in either direction. It avoids differentiating a hard indicator.

For values of a moving cut under a bounded number $m_0$ of fixed trial substitutions away from the source, each cube charge changes by at most $24m_0$. For large $R$ a trial failure of $G^+$ implies a pretrial failure of $G^-$. Conditional laws of the other links given the trial values compare by $e^{48m_0\beta}$ since direct likelihoods on the substituted links cancel and all changed faces have bounded log oscillation. Integrating against the pretrial marginal gives an upper failure bound $e^{48m_0\beta-v}$ on the good records. No moving-indicator derivative or unrestricted exchange of histories is used.

The every-history parts are (43), the conditional identities, the regular-prefix estimates (48)–(49), the deterministic witness implication and the conditional exponential bound for the auxiliary differences. After an arbitrary incoming prefix, leave the current incomplete layer intact. The same proof for wholly fresh subsequent layers works under the actual incoming ordinary law **if** the corresponding successful signed bound with that start is available, using $m_{\rm in}$ and the actual incoming partition as in (45). For example with a normalized continuation take $b=\log Z_1(h_{\rm in})$. Past evidence is outside those interfaces, so the translation comparisons still hold. The old value of the score is not bounded by this restart. Conditioning a global deletion on a parent of probability $p$ can cost $1/p$. Neither (56) nor (47) supplies a uniform estimate after every possible bit string.

### Passage to and from the exact endpoints

For clarity, the full noisy score still tests the original exact field quantity. Let $B_{\rm ex}=R^{-1}\sum_j(M_j+b-f_{j1})$ on the true interfaces. For any full regular record, at either start, write $\pi_{\rm all}$ for the product of the full interface references over $j$. Its marginals are exactly the references used at completion. The actual terminal posterior has log tilt over this product with individual Lipschitz constants $12\beta$, all other bits included. One can also condition that terminal posterior on the exact layer of radius $2R+1$ at the one-origin start. This layer is exterior to all interfaces. It is not used to compute $B$.

The direct separate constants of $M_j,f_{j1}$ are at most $C_c\beta R^5,24\beta$. Thus at completion their proxies are $C_c nR$ and $C nR^{-9}$, with $C nR^{-9}$ for the posterior tilt. Comparing each endpoint to its reference by (49) gives $|B-\pi_{\rm all} B_{\rm ex}|\le C_c nR^{-4}$. Because the averaged terms use disjoint interfaces, $v(B_{\rm ex})\le C_c n$ with the factor $R^{-2}$ from the average, and $v(W_{\rm all})\le C nR^{-8}$. By Cauchy, (48) and Jensen in the normalizer, for either sign of $t=\lambda$,
$$
   \log E[e^{t(B_{\rm ex}-B)}\mid\text{full record}]
                 \le C_{c,\lambda} n .                                      \tag{58a}
$$
The same holds with the optional auxiliary layer, as the common reference stays the same. This argument is independent of the new comparison (47).

Given a good field event, retain regular records where its conditional probability is at least $1/2$. The loss is at most twice the original loss plus irregularity. At a local start with arbitrary outer-local event, use the auxiliary exact layer for this selection. Given that layer the remaining inside posterior is independent of $W$ by the crossing-face geometry, so this is one event. By conditional Cauchy applied to $1_{\rm good}e^{\lambda(B_{\rm ex}-B)/2}$ and $e^{-\lambda(B_{\rm ex}-B)/2}$, (58a) at the negative sign transfers the restricted integral to the noisy score, at cost $4e^{C_{c,\lambda} n}$. Conversely keep fields having channel probability at least half of the regular good record event, with the auxiliary layer if used taken from the field. The ordinary loss at most doubles including irregularity. Multiply the joint integral with the record indicator by two and use (58a) at the positive sign. All comparisons are uniform in the outer exterior, with the same $b_u$. This establishes the link to the exact joint test and to the stronger one-origin test separately. For a fixed charge cut first use (58) and the same cube comparison with the exact exterior at the respective endpoints, excluding the analogous ordinary failure event by the conditional expectation bound. An exact interface or exterior in this last comparison can include links inside the charge cube. In that case fix those links at the same values on both sides and integrate the remaining cube variables. For the uniform outer comparison the held outer field is outside the charge cubes. The normalized site error and the log error use the same loss estimates as above.

## 10. The precise early inequality and rates

For bit $i$ at ordinary parent $h$, write $Y$ for the plus indicator and $g$ for its queried quaternion coordinate. Use
$$
 p_i=\tfrac12+P^o_{0,h}g/4,\quad q_i=\tfrac12+P^o_{1,h}g/4,\quad
 a_i=\frac{\operatorname{Cov}_{P^o_{0,h}}(X,g)}{4p_i(1-p_i)},\quad
 l_i=\operatorname{logit}q_i-\operatorname{logit}p_i,\quad
 k_i=D_{\rm KL}(p_i\Vert q_i).
$$
Binary regression gives $\Delta m_i=a_i(Y-p_i)$. The two log likelihood values give $\Delta F_{1,i}=-k_i+l_i(Y-p_i)$. Thus the selected increment is $\omega_i[k_i+(a_i-l_i)(Y-p_i)]$ with $\omega_i$ denoting the layer weight. No individual bound on $|a_i|+|l_i|$ is substituted.

For the joint test the starting term is zero. With $E_0$ the ordinary record integral, $H$ a terminal density and $r_i$ the predictive plus probability under $H$, the following is the remaining sufficient inequality at fixed $\lambda$ for (33):
$$
 \boxed{
 \sup_{0\le H\le e^{\kappa R},\ E_0 H=1}
 \left\{\lambda E_H\sum_{i\in\mathcal E^\circ}
        \omega_i[k_i+(a_i-l_i)(r_i-p_i)]
       -\sum_{i\ {\rm all}}E_H D_{\rm KL}(r_i\Vert p_i)\right\}
          \le C n .}                                                       \tag{59}
$$
Here $\mathcal E^\circ$ is the first (44) readings per interface coordinate less the forest of §5, common to all signs, and every prefix uses the full schedule. Take $\kappa>\gamma$ for sufficiency at a requested deletion exponent $\gamma$. Constants are fixed before the tuple and separation. The single-origin sufficient version uses the common restricted integral of $e^{\lambda U}$ with the entire initial term in (45) and $\sup_W$ as in §5. Taking the saturation sets separately for each exterior would miss that quantifier.

Indeed the quantity in braces equals $E_H[\lambda U-\log H]$ by conditioning on each parent and the entropy chain rule for the **whole** tree. For sufficiency normalize $H=\min(e^{\kappa R},e^{\lambda U}/z)$, possible by continuity. Then $\lambda U-\log H\ge\log z$, so $z\le e^{Cn}$. Discard the saturated set, of mass at most $e^{-\kappa R}$, and intersect over signs. Now apply (47). Conversely if $B$ passes at $\gamma$, apply (47) at any $\gamma'$ strictly between $\kappa$ and $\gamma$. For $H$ in (59), the excluded mass under $H$ is at most $C e^{-(\gamma'-\kappa)R}$. On the good event Jensen under its normalized $H$ law bounds the contribution by its mass times the log of the restricted moment minus its mass times the log of that mass. On the bad event bound $\lambda U$ by its polynomial range and use the entropy lower bound on that part, costing at most its binary entropy contribution. The sum of the two entropy losses is at most $\log 2$. This proves necessity for $\kappa<\gamma$. It also justifies transfer of the fixed-cut version by the common-event proof of §9.

Two quantitative diagnostics follow.

* Taking $H=1$ requires $E_0\sum_{\mathcal E^\circ}\omega_i k_i=O(n)$ at fixed rate. The full unweighted entropy has the upper bound $C n\beta R^3$ by the surface estimate below. On an ordinary event of probability $p\ge e^{-\kappa R}$ use $H=1_{\rm event}/p$ in (59). The allowance for its signed mean is $(Cn+\log(1/p))/\lambda$. Even a lower probability $e^{-432\beta-O(\log\beta)}$ as in the noisy-star example in the earlier paper is much too large for deletion. The allowance is $O_{n,\lambda}(\beta+\log\beta)$. The actual positive response still needs a bound. The early formation of such a record is included in (59).
* Independently of having proved any fixed-rate estimate, (54)–(56) give a way to falsify **both** proposed tests. If along a sequence, at fixed data, $P(Z>C R)$ is larger than every polynomial times $e^{-\gamma R}$ for every fixed $C$ (for example it is $e^{-o(R)}$), neither signed test can pass with that deletion exponent. A large local face charge or raw site variance does not verify this premise. It is a criterion on the weighted projected response.

### A rate with no successful-test premise

There is a direct unconditional joint estimate, including the new early sum,
$$
    E_0 e^{\lambda_R|U|}\le e^{(C_*+2)n},\qquad
    \lambda_R=\frac{\beta}{384 d\max_i |u_i|}
       =\frac{\min_i c_{h_i}}{768}\frac{\beta}{R^5}(1+O(R^{-1})).           \tag{60}
$$
This rate is $\Theta_\delta((\log R)R^{-5})$. It is also available for the full score. The proof below does not use (59).

At any record $|\log Z_t(h)-\log P e^{tS}|\le C n\beta R^3$ for the joint start. Freeze the exterior of the radius-$R$ balls. Comparing two exteriors changes at most $6[(2R+3)^4-(2R-1)^4]$ crossing faces per box with a log cost at most $4\beta$ each, doubled for normalization. Integrate the positive interior source and mix over exteriors. All observations are exterior. This also bounds the terminal reverse KL by taking the negative ordinary mean at $t=1$. For each site,
$|E_h|\le8D_{01}+4D_{kl}+4D_{kl}^{\rm shifted}$ by $|\operatorname{Im}U|^2\le D(U)$ and the square inequality. Root 1690 gives $P e^{(\beta/384)\sum_i|\psi_{h_i}(z_i)|}\le e^{C_* n}$ since the at most $3n$ distinct faces cost at most $C_* n/2$ in the log and Jensen pays the same for centering. Conditional Jensen then averaging the $R$ endpoints gives $E_0 e^{\lambda_R |B|}\le e^{(C_*+o(1))n}$.

For the raw late site sum use (48)–(49) on the unextended $\omega_j M_j$ at every regular entrance. The direct derivative bound for one link is $C_c\beta R^5$ since only its own box contributes. Thus its variance parameter is at most $C_c n R^{6-\eta}$. Use the martingale argument of §8 with this function on regular entrances and zero otherwise. It gives outside the irregular records
$$
 P\left(\left|\sum_j\omega_j(m(h_j^f)-m(h_j^s))\right|> n\beta R^4,\
             \text{all entrances regular}\right)
        \le 2 e^{-c_c n\beta^2 R^{1+\eta}}
$$
eventually, by optimizing the exponential with sum of proxies $C_c n R^{7-\eta}$. The late logs cost at most $C n\beta R^4$ deterministically by the surface comparison. On this good event the scaled shift is $O_c(n\beta^2/R)=o(n)$. On the complement the deterministic score ceiling costs only $e^{C_c n\beta R}$ after scaling, dominated by the displayed tail and the irregularity bound. This proves (60), after an allowed onset. For a fixed exterior the ordinary joint moment of 1690 cannot simply be inserted. The same deterministic score ceiling alone would give a smaller rate of order $R^{-6}$ for $U$ there. No claim of a uniform fixed-rate restricted moment is made.

The more favorable projected-head input used conditionally in the earlier (32) can likewise be used for the late comparison whenever its stated joint moment is available, since the same tail dominates a fixed power of $\log R$ times the scaled ceiling. It is unnecessary for (60).

## 11. What remains

For the ordinary ladder the exact local target is (36) with the actual allowable resampling geometry and $q$, plus the other recursion hypotheses of 2912. Equations (41)–(42) rule out a shrinking-cutoff class even at flat retained data. They leave open a fixed-cutoff upper estimate at compatible rates. For the physical observations the unpaid term is (59), or the single-origin common-event version with $b_u$ and the supremum. The early tests retain every original tilted prediction. No result here bounds (59) by $Cn$ at a fixed positive rate, establishes pointwise anisotropy or the tower curl floor, or proves the continuum conclusion.

The companion file ProjectedInterface4D.lean contains only finite algebra for (40), the probability rearrangement of (41), the prefix summation in §7, the signed binary identity in §10 the affine iteration, and the polynomial counts in §5. It has no imported III root. The exact mixture, angular disintegration, Wilson geometry, posterior comparisons and probabilistic arguments are proofs on paper. See the companion check log for what was run and which changed conclusions were rejected.
