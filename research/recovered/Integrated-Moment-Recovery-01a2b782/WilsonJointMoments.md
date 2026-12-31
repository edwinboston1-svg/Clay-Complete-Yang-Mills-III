# Joint Wilson moments on separated physical balls

27 December 2026 · continuation of Integrated Moment Proofs · paper argument

This note uses [Keeping the distance in the Wilson contraction](WilsonSeparatedContacts.md), denoted by D, and its conventions for the ordinary four-dimensional periodic SU(2) law. The inputs numbered P, O, S and C are the [projected-heads](originals/III-WilsonProjectedHeads.md), [ordinary-cell](originals/III-OrdinaryWilsonCell.md), [signed-shell](originals/III-WilsonSignedShell.md) and [closing-plaquette](originals/III-WilsonClosingMoments.md) papers. The main new step is to estimate one projected factor in the presence of an arbitrary nonnegative exterior weight, then eliminate these weights one chart at a time. All mixed estimates use the original Wilson partition function. This proof has not been checked in Lean.

## 1. Result

Choose the physical spacing, radii and separated placements of P §1. In particular $R=\lfloor\delta/(16a_m)\rfloor$, the center distances exceed $4R+4$ eventually, and $R$ dominates every fixed power of $\beta$. Use the size and paired-current hypotheses of C §3.1. At each slot let $A_i$ be the centered prediction at any one radius in $[R,2R)$ or its annulus average. Use either head, with either sign, or the ordinary 24-face cell. Set
$$
 d_i=59/26\quad\text{for a head},\qquad d_i=131/65\quad\text{for the cell}.
$$
There is an absolute $K$ such that for any list and any real $p_i\ge1$,
$$
 P\prod_{i=1}^n |A_i|^{p_i}
 \ \le\ \prod_{i=1}^n\left[K(p_i/\beta)^{d_i}\right]^{p_i}.             \tag{J1}
$$
The chart and separation requirements apply to the whole list. Repetition of labels is allowed. Repeating the same center in this estimate is not allowed.

Consequently there is a fixed $\eta>0$ for which
$$
 P\exp\left(\eta\beta\sum_i |A_i|^{1/d_i}\right)\le 2^n.                \tag{J2}
$$
For every fixed rate $\tau$ and $b<1$, the same upper bound holds for
$P\exp(|\tau|\beta^b\sum_i\sqrt{|A_i|})$
after a coupling threshold depending on $\tau,b$ alone in addition to the geometric and source conditions. Thus the scales $5/6$ and $17/20$ in the original tuple question need no power of the tuple length in the coupling threshold here. The base is uniform. Equation (J2) still has $\beta$ where the physical problem requires a power of $R$. Section 6 quantifies that gap.

## 2. Simultaneous elementary estimates

Within each ball use a chart of radius at most $L_{\max}=\beta^{33/130}$, allowing a fixed multiple of this radius for auxiliary estimates. The different enlarged charts have no common vertices or neighboring action faces. Below, a **reading** is one of the following nonnegative functions supported in its own enlarged chart.

* A face chord $|U_f-1|$.
* A paired vector length $s^2|Y(w)|$ of O (5), diameter $Cs$, weights bounded by $Cs^{-4}$. The finite filter shifts in D are included by a fixed enlargement. Strip the common rotation from its length.
* An absolute force $|\sum_e b_e v\cdot J_e|$ with deterministic real $b$, $\sum b_e^2\le1$, and one fixed unit color $v$ in the common tree. Here $J$ is the action derivative of S (2).

For a choice of one reading $Z_i$ in each of any subset of charts, and orders $u_i\ge1$,
$$
 P\prod Z_i^{u_i}\le\prod(C\sqrt{u_i/\beta})^{u_i}.                   \tag{J3}
$$
Indeed $P\exp(c\beta\sum Z_i^2)\le C_1^{\#\text{charts}}$ suffices by maximizing $x^u e^{-c\beta x^2}$. For distinct faces this is P (5). For the paired readings it follows from O (15), using $\sum s_i^4\|w_i\|_2^2$ with separate test coefficients as follows. In a common ordered plane the slice trees are disjoint forests and each chart's axis can be rotated separately. The squared weights in the simultaneous Laplace bound are at most $C\sum_i |z_i|^2$ when each chart uses $z_i s_i^2$. The same triangular Haar-preservation argument as in O §3 applies at unequal scales. Integrate the resulting bound against independent centered Gaussian **test coefficients** of sufficiently small fixed variance. There is one volume surcharge bounded by $e$ by the size condition. Split by the finite set of oriented planes if necessary.

For the force, take $B=\sum b_e v\cdot J_e$ and $\mathcal V=\sum b_e D_{e,v}$, combining all disjoint charts with arbitrary real multipliers on their coefficient lists. The derivative uses the same $v$ throughout each chart. The divergence is zero by S (2). For any two edges in one chart,
$$
 |D_{e,v}(v\cdot J_f)|\le C\,1_{\{e,f\ \mathrm{in\ a\ common\ face}\}}. \tag{J4}
$$
To check it, express $v\cdot J_f$ in the original links by inserting $g_{\mathrm{base}(f)}^{-1}v g_{\mathrm{base}(f)}$ in each incident trace. Differentiating that axis gives zero. The derivative of the tree path is zero or left multiplication by $\pm v$ at the root, and $[v,v]=0$. The remaining derivative acts only on the incident face word, with a bounded number of unit insertions. This includes $e=f$. The bounded incidence degree and $2|xy|\le x^2+y^2$ give $|\mathcal V B|\le C\sum b_e^2$. Different charts contribute no mixed derivatives. With $M(\lambda)=P e^{\lambda B}$, integration by parts gives
$$
 M'(\lambda)=\frac{\lambda}{2\beta} P[e^{\lambda B}\mathcal V B].
$$
Integrating for both signs yields $\log M(\lambda)\le C\lambda^2\sum b_e^2/\beta$. The same Gaussian integration proves the required joint square estimate. Combine the three families by Hölder at a fixed number of groups. This proves (J3), with no dependence on the number of charts in the constant.

## 3. A straight strip in every chart

D uses $\sqrt L\,t$ for a framed-link deviation. The one-chart moment inequality for a transported strip does not on its own give that bound for products over many charts. Here is a derivation from (J3).

In a chart take $t=\sqrt{p/\beta}$ and $2\le L\le t^{-33/65}$. Extend the same coordinate frame to a fixed multiple of $L$ for this paragraph. For any fixed $b_0\ge1$ a further choice is admissible in (J3) for $u_i=b_0 p_i$ with a constant depending on $b_0$. Take
$$
 Z_i=|V_{e_i}-1|/\sqrt{L_i}.                                          \tag{J5}
$$
We prove a deterministic domination useful for mixed moments. Divide every elementary reading by $t$. A positive weighted sum of products of at most two such normalized readings, with bounded total coefficient, will be called a majorant here. Constants are allowed. Averages over fixed lists with nonnegative deterministic weights preserve this form. Different terms can use different locations. Across charts such majorants have product moments at orders $b_0p_i$ bounded by $C_{b_0}^{\sum p_i}$, by convexity in the finite sums and Cauchy–Schwarz between the first and second readings, applying (J3) to each list. For missing factors insert 1.

Consider one straight signed strip of at most $CL$ faces in the common frame. For its linear sum smooth every face by the same dyadic $s\asymp L^{1/3}$ using D §1. The smoothed vector at each base is a rotated paired reading with weights modified by the six-term filter, plus a weight error and a rotation error. After division by $t$, the paired part costs $Cs^{-2}$ times a majorant and the weight error $Cs^{-6}$ times a majorant. The rotation error is bounded by telescoping the path word of $O(s)$ common links once. Each link deviation is bounded by the sum of $O(L)$ face chords by P (9). Multiplying by the transported face gives a cost $CsLt$ times a majorant after division by $t$. This bound uses only the chord, so there is no reliance on (J5) in its proof. The Bianchi and transport defects in the smoothing changes have the same bound after the kernel sum, by one telescoping of the prefix and of the nonlinear products. Indeed the difference of two conjugations has a chord factor times an imaginary face. The difference from the linear terms in a three-face product is bounded by the sum of products of two chords, using unit norm for untouched factors.

For the force part **first sum its deterministic kernel over the line**. At dyadic scale $h<s$ the kernel for one base has entries $O(h^{-3})$ supported within $Ch$. An edge is reached by $O(h)$ bases and the tube has at most $C Lh^3$ edges. Its squared coefficient norm is at most $CL/h$. Summing the norms over dyadic $h$ gives at most $C\sqrt L$. The force part of the line sum therefore costs at most $C\sqrt L\,t$ times a majorant, by the definition of the third reading. Use one coordinate at a time, so (J4) uses a single axis.

For the other terms $s^{-2}+s^{-6}+sLt\le C L^{-1/2}$ since $q-1-1/3>1/2$ with $q=65/33$. Summing over $O(L)$ bases bounds the linear sum by $C\sqrt L\,t$ times a majorant. Bounded $L$ can use the triangle inequality directly. Finally the product of P (9)'s at most three strips differs from the sum of their imaginary increments plus the identity by at most a constant times the sum of all pairwise chord products, including squares. This follows by double telescoping and $1-h_f=|U_f-1|^2/2$. Its price is $CL^2 t^2$ times a majorant, and $L^{3/2}t\le1$. This proves (J5), including products with the other allowed choices in distinct charts.

## 4. Eliminating a slot without changing its conditional law

It suffices first to prove (J1) for chosen radii. All observables here are local at the centers. Each individual projection is a function of the adjacent exterior layer by factorization of the Wilson action. Thus the other projected slots and all readings in the other charts are exterior-measurable for the ball being treated.

In a given chart let $\mathscr Z$ consist of the three types of readings and (J5) within the indicated enlarged chart. Use only the fixed weight envelopes of the proof. Let $W$ be any bounded nonnegative exterior function. For a sufficiently large **fixed** integer $B$ put
$$
 \mathcal N(W)^p= P W+\sup_{Z\in\mathscr Z}P[W(Z/t)^{Bp}].
$$
One may use $B=10000$. The descent in D uses at most $130+16\cdot64=1154$ sharp factors. The link expansion has at most eight marks before the remainder and at most eight face degrees per retained mark. A stopped remainder uses nine deviations with unit suffixes. When bounding a scalar Taylor error count nine chords. For a term with a substitution error telescope over the eight marks, bounding the other marked terms by their actual deviations or polynomials through degree eight. The short-path expansion is stopped at nine additional factors. These bounds fit $B$ even with a scalar Taylor error at each of nine positions.

For every product of at most $B$ normalized readings, its $L^p(W\,dP)$ norm is at most $\mathcal N(W)$ by Hölder with blanks filled by 1. The ordinary $L^p$ norm is bounded by a constant by (J3) and (J5), applied at the fixed multiplier $B$. For $Z$ any such product or a bounded pointwise multiple, one has
$$
 \|Q_r Z\|_{L^p(W\,dP)}\le\|Z\|_{L^p(W\,dP)},\qquad
 \|P Z\|_{L^p(W\,dP)}=|P Z|(P W)^{1/p}.
$$
The second term uses ordinary centering. There is no division by the probability of a retained history.

Repeat D §§1–4 with the seminorm $\|\cdot\|_{L^p(W\,dP)}/\mathcal N(W)$ on projected functions, omitting the zero-weight case. To specify why this is valid, every unprojected estimate needed there is one of the following.

1. A product of sharp faces, bounded in modulus by the product of their chords. An unchanged path or rotation has operator norm one.
2. A terminal product of rotated paired vectors or an absolute sum with a deterministic weight error. Bound the former by the product of the paired lengths with their $s^{-2}$ factors, the latter by a weighted sum of products of chords.
3. A stopped expansion remainder. The products have the factor count above, using $|V_e-1|/\sqrt L$ for the long word before expanding the marked deviations, and face chords for the short expansions. Coefficients, supports and summation bounds are deterministic.

For all three cases conditional Jensen followed by the preceding product estimate gives exactly the required normalized bounds up to fixed constants. The remaining estimates act on **already projected** monomials by linearity and triangle inequalities. The force insertion there is S (2) at fixed exterior, also valid in the unconditioned centering term. Neither the weight nor an absolute value of a prediction is differentiated. The free-root zero and the incidence kernel are unchanged. Hence (2)–(5) of D and the last magnetic difference hold in this seminorm. Choosing the chart of D (B) proves, for $A$ at this slot,
$$
 P[W|A|^p]\le (K t^{2d})^p
   \left(PW+\sup_{Z\in\mathscr Z}P[W(Z/t)^{Bp}]\right).                \tag{J6}
$$
When $t$ is outside the small range, the cap alone gives (J6) with the first term only. The enlargement of the chart for §3 lies inside the ball at the common geometric onset for all $p\ge1$.

## 5. Joint bound and tuple onset

In (J6) take $W$ to be the product of the other factors at their requested powers. Bound the sum on the right by twice the supremum allowing the blank choice 1. Repeat at the next slot, keeping the previous chosen normalized reading to its power $Bp_i$ in the weight. Every such weight is exterior-measurable there. The suprema are of **expectations** over deterministic choices. They have not been moved inside an integral. The last expectation contains at most one reading per chart and is bounded by $C_B^{\sum p_i}$ by §§2–3. Absorb $2^n$ since $p_i\ge1$. This proves (J1). Independent arithmetic averaging of the choices of radii and convexity prove the annulus version. This averaging uses no independent sampling of Wilson interiors.

For nonnegative integers $k_i$ with nonzero entries only on a subset of charts we need moments at $p_i=k_i/d_i$, possibly below one. Apply Cauchy or Hölder once to the **whole product** with power three, so every nonzero $3k_i/d_i\ge1$. By (J1),
$$
 P\prod_i(\beta |A_i|^{1/d_i})^{k_i}\le \prod_{k_i>0}(C k_i)^{k_i}.
$$
Expand the positive exponential series and use $k!\ge(k/e)^k$. Taking $\eta\le1/(2Ce)$ proves (J2). Since $d_i>2$ and $|A_i|\le32$, $\sqrt{|A_i|}\le C' |A_i|^{1/d_i}$. Thus $|\tau|C'\beta^{b-1}\le\eta$ suffices for the square-root statement. The price per slot does not grow with the list. No arbitrary rate at $b=1$ is claimed.

## 6. What remains at physical distance

For a single head (J1) gives $P|A|^2\le C\beta^{-59/13}$. For a radius prediction the same upper bound applies to the actual inverse-density closing cost by C (43). The wired physical scale would require $O(R^{-10})$ and a joint estimate at $R^5$ inside the fixed root of S (39). Even on the homogeneous arrays of C (62), (J2) gives only a power of $\beta$ in the corresponding normalization. The geometry in this proof enters the estimate up to $L=\beta^{33/130}$ at unit order. A decay estimate on the remaining scales is missing. None of these bounds changes the conditional status of roots 2769 or 2908.
