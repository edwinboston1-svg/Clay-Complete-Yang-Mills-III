# Keeping the distance in the Wilson contraction

27 December 2026 · continuation of Integrated Moment Proofs · paper argument

**Claim and limits.** I obtain a larger coupling exponent for both signed heads in the ordinary interacting Wilson law. I use the ordinary moment and transport inputs of [Closing §3.1](originals/III-WilsonClosingMoments.md) (C), [Projected heads §§1–2](originals/III-WilsonProjectedHeads.md) (P), [Ordinary cell §3](originals/III-OrdinaryWilsonCell.md) (O) and the integration by parts of [Signed shells §2](originals/III-WilsonSignedShell.md) (S). This argument has not been checked in Lean. It leaves C (60) and (62) open.

## Estimate

Use C §1, including its paired-current size condition in §3.1. The measure is probability Haar over the positive links of the periodic four-dimensional lattice, reweighted by $\exp(2\beta\sum_f\operatorname{Re}_{\mathbb H} U_f)$ and normalized. All faces in the action are counted once. $Q_r$ conditions on the links based strictly outside the sup ball centered at the insertion. Write $\Pi_r=Q_r-P$ with $P$ the ordinary expectation. For either $j=12,23$, take
$$
 X_j=8\,\operatorname{Im}U_{01}(0)\cdot\operatorname{Im}
  (U_0(0)U_j(\hat0)U_0(0)^{-1}-U_j(0)).
$$
The cell $C_0$ is the average of the 24 scalar face parts of one unit four-cube. Take $p\ge1$, $t=\sqrt{p/\beta}$, and use a free axial chart of integer radius
$$
 2\le L\le t^{-33/65},\qquad 2L+4\le r,\qquad N>8r+8.
$$
Then with absolute constants
$$
 \|\Pi_r X_j\|_p\le C t^2 L^{-5},\qquad
 \|\Pi_r C_0\|_p\le C t^2 L^{-4}.                                      \tag{A}
$$
The same holds on a coarser exterior record. For the centered annulus average use the same chart for all radii, with the first ball containing it and the last ball still within the size margin. At physical radius on the stated schedule the two bounds become
$$
 C\min(1,(p/\beta)^{59/26}),\qquad C\min(1,(p/\beta)^{131/65}) .        \tag{B}
$$
This uses $L=\lfloor t^{-33/65}\rfloor$ for sufficiently small $t$. Otherwise use the uniform caps. In particular the first exponent is larger than $9/4$ by $1/52$. Constants can be very large. No assertion of optimality is intended.

The issue with enlarging C (50) is that a long change of frame now has an absolute coefficient cost as large as $L^{1/33}$ **per marked link**. An estimate on all higher monomials by a single constant loses that power. I retain the spatial kernel of the contraction of two faces, then sum it in the marked expansion. Only one contraction needs the gain.

## 1. Inputs and bookkeeping

Use the axial coordinate tree of P (9), rooted at zero. Write $V_e$ for a framed link and $F_f,h_f$ for the imaginary vector and scalar of the framed face. Let $\mathcal D=\Pi_r$, or its conditional expectation on a subrecord. All norms of random fields below are ordinary norms. In particular no estimate on every pinned configuration is assumed. Each auxiliary norm uses a fixed multiple of $p$.

Set
$$
 q=65/33,\qquad e=2-q=1/33,\qquad a=17/24,\qquad g=1/4 .
$$
Here $t\le L^{-q}$. The needed inequalities are
$$
 6a=4+g,\qquad q-1-a>g,\qquad 8e<g,\qquad 9(q-3/2)>4.                 \tag{1}
$$
P (5), (6), (9) give $\|U_f-1\|_{bp}\le C_b t$ and $\|V_e-1\|_{bp}\le C_b\sqrt L\,t$ for any of the finitely many fixed $b\ge1$ used below. Indeed $t^2L^3\le L^{3-2q}=o(1)$, which checks both the straight-strip moment condition and the double-telescope error $L^2t^2\lesssim\sqrt L\,t$. Bounded $L$ is covered by the face estimate. We use the paired vector $Y(w)$ of O (5), C §3.1 in a chart of diameter $O(s)$ with weights bounded by $Cs^{-4}$. Its ordinary norm is $C_b t s^{-2}$. This input concerns the two aligned readings together and requires the Haar-preserving choice of slice trees described in O. It has no $t^{-1/2}$ upper cutoff on $s$.

For a list $\mathbf f$ of $k$ faces in the box let $\rho=1+L-\max |x|_\infty$ over their vertices. Allow repeated faces. Put
$$
 D_k(\mathbf f)=\rho^4 t^{-k}\left\|\mathcal D\prod_{\nu=1}^k F_{f_\nu}^{b_\nu}\right\|_p,\qquad
 R_k=\sup_{\mathbf f,\mathbf b} D_k(\mathbf f).
$$
The superscripts select coordinates. $R_0=R_1=0$ by centering and rotation at the free root. $R_k\le C_k L^4$ by Hölder. When a slot is smoothed at scale $s$ we choose support constants so every new face has margin at least $\rho/2$. A coordinate path stays in its endpoints' box. Stripping a common-frame link returns its endpoints towards the coordinate planes and cannot increase their maximum sup norm. Fixed one-step collars in the smoothing fit by taking $s$ a sufficiently small fixed fraction of the available margin. Bounded margins can always be handled directly.

We use the finite-range dyadic operators $P_s,H_s$ of P (11). The telescope $P_h-P_{2h}=\Delta H_h$ followed by summation by parts has absolute kernel mass $Ch$ per scale on $dF,d^*F$ and pointwise bound $Ch^{-3}$, supported within $Ch$ of the slot. A first difference improves both by $1/h$. The last smooth weights $P_s$ and $s\nabla P_s$ have absolute sum $O(1)$ and size $O(s^{-4})$. Derivatives up to order seven of $P_s$ follow by Fourier inversion since the four-dimensional radial integral with multiplier decay $(1+s|\xi|)^{-12}$ converges for order $<8$.

## 2. An estimate for a specified list of faces

Let $d(f,f')$ be the sup distance between face bases and put
$$
 H(\mathbf f)=\sum_{\nu<\mu}(1+d(f_\nu,f_\mu))^{-3}.
$$
For each fixed $k\ge3$, with $M_k=\max_{2\le j\le k+64} R_j$, I claim
$$
 D_k(\mathbf f)\le C_k\big[\rho^{-g}(1+M_k)
                      + H(\mathbf f) R_{k-2}\big].                    \tag{2}
$$
In particular the distance term vanishes for $k=3$. Constants in this section do not depend on the later choice of a large-margin cutoff.

Smooth each slot in succession with the largest dyadic $s\le c_0\rho^a$ for a fixed small $c_0>0$. Assume the margin exceeds a fixed threshold. Retain the common frame. For each change decompose $d^*F=(d^*F-J)+J$. The defects $dF,d^*F-J$ are the exact Bianchi and transport errors of C §3.3. Each has one explicit imaginary face and at least one more deviation. The latter statement follows respectively by comparing the two three-swap products and by subtracting the untransported incidence. A bounded number of prefix links expands into $O(L)$ strip faces. With the explicit face left in place, telescope until nine additional deviations have been marked, retaining a unitary suffix. Expand scalar face parts in the additional deviations via the polynomial for $\sqrt{1-|F|^2}-1$ through degree eight. The scalar error is bounded by $C|U_f-1|^9$, also when the scalar is negative. Truncating at eight additional degrees gives coefficient sum $C L^j$ at additional degree $1\le j\le8$, and error $C_b t(Lt)^9$. The face with the explicit imaginary factor can be selected by telescoping the imaginary part of the bounded number of face products against their scalar parts. Prefix transports rotate such a factor and preserve scalar parts. All bounds allow a bounded number of orientations and color coordinates.

After normalization this costs at most
$$
 C_k[sLt M_k+\rho^4 s(Lt)^9]\le C_k\rho^{-g}(1+M_k).
$$
Here and below $Lt\le\rho^{1-q}$. For $J$ apply S (2) with its factor $1/(2\beta)\le t^2/2$ to the other slots, differentiating their paths and words. A frame commutator has degree one in the differentiated slot and costs $C_k st R_{k-1}$. A direct incidence has constant part the signed Kronecker delta. Its nonconstant part has the same short prefix expansion without the explicit face, giving cost $C_k[Lt M_k+\rho^4(Lt)^9]$ since the total kernel at the four edges is bounded. These costs fit the first term of (2).

For the constant incidence keep the two locations. The sum of $Ch^{-3}$ over dyadic $h$ with $Ch$ reaching the other face is at most $C(1+d)^{-3}$. If that other slot was already smoothed, its absolute weights are at most $Cs^{-4}$ within $Cs$ of its base. Convolution preserves this bound up to an absolute factor. For $d\gg s$ use separation, and for $d\lesssim s$ use $\sum_{|z|\le C's}(1+|z|)^{-3}\le C''s$ in four dimensions. The other slots have bounded absolute weight sum. The remaining $k-2$ factors are still projected after the derivative. This proves the second term in (2). A bound solely by the kernel supremum here loses the later gain.

For the terminal product replace each common vector by the paired vector at that slot's center, with the common stem prepended. Take $T=(1-\tau)/2$ for the normal unit shift and $w^\sharp=\sum_{i=0}^5 T^i w$. The half-sum has weights $w-T^6w$. The residual weights have mass $O(s^{-6})$. Make this error estimate on the original common vectors before expanding rotations. The rotated paired product has normalized cost $C_k\rho^4s^{-2k}$ by O (5) and Hölder. The weight error costs $C_k\rho^4s^{-6}$. Both are $O_k(\rho^{-g})$.

In the difference of the two products, each change of rotation uses a word of $O_k(s)$ framed links, including possible inverses. Mark up to eight link deviations across the whole tensor product, stopping at the ninth. Keep the $k$ explicit face factors. The discarded normalized error is $C_k\rho^4(s\sqrt L\,t)^9$. For each of the $m=1,\ldots,8$ marked links substitute its polynomial from the strip expansion through degree eight. The aggregate substitution error is at most
$$
 C_k\rho^4\sum_{m=1}^8(sLt)^m (Lt)^8 .
$$
Indeed one factor costs $(Lt)^9$ instead of $Lt$, by telescoping the substitutions. The positive-degree normalized coefficient sum is bounded by $C_k\sum_{m=1}^8(sLt)^m$, with at most 64 additional degrees. Since $sLt\le C\rho^{a+1-q}$, all errors and the projected polynomial terms fit the first term of (2). This completes (2).

## 3. Return to degree two

In (2) we can use $L^{-g} M_k$ in place of $\rho^{-g}M_k$. Indeed in all the terms multiplying $M_k$ we have $sLt\le C L^{a+1-q}$, $st\le C L^{a-q}$ or $Lt\le L^{1-q}$. The direct incidence term remains separate. For bounded margins the estimate is direct without $M_k$. Taking suprema gives
$$
 R_k\le C_k(1+R_{k-2}+L^{-g} M_k),\qquad k\ge3 .
$$
Start at $S_i=\max_{2\le j\le130+64i} R_j$ for $0\le i\le16$. Descend the unweighted $k-2$ within each level, then substitute sixteen times. More explicitly $S_i\le A(1+R_2+L^{-g}S_{i+1})$ for $i<16$ with a single finite $A$. The trivial terminal bound gives $L^{-16g}S_{16}\le C$. Thus
$$
 S_0\le C_0'(1+R_2).                                                 \tag{3}
$$
Only a finite set of degrees and moment multipliers is used. For $3\le k\le66$ and a new margin at least $\rho/2$, (2) now gives an upper bound $C(\rho^{-g}+H(\mathbf f))(1+R_2)$ in the norm of the original margin. For three slots omit $H$ altogether.

At degree two take $s$ dyadic comparable with $c_0\rho$. For the smoothing telescope the single additional degree in each defect costs
$C sLt\,\rho^{-g}(1+R_2)$
by the three-slot estimate, since its $R_1$ term is zero. Two or more additional degrees cost $C s(Lt)^2 S_0$. The incidence delta projects to zero and frame terms with a single remaining face vanish. All other short-path errors cost at most $C Lt S_0$ and the normalized ninth-order remainders are bounded. Thus these changes cost at most
$$
 C+C(\rho^{e-g}+\rho^{3-2q}+\rho^{1-q})(1+R_2).
$$

The last two vectors require a separate argument. It also works with $s$ times a first difference on either weight. Use the same paired substitution as in §2. The differentiated version uses at most seven differences of $P_s$. The paired term and direct weight error cost $O(1)$ in the normalized norm. The ninth-link error costs at most $C\rho^{4+9(3/2-q)}$ and the substitution remainder costs at most $C\rho^{4+8e+8(1-q)}$. Both are bounded by (1). This expansion uses the unitarity of the unexpanded suffix **before** substituting strip polynomials.

Fix the number $m$ of marked links and total additional face degree $j$, $1\le m\le8$, $m\le j\le8m$. For $j>m$ the entire projected cost is at most
$$
 C(sLt)^m(Lt)^{j-m}S_0\le C\rho^{8e+1-q}S_0 .
$$
The crucial case is $j=m$. Each marked link then contributes exactly **one linear strip sum** by P (9). The bases in it are on at most three coordinate lines, with bounded multiplicity, length at most $CL$, and coefficients bounded by an absolute constant. Its sign can depend on the orientation. Fix the two terminal bases and the marked link positions in the two path words. Those words and positions are deterministic. Each new face can be summed independently along its own list even when two marked links in the words coincide. In particular, for every fixed base $y$,
$$
 \sum_{f\ {\rm in\ one\ list}}(1+|x_f-y|_\infty)^{-3}\le C             \tag{4}
$$
by summability on a line. There is no assumption of stochastic independence. The coefficient count is bounded by a constant times the product of counting measures, by the multilinear expansion of the quaternion products. Empty lists contribute zero.

Now apply (2) **to each monomial before summing**. Its first term costs $C(sLt)^m\rho^{-g}(1+R_2)$. For any contracted pair involving a marked face, freeze all other choices and apply (4) to that face. This replaces one $CL$ by $C$ in the counting bound, without dividing by the actual length of a possibly very short list. For a contraction of the two terminal faces, bound each list by $CL$ and the number of position choices by $C s^m$. The two terminal weights are dominated by a product of envelopes $Cs^{-4}$ on their respective $O(s)$ boxes, including the finite shifts in $w^\sharp$. Summing the distance kernel against these envelopes costs at most $Cs^{-3}$ even for coincident boxes, as in §2. Dependence of the paths on the terminal bases is harmless because these counting bounds hold at each pair of bases. Thus all linear choices together cost
$$
 C\sum_{m=1}^8(sLt)^m(\rho^{-g}+L^{-1}+s^{-3})(1+R_2)
 \le C'\rho^{8e-g}(1+R_2).                                          \tag{5}
$$
For $m=1$ the contact is absent. For $m=2$ this argument includes a pair of identical faces, with its full diagonal coefficient. Treating the entire list as if all choices were diagonal would destroy (5).

Since $g-8e=1/132>0$, there is a **fixed** margin $\rho_0$ beyond which the sum of the coefficients multiplying $1+R_2$ is at most $1/2$. Neither (2) nor (3) used $\rho_0$. Below it the trivial estimate costs $C\rho_0^4$. Taking the supremum over both regimes proves $R_2\le C$ and hence (3) is bounded. In particular the three-face cost is $C\rho^{-1/4}$ in normalized units. The same bounded two-slot terminal estimate applies to the normalized differentiated weight.

## 4. Physical observable, contact and test

Use time first in the tree and difference the magnetic slot first. This gives exactly the time-transported difference in $X_j$. At dyadic scale $h<s\asymp L$ the differenced change kernel has bounded absolute mass and supremum $Ch^{-4}$. All strips then have length $O(h)$ and margin $\gtrsim L$. After dividing by $t^2$, the defects from one additional degree, the higher degrees and the remainder cost, respectively,
$$
 C L^{-4-g}ht,\qquad C L^{-4}(ht)^2,\qquad C(ht)^9 .
$$
Their dyadic sums are $O(L^{-5})$ since $q+g>2$, $2(q-1)>1$ and $9(q-1)>5$. At the directly incident electric face the constant derivative projects to zero. The exact diagonal sum is the incidence times $3h_{01}(0)$ because the two one-step paths are tree paths and moving a generator through a trace uses cyclicity. Equivalently, the derivative of the framed word inserts the axis at a corner reached by an identity link or its complement around that square. The commutator has zero diagonal. This retains the F112 contact. The scalar part minus one expands through degree eight as above. Its centered projection is bounded by $C t^2 L^{-4}+C t^9$ using (3). The summed direct kernel is bounded, so the contact after dividing by $t^2$ also fits $O(L^{-5})$. The same scalar argument at all bounded offsets proves the cell estimate.

Smooth the electric slot next. Its companion is now a signed smooth weight of mass $O(1/s)$. Expanding this companion before the electric changes gives all the two-slot estimates in §3 with the extra factor $1/s$. At the terminal step use the normalized differenced companion in (5) and restore $1/s$. This proves (A), including its factor of eight absorbed into the constant. All changes used the original density, with the exterior tester fixed. The norm in (A) is taken **after** conditional expectation.

For C (43) use $U=X_j$ and the true incoming histories of the closing squares. Orthogonality and the nonnegative initial term give
$$
 \mathcal B(X_j)\le\|\Pi_r X_j\|_2^2\le C\beta^{-59/13}.
$$
Thus C (59) gives $\mathcal I_T\le C\beta^{-59/13}$ at the physical radius. By S (36) the sum of the squared inverse-density weighted truncated numerators has the same bound, including the $O(r^3(1+D) r^{-120})$ error with $D=O_\delta(\log^3 r)$ from S (35). If using C (54), its derivative bound becomes $C_\delta\beta^{-33/13}\log^2(2+\beta)$. The single-site fifth-power window for the **unscaled** heads now runs through $r\lesssim(\beta/p)^{59/130}$ using (A) on smaller charts, then (B). The fourth-power window runs through $(\beta/p)^{59/104}$. These windows concern the ordinary projection only.

At fixed physical separation $\beta\asymp\log R$. The bound for $\mathcal I_T$ still exceeds the required $O(R^{-10})$ by an unbounded factor. No decay of the remaining low conditional moments with radius follows above the chart window. The weighted contact estimate does not control either the regular-array pressure of C (62) or the full interpolating laws of root 2908. In particular it supplies no test of a gap against a massless field. Its specific inputs use the four-dimensional kernel, the SU(2) scalar expansion, the free color root and the two aligned Wilson currents. There is no extrapolation here to U(1), a finite group, SO(3), SU(5), five dimensions or the free Gaussian field.

## 5. The actual finite list and individual low moments

For clarity at the physical endpoint take the order S §8.2 or C §5 and normalized Haar $du$ on the closing square. Keep the **incoming** history $\mathcal H_{i-1}$, its predictive density $p_i$, and the orthonormal harmonics through the polynomial degree in S (35). Write $U=X_j$ or $V_j$ with the full F112 contact when present, and set
$$
 a_{ik}=\operatorname{Cov}(U,Y_k(u_i)\mid\mathcal H_{i-1}),\qquad
 v_i(u)=\sum_{k=1}^{D-1}a_{ik}Y_k(u).
$$
The bound for $X_j$ transfers to $V_j$ by C §2 since the omitted terminal prediction is smaller than any fixed inverse power at the physical radius. In particular, with $n_i=p_i d_i$ and $d_i$ the exact centered innovation,
$$
 \left(\sum_i P\int \frac{v_i^2}{p_i}\,du\right)^{1/2}
 \le \left(\sum_i P\int\frac{n_i^2}{p_i}\,du\right)^{1/2}
      +2\sqrt{n_c}\|U\|_\infty(1+\sqrt D)r^{-60}
 \le C\beta^{-59/26}.                                                 \tag{6}
$$
Use the triangle inequality in the direct sum with weight $1/p_i$, S (36), C (43) and (B). The polynomial cap on $\|V_j\|_\infty$ in S (36) suffices, so the squared error for that representative can include its extra $\|V_j\|_\infty^2$ factor. This is (38) at $p=2$ with a **coupling** price. The matrix of the left side squared has entries $\int Y_kY_l/p_i$. Parseval and $\sup p_i\le C\beta^{3/2}$ from C §9 give $\sum_i P\sum_k|a_{ik}|^2\le C\beta^{-79/26}$, in this direction only.

For one row and an incoming test satisfying $|f(u)-f(1)|\le L_f |u-1|^a$ for $a=1,2$, its conditional covariance in incoming $L^2$ is at most $C L_f\beta^{-59/26-a/2}$. Indeed write it as the conditional mean of $d_i(u_i)(f(u_i)-f(1))$, use Hölder, and bound $\|d_i(u_i)\|_4$ by twice the norm of the centered exterior prediction by nesting. The other fourth moment follows from P (5) on the actual closing face. Thus the imaginary coordinates cost $O(\beta^{-36/13})$ individually and the half-trace $O(\beta^{-85/26})$. The shell has order $r^3$ rows. Formula (6) gives a root mean square cost per row $O(r^{-3/2}\beta^{-59/26})$ for the full weighted increment, short of the requested $O(r^{-13/2})$. Summing the worst one-row bounds would lose the orthogonality that gives (6).
