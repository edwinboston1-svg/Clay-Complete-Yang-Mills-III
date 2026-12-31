# Exterior conditional variances from degree fourteen in the original Wilson law

III/master, 2026-12-27. Paper calculation at 615c4ab5cb2ede9106458465a810b7eafc3e7b18. Auxiliary local papers are named separately below.

## 1. Result

On the periodic spatial slice of side four with probability Haar links and density proportional to $\exp(\beta\sum_p\operatorname{Re}\operatorname{tr}U_p)$, fix **any** $\beta\in[.48890,.48892]$. For an assignment of indices $m_e$ write $n=\sum_e m_e$, $L$ for its occupied bonds and $F$ for its projected weighted spatial feature column. Use the eight winding parities of the multiplicities. For a degree set $E$, write $s(E)$ for the Euclidean norm over these sectors of the sums within each sector of
$$
 D=\mathbb E_\pi\|\mathbb E_\pi[F-\pi F\mid X_{L^c}]\|^2 .
$$
The following bounds allow **all** indices in each indicated range and thus also the binary sublist $K_1$.
$$
 \boxed{s(14{:}30)<.038076,\qquad s(32{:}110)<.000363,\qquad s(14{:}110)<.03841.} \tag{1}
$$
The main step is an average over the six links at a vertex **after** squaring the two-link conditional level. The pointwise two-side level can exceed $.47688$. Its root mean square over the full star at each fixed star exterior is at most $.407$. The old pointwise price gave $.155623$ instead of $.03841$ in the last column of (1).

Combined with [the ordered contact estimate](BinaryFarContactFromTheRaisedWilsonKernel615C4AB5CB.md), §§2–5, and the earlier numerical inputs in §6 below, this pays [the original level-zero test (11)](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L747). The bounds are $.040432768$ for binary and $.043011304$ even allowing all link indices through total degree 110. They use the larger of the two raised norm inputs. This route replaces the split in [the four responses, §7 (10)](SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md), whose particular smaller left side is not proved below.

The contact input depends on floating-point raised partition estimates and earlier enumeration outputs. These conclusions are paper implications on those inputs. The new star estimate and (1) are independent of the raised calculation and the low-degree atlases. Arithmetic below uses finite polynomial and series calculations. No project program, build or Lean check was run. The same-side signed difference of the two levels and any estimate on a growing spatial side remain separate.

## 2. Two conditional levels at a vertex

Orient the six links incident to a vertex outwards. Label these unit quaternions $x_i$ by the six signed directions. At fixed values of the other links, the twelve incident plaquettes contribute factors
$$
 \exp(2\beta\, x_i\cdot(x_j Q_{ji})),\qquad Q_{ji}\in{\rm SU}(2),
$$
one per unordered nonopposite pair $i,j$. The $Q$ are fixed, with inverses used on reversing an edge of this octahedron. In particular there are no unary fields before any of the six links have been conditioned. Two opposite links have no common plaquette.

For neighboring $i,j$ let $M_{ij}$ be the conditional mean quaternion of $x_i^{-1}x_j$ with the other four links held. For opposite $i,j$ put $h_i=R_1(\beta|H_i|)$, where $H_i=\sum_{k\sim i}x_k Q_{ki}$ and $R_m(t)=I_{m+1}(2t)/I_1(2t)$. Use continuous values at zero. The two opposite conditional links are independent given the four others, and their respective mean levels are $h_i,h_j$.

Let $a$ be the supremum of $(\mathbb E |M_{ij}|^2)^{1/2}$ over neighboring pairs and star exteriors, and $b$ the analogous supremum of $(\mathbb E h_i^2 h_j^2)^{1/2}$ over opposite pairs. The expectations are under the **whole** six-link conditional law. Then $|\mathbb E x_i^{-1}x_j|$ is at most $a$ or $b$ respectively, by conditioning and Cauchy. This bounds the mean of every inner product $(x_i Q)\cdot(x_j Q')$ in fixed right frames by the same number.

For neighbors $i,j$ delete their common face and let $A,B$ be the remaining three-staple sums for the two links. Write $u=|A||B|$ and $z$ for the inner product of the product direction $(A/|A|)^{-1}(B/|B|)$ with the closing direction of the common face. At $u=0$ take $z=0$. The scalar inequalities proved in §3 are
$$
 |M_{ij}|^2\le .076+.009u(1+z),\qquad
 R_1(\beta\sqrt q)^4\le .01140 q\quad(0\le q\le16).                 \tag{2}
$$
Among the three neighbors in $A$ two are opposite and the third is adjacent to both. The same holds for $B$. Thus $\mathbb E u\le \mathbb E(|A|^2+|B|^2)/2\le3+4a+2b$. In $uz$ the nine ordered products consist of two common links, five adjacent pairs and two opposite pairs. Indeed the two lists are $-j,k,-k$ and $-i,k,-k$, with $k$ on the third axis. Hence $\mathbb E uz\le2+5a+2b$. Among four neighbors in $H_i$ are four adjacent pairs and two opposite pairs. Cauchy for $h_i^2 h_j^2$ and (2) therefore give
$$
 a^2\le .076+.009(5+9a+4b),\qquad b^2\le .01140(4+8a+4b).
$$
At $(a_*,b_*)=(.407,.312)$ the left sides are $.165649,.097344$ and the right sides $.165199,.0969456$. If $\max(a/a_*,b/b_*)>1$, use this ratio to scale both trial entries. The left sides scale quadratically and the right sides at most linearly, contradicting the inequality at the entry attaining the ratio. This proves $a\le .407,\ b\le .312$. As a control, $.400$ in place of $.407$ fails this particular certificate since $.160<.164632$.

## 3. Scalar certificates for (2)

### Opposite links

Put $\tau=.48892$, $u_j(t)=I_{j+1}(2t)/I_j(2t)$. The recurrence is $u_j=t/(j+1+t u_{j+1})$. At $t=\tau\sqrt q$ the truncation with denominator list $2,3,4,5,6$ gives an upper bound on $u_1$. For a short polynomial check put $q=16X/(1+X)$, $L=1+X$. Starting with $p=1,r=0$, update simultaneously for $j=6,5,4,3,2$ by
$$
 (p,r)\gets (jLp+16\tau^2Xr,\ Lp).
$$
Then $t r/p$ is the stated upper bound. All 22 coefficients through degree 21 of $.01140 Lp^4-16\tau^4Xr^4$ are positive by multiplication. This gives the second inequality including endpoints by continuity and monotonicity of $u_1$.

### Adjacent links

For $j\ge1$, $u_j$ is increasing and log-concave in the log argument, meaning $\log u_j(e^s)$ is concave. Indeed the integral on $[-1,1]$ with density proportional to $e^{2t x}(1-x^2)^{j-1/2}$ has mean $u_j$, by expansion and the beta integral. Its derivative is twice its variance. Put $D=t u'_j/u_j$. Then $0<D<1$, the upper bound following from the recurrence and monotonicity of $u_{j+1}$. Integration by parts gives
$$
 D=2t(u_j^{-1}-u_j)-(2j+1),\qquad
 \dot D=D+(2j+1)-2t(u_j^{-1}+u_j)D ,
$$
where the dot denotes $d/d\log t$. Near zero $D=1-2t^2/((j+1)(j+2))+O(t^4)$. At any zero of $\dot D$,
$$
 \ddot D=-2tD[u_j^{-1}+u_j-D(u_j^{-1}-u_j)]<0.
$$
Thus $\dot D$ cannot first reach zero from below. This proves the concavity.

The [two-side formula (10)](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L551) uses $U_j(z)$, the second-kind Chebyshev polynomial. For $i=1,\ldots,180$ take $(i-1)/20\le u\le i/20$ and $T=\tau\sqrt{i/20}$. In the three-staple fields the two parameters are $\beta|A|,\beta|B|$. By the concavity just proved,
$$
 u_j(\beta|A|)u_j(\beta|B|)\le u_j(\beta\sqrt{u})^2\le u_j(T)^2 .
$$
Consequently $R_j(\beta|A|)R_j(\beta|B|)/R_j(T)^2$ decreases from 1. This matters when taking a convex combination of partial expansions.

Hold the field parameters fixed and first restore the common face at parameter $\tau$. With $c_j=(j+1)R_j(T)^2$, define for each $J=0,\ldots,7$
$$
 Z=\sum_{j=0}^J c_jR_j(\tau)U_j,\qquad
 P=\sum_{j=0}^J c_j(R_{j+1}(\tau)+jR_j(\tau)/(2\tau))U_j,\qquad
 Q=\sum_{j=0}^J c_j R_j(\tau)U'_j/(2\tau).
$$
For a direction $v$ of the restoring face and product direction $w$, $z=v\cdot w$, the mass and unnormalized vector integral divided by the one-face scalar are $Z$ and $vP+(w-zv)Q$. This follows by convolution of the two translated central laws and half the gradient in the restoring vector, as in the cited formula. Only the common face parameter varies in this gradient.

Here is the full polynomial check for the following intermediate bounds using truncated continued fractions:
$$
 Z\ge .704,\qquad
 (.07590+.009((i-1)/20)(1+z)) Z^2-P^2-(1-z^2)Q^2\ge .00025 .     \tag{3}
$$
All inputs are rational. For either parameter $t=T,\tau$ start $D_{25}=1,D_{26}=0$ and descend $j=24,\ldots,1$ with $D_j=(j+1)D_{j+1}+t^2D_{j+2}$. Use $R_j(t)=t^j D_{j+1}/D_1$ in this check, squaring it at $T$ so no irrational parameter remains. Substitute $z=(X-1)/(X+1)$ and multiply $Z$ by $L^J$ and the second left side by $L^{2J+4}$, $L=1+X$. For reproduction set $N=X-1$, $A_j=L^J U_j(z)$ with $J=j$, $B_j=L^jU'_j(z)$. Start $A_0=1,A_1=2N,B_0=0,B_1=2L$, then
$$
 A_j=2NA_{j-1}-L^2 A_{j-2},\qquad
 B_j=2LA_{j-1}+2NB_{j-1}-L^2 B_{j-2}.
$$
In the three displayed sums replace $U_j,U'_j$ by $L^{J-j}A_j,L^{J-j}B_j$ to get $Z_*,P_*,Q_*$. The two polynomials to check are $Z_*$ and
$$
 L^2\left[L(.07590L+.018((i-1)/20)X)Z_*^2-L^2P_*^2-4XQ_*^2\right].
$$
Divide coefficient $k$ by $\binom{d}{k}$ for the respective degrees $d=J,2J+4$ and take the minimum over all $i,J,k$. By integer arithmetic the floors after multiplying by $10^6,10^8$ respectively are $704308,25030$. The second minimum occurs at $(101,5,14)$. The second pass checks 17,280 coefficients. As a negative control replacing $.07590$ by $.07000$ gives 1,748 negative coefficients. The monomials are nonnegative on $X\ge0$, and the remaining endpoint follows by continuity.

The truncated ratio error through index 8 is below $10^{-24}$ using the product of the derivative bounds $2.16/(j+1)^2$ for $j=8,\ldots,24$ with terminal error at most 1. The errors in $Z,P,Q$ are individually below $10^{-15}$ even using $|U_j|\le3^j, |U'_j|\le j3^j$. Thus (3) allows the exact ratios with $Z>.70$ and positive second difference. By the decreasing relative coefficients, the actual mass and vector through seven are the same convex combination of the eight partial pairs above. The cone of vectors of norm at most a fixed multiple of the mass is convex. This gives the squared-level upper bound $.07590+.009u(1+z)$ through seven. The omitted density has uniform absolute bound
$$
 \sum_{j\ge8}(j+1)^2R_j(3\tau)^2\le81 R_8(3\tau)^2/(1-1/20)<10^{-7}
$$
by $u_j(t)\le t/(j+1)$ and $R_8(3\tau)<.000029$ from the same recurrence. The errors in mass and vector are at most $10^{-7}$ against the normalized restoring weight. This changes the squared-level upper bound by less than $10^{-6}$. Finally changing the restoring parameter from $\tau$ to $\beta$ changes the normalized mean vector by at most $2|\beta-\tau|$, by the bounded covariance formula in each unit direction. Its squared norm changes by at most $.00008$. This proves (2).

## 4. Using the average without changing the exterior projection

Use the [Haar matching formula, §2](AllSpinAssignmentsOfTheFirstBlockedWilsonLayerAtTheSecondRung4D.md#L62) and the [four star classes](WilsonStarBoundsAndRelativeTransferComparison0B88CC92D3.md), §§6.1–6.2. The classes are $(x_1+x_2,x_2+x_3)\bmod2$. Every face has one vertex of each class. The six-link stars of distinct vertices in one class are disjoint and no face reads links of two such stars.

Fix one class. At a vertex of valence $2j$ counting strand ends, make the following selections among occupied bonds.

* At $j=1$ select both bonds. A turn gives the neighboring pair above, and a straight traversal gives an opposite pair.
* At $j\ge2$ if all indices are one, select an opposite pair, present by pigeonhole. The two bonds have independent conditional links.
* At $j\ge2$ with a repeated bond select just that bond. Its conditional mean in its symmetric power is the rotation in that representation times $R_m(\beta |H|)\le R_2(4\tau)<.33382$. The same bound applies for all $m\ge2$ by the adjacent ratios.

First condition **only** on the complement of these selected bonds. This complement contains the exterior of the full occupied support, so the squared norm in expectation after this projection bounds $D$ by nesting and removal of the constant. At a turn of valence two the selected pair occurs consecutively in its word. Opposite links can be integrated separately wherever they occur. Integrate a repeated link in its actual symmetric power before expanding the strand permutations. This gives one scalar and one common rotation, with no independent redraw. After taking the conditional integral one may use Jensen on the permutation average and absorb the permutations by relabeling the allowed matchings. For $\ell$ closed strings the remaining squared trace product is at most $4^\ell$ times the product of the **squared** selected levels.

Only now take the outer expectation of that product. Conditioning on the complement of the **full** six-link stars, the star laws factor, including their normalizers. Each conditional scalar depends only on these exterior frames and its own star links. The factors for turns and opposite pairs therefore cost at most $.407^2$ and $.312^2$ by §2. This second integration is an ordinary expectation of a squared bound. It would be invalid to average the spectator links before squaring the projected feature just because they are in a star.

For clarity set $r=.23527$, $\lambda=.407$, $d_j=2^j/(j+1)!$, $g_m=m!(m+1)R_m(\beta)/(2r)^m$, and $D_v=d_{j_v}\prod_{e\ni v}\sqrt{g_{m_e}}$. The squared feature scale per matching is $r^n\prod_v D_v/\prod_e m_e!$. Use an amplitude upper bound $a_v=.407$ at $j=1$, $.334$ at $j\ge2$, and one at an unused site. Choosing the best class costs at most the geometric mean over four classes, hence $\prod_v\sqrt{a_v}$. We have
$$
 D_v\sqrt{a_v}\le\lambda^{j_v/2}.
$$
Indeed $g_1\le1,\ g_2<1.020$ by the recurrence at $\tau$, and $g_m\le1.04^m$ by $R_m(\beta)\le\beta^m/(m+1)!$. Every occupied index satisfies $m\le j$ since pairing two ends of the same bond vanishes. At $j=2$ use $(2/3)1.020\sqrt{.334}<.407$. At $j=3$ use $(1/3)1.04^3\sqrt{.334}<.407^{3/2}$. Thereafter the successive ratio is $2(1.04)/(j+2)<\sqrt{.407}$. Thus the bound for $D$ is the sum over allowed matchings of
$$
 (r\sqrt\lambda)^n\,4^\ell/\prod_e m_e! .                         \tag{4}
$$

## 5. Counting (4)

The list of nonbacktracking closed strings in [the star note, §6.2](WilsonStarBoundsAndRelativeTransferComparison0B88CC92D3.md) counts precisely this majorant. In the exponential of $2\sum_{k\ge1}\operatorname{Tr}(B^k)z^k/k$, labeling the occurrences on each bond makes the $2k$ orientations and starting positions distinct. The weight is four per unoriented string. Erasing the labels gives the denominator in (4). The winding signs in $B$ count the multiplicities of every wrap. In particular the higher-index terms of this majorant are positive additions to the binary untwisted count.

For a short arithmetic specification set $x=r^2\lambda=23527^2\cdot407/10^{13}$. For twist size $t=0,1,2,3$ use the following factors $(b,P)$ meaning $P(x)^{-b}$, in addition to $(1-x)^{-256}$ in every row. Coefficients of $P$ are in ascending order.

~~~
0   (40,1,5) (2,1,-26,25) (12,1,-6,25) (30,1,6,25)
1   (4,1,-16,-14,-400,625) (16,1,8,34,200,625) (24,1,8,25)
2   (32,1,5) (8,1,-4,-74,-100,625) (16,1,2,25) (16,1,6,25)
3   (16,1,-8,25) (48,1,8,25)
~~~

Write $l=-\sum b xP'/P$, $f_0=1$, $j f_j=\sum_{i=1}^j l_i f_{j-i}$ with $l_i=[x^i]l$. The table gives the floor of $10^{10}\sum_{j\in E/2} f_j x^j$ in each twist. I used integer series division followed by rational comparisons. The right column is rounded upward using the unrounded twist sums $v_t$ and the Walsh norm $\sqrt{(v_0^2+3v_1^2+3v_2^2+v_3^2)/8}$.

| Degrees | 0 | 1 | 2 | 3 | Norm upper |
|---|---:|---:|---:|---:|---:|
| 14 to 30 | 940242516 | 295198944 | 68985884 | 7098790 | .03807576 |
| 32 to 110 | 10220955 | 433510 | 7545 | 3 | .00036234 |
| 14 to 110 | 950463472 | 295632454 | 68993429 | 7098794 | .03840422 |

This proves (1). The inequality on the norm follows from the componentwise majorant **after** transformation to the eight winding sectors, where the counts are nonnegative. It does not compare signed twist entries termwise.

## 6. The finite residual, with and without repeated links

Use the full ordered near bound $M_{12}\le .014658$ from [the ordered contact calculation, §4](BinaryFarContactFromTheRaisedWilsonKernel615C4AB5CB.md), taking the weaker raised input $c=8.0661$. The low test through degree ten is below $.015077$ from [the degree-ten calculation, §4](SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md). The binary degree-twelve conditional norm is below $.005650$ from [the handoff, §3](HandoffK1WilsonDegreeTwelveAndGrowingTransfers4347C43039.md). The near term $M_{12}$ includes both mixed orders and already pays the degree-twelve near sum and all higher pairs. Do not also charge the old high-pair or low-difference allowances. For the binary list this gives
$$
 m'+.2428s_2\ \le\ .015077+.014658+.2428(.005650+.03841)
 =.040432768<.04318248 .
$$

One can also pay the degree-twelve repeated links from the **same** determinant. Its untwisted degree-twelve coefficient is $464471360$. The binary contribution to this exact coefficient can be removed before bounding the remaining sector norm by its sum. The table uses the atlas in the handoff §7 and its stored run at III root under
STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/threshold_1226/mark12qok.txt.
The right column is the unscaled matching weight $\sum 4^\ell$ without any vertex factors.

| Binary support class | Count | Weight |
|---|---:|---:|
| 12//0 | 12226560 | 4 |
| /44/0 | 70080 | 72 |
| /4/2 | 2113920 | 24 |
| 4+8//0 | 6566400 | 16 |
| 6+6//0 | 2205120 | 16 |
| /6/3 | 960 | 192 |
| /44/2 | 51840 | 144 |
| 4/4/2 | 498240 | 96 |
| 4+4+4//0 | 1292880 | 64 |

For the weights, an isolated circuit contributes four. One vertex with $j$ returning paths contributes $4\cdot6\cdots(2j+2)$ by closing or joining the first path. For two four-valent vertices the three choices at the first and the factor $4\cdot6$ at the second give 72 if there is no returning path. With two returning paths, one at each vertex, the first vertex contributes $4+2=6$ before $4\cdot6$ at the second. These weights count the very same matchings as the determinant. In particular the subtraction is an identity of majorant coefficients, not a subtraction of two unrelated upper bounds.

The sum of the products in the table is $383255040$, so the repeated-index norm from degree twelve is at most
$$
 (464471360-383255040)x^6<.01062.
$$
With repeated indices through total degree 110 the same test therefore gives
$$
 \boxed{m'+.2428s_2\ \le\
 .015077+.014658+.2428(.005650+.01062+.03841)
 =.043011304<.04318248.}
$$
The smaller contact input $.014092$ would give $.042445304$. All sublists are allowed by nonnegativity in the physical winding coordinates and of the individual ordered covariance squares. This last calculation still takes the cited low inventories and raised partition bound as inputs. There is no use of this finite absolute test at larger couplings or growing spatial volume.
