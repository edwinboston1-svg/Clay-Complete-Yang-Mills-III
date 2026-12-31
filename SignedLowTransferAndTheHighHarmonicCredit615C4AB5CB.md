# The signed low response and the contribution of the higher characters

III/master · 2026-12-27 · Paper calculation based on 615c4ab5cb2ede9106458465a810b7eafc3e7b18

Use [the four-response note](SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md),
SHA-256 67799BD31EFE200098E5DEABD14010C3C9206278B6BB18483CA9F910BB0FB1B6,
§§2–4.3. Interpolate $w_s=(1-s)w_1+s w_0$ on **both** types of faces
throughout the closed interval $I=[.48890,.48892]$. The half and full
periods are two and four on spatial side four. Let $J$ be the integral
in (3a) before multiplication by 256 and $J'$ the integral in (3b).
Both use the occupied laws. Write $D=\Delta_{\ge4}$, so
$256J=A_0(2)-A_1(2)-D$ and $|J'-J|<4\cdot10^{-10}$.

**Result on paper.** The character estimates give
$$
 -.000695<D<.004679. \tag{1}
$$
With the raised partition input and the six-cycle counts specified below
the lower bound improves to $-.000440$. In particular
$$
 \frac{A_0(2)-A_1(2)-.004679}{256}<J<
 \frac{A_0(2)-A_1(2)+.000440}{256}. \tag{2}
$$
The right side of (2) uses the numerical inputs.

The original signed test (3b) still requires $J'\le.00006761$. On the
prior blocked input $A_1(2)>.00015$, $A_0(2)\le.017018$ would suffice
by (2). For the comparison $\Delta\le.029$ alone, (1) allows
$J'\le.00009500$ since $256(.00009500+4\cdot10^{-10})+.004679=.0289991024$.
Neither low bound is proved. This reduces the uncertainty from higher
characters. The remaining estimates must keep the interacting spatial measure.

## 1. A lower envelope for the blocked weight

Write $x=\chi/2$, $B=.48892$, $u=.369$. One has
$$
 w_1(x)\ge\exp f(x),\qquad f(x)=2ux-.040-.180x^2. \tag{3}
$$
Here $w_1$ is the normalized convolution of four copies of $v_{4\beta}$.
For a rational verification use
$$
 p(x)=1+.36014\chi_1+.037247\chi_2+.0015085\chi_3+.0000283\chi_4 .
$$
The endpoint Bessel series in §2 give the following enclosing intervals
for the four coefficients of $w_1$.

| character | lower | upper |
|---:|---:|---:|
|1|.36012605|.36015295|
|2|.03724387|.03725049|
|3|.00150821|.00150867|
|4|.000028295|.000028308|

The dimension-weighted tail from character five is below $.00000168$
by summing through 12 then using $R_m(t)\le t^m/(m+1)!$. Thus
$|w_1-p|<.00006$. At every $x=i/2000$, $-2000\le i\le2000$,
$p-\sum_{j=0}^{12}f^j/j!>.00187$. A check with integers uses
$\chi_0=1,\ \chi_1=2x,\ \chi_{i+1}=2x\chi_i-\chi_{i-1}$ and the common
denominator $10^7\,2000^4\cdot12!\,(4000000000)^{12}$.
Since $|f|<1$, the remainder is below $3/13!$.
The derivative of $p-\exp f$ has magnitude below 3
($|p'|<1.06$, $|f'|\le1.098$ and $f\le.518$).
The cost to the nearest grid point is at most $.00075$. This proves (3).

## 2. A bound in a mixed one-link law

Take $d=3,4,5$ unary factors on a unit quaternion. For a fixed label
choice let $k$ factors be blocked, and combine the other exponentials
into one unnormalized field $b$, $|b|\le x_0=(d-k)B$.
For unit staple directions $a_i$ of the blocked factors put
$T=|b+u\sum a_i|$. The denominator after dropping the same original
normalizers above and below is at least
$$
 Z(T)\exp\left[-k\left(.040+.180\frac{1+3R_2(T)}4\right)\right]. \tag{4}
$$
Indeed (3) leaves the product of quadratic penalties inside the
resultant Wilson law $v_T$. For every unit vector $a$ this law has
$E[(x\cdot a)^2]\le(1+3R_2(T))/4$ for a random unit quaternion $x$,
by $\chi_1^2=1+\chi_2$ along the field and rotation symmetry transversely.
Apply Jensen to the exponential. This retains the normalization even at $T=0$.

Use the coefficient lists $E_t=e^{t\chi}$, $W$, $Q$ of §4.1 of the
four-response note. On $l\le T\le l+.01$, put $t_j=\min(x_0+(k-j)u,l+.01+ju)$.
An upper bound for the operator norm of the normalized matrix mean at
character $m$ is
$$
 \frac{\exp(k(.085+.135 R_2(l+.01)))}{(m+1)Z(l)}
 \min\left\{[m]E_{x_0}W^k,\ 
 [m]\sum_{j=0}^k {k\choose j}Z(u)^{j-k}E_{t_j}Q^j\right\}. \tag{5}
$$
For the second term expand each blocked translate around $v_u$.
Dropping $j$ directions from the resultant changes its length by at
most $ju$. Compressing translated tensor matrices into each occurrence
of the test representation costs at most one in operator norm.
This is the numerator of (2) in the four-response note. Only its
denominator changed. Both $R_2$ and $Z$ increase on positive reals,
as in [the Bessel ratio proof](SignedWilsonBandAndTheFirstBlockedLayer4D.md).

Here are sufficient caps from (5), after taking the maximum over $k$
except in the last table. Each last column covers all the indicated indices.

| $d$ | 1 | 2 | 3 | 4 | 5 | 6–12 |
|---:|---:|---:|---:|---:|---:|---:|
|3|.567|.238|.080|.022|.006|.002|
|4|.725|.339|.141|.050|.015|.004|
|5|.948|.478|.210|.0852|.0307|.0098|

| $d=5$, $k$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|
| $m=4$ |.0852|.0829|.0801|.0770|.0801|.0660|

Scalar replication. Take $l=i/100$ starting at zero while $l<x_0+ku$.
For $0\le m\le24$ bracket $[m]E_t$ by starting at $t^m/(m+1)!$
and multiplying successive terms by $t^2/[j(m+1+j)]$, $j=1,\ldots,32$.
Floor **each exact term** in units $10^{-25}$, sum the floors, add
35 units for the upper bound, then multiply both bounds by $m+1$.
The first discarded term and geometric tail are below one unit for
$t\le2.455$. Use opposite bounds in the ratios, $Z(t)=[0]E_t$,
$R_m(t)=[m]E_t/((m+1)Z(t))$. In the exponential of (5) use the
degree-30 Taylor series with upward rounding in Horner order and
three upper units. Its argument is at most 1.1. Products of the
positive lists use $\chi_i\chi_j=\sum_{h=0}^{\min(i,j)}\chi_{i+j-2h}$
without intermediate truncation. Bounds for $W$ use the upper endpoint,
and $Q$ takes the larger absolute difference at the two endpoints.
The omitted character tail of $E_t$ in the dimension norm is below
$10^{-13}$ by geometric summation starting with
$26^2(2.455)^{25}e^{2.455^2/27}/26!$. For $W,Q$ the tails are
below $10^{-20}$ using the factorial bound on $R_m$ above. The
full norms of $E_t,W,Q$ are below $136,2,5$. The error in (5)
from omitted indices is below $10^{-8}$ even with the binomial sum
and the exponential factor. At $d=5,m=4$ the six rounded upper outputs
before this last allowance were
$.0851464,.0828015,.0798737,.0768763,.0800441,.0659346$.
The other caps have room for the same allowance.

## 3. Averaging the labels under the actual measure

From (3), $w_1/w_0\ge Z(.48890)e^{-.45984}>.70$.
Given the bond and the exterior, its five labels are independent with
blocked probabilities at least $p=.70(1-s)/(s+.70(1-s))$.
Use the decreasing envelope
$c=(.0852,.0829,.0801,.0801,.0801,.0660)$ and put
$$
 C(s)=\sum_{j=0}^5{5\choose j}p^j(1-p)^{5-j}c_j .
$$
The number of blocked labels dominates a binomial with parameters $5,p$.
Averaging that conditional comparison over the bond gives the desired
bound for the mixture of normalized matrix means. This argument does
not assume independent staple orientations. $C$ increases in $s$, and
$$
 \int_0^1 C^3<.00051486,\qquad \int_0^1 C^4<.00004148.
$$
For an integer check sum the right endpoints $s=i/1000$.
Set $a=7(1000-i), b=10i$,
$L_i=\sum_j10^4 c_j{5\choose j}a^jb^{5-j}$,
$H_i=10^4(a+b)^5$. The sum of
$1+\lfloor10^{15}(L_i/H_i)^v\rfloor$ divided by $10^{18}$
is $.000514857844748384$ at $v=3$ and $.000041478547550335$ at $v=4$.

In the deleted numerator use four free boundary links, or three on
$H\mathrm{tm}$ after holding one of the two shared spatial links.
The same opposite bond is used on both faces of the period-two pair.
The deleted partition divided by the physical partition is at most
one, and every marked response is nonnegative, by slicing along the
marked face as in §4 of the four-response note. Thus the marked
responses are bounded by $(m+1)^2$ times the indicated powers of the
caps. For the integral of these powers take $u_{43}=.00051486$,
$u_{44}=.00004148$, $u_{mv}=c_m^v$ for $m\ge5$, with $c_5=.0307$,
$c_6=\cdots=c_{12}=.0098$ and $c_m=1$ thereafter. Put
$b_4=.00043501$, $b_m=B^m/(m+1)!$ for $m\ge5$ as in §4.2 there.
Then
$$
 768\sum_{m\ge4}(m+1)^2 b_m(u_{m3}+u_{m4})<.004679,\qquad
 1536\sum_{m\ge4}(m+1)^2 b_m u_{m4}<.000695 .
$$
Sum to 12 and use the first term from 13 with ratio at most
$15B/14^2$. This proves (1) without the raised partition input.

## 4. Retaining a positive temporal response

Write $T=T_s$ and let $B_m$ be the one-step transfer with a fixed
temporal face factor replaced by $(m+1)\chi_m$. The spatial
normalization stays unchanged. Both operators are positive.
Writing $\lambda_0$ for the top eigenvalue,
$$
 L_{H\mathrm{tm},m}=\frac{\operatorname{Tr}(B_mT)}{\operatorname{Tr}T^2}
 \ge \frac{\operatorname{Tr}T^4}{\lambda_0^2\operatorname{Tr}T^2}
       L_{F\mathrm{tm},m}.
$$
Indeed $T^3\le\lambda_0^2 T$. This applies to every character and
requires no commutation between the two operators. If $Q_0$ is the
projection off constants in $L^2(\pi_s)$ and $a=\langle1,T1\rangle$,
compression interlacing gives
$$
 \frac{\operatorname{Tr}T^4}{\lambda_0^2\operatorname{Tr}T^2}
 \ge\frac1{1+\|Q_0TQ_0\|_{\rm HS}^2/a^2}. \tag{6}
$$
The constant and the spatial squares alone give
$a\ge 1+192(.18)^4(.36)^2>1.026$. The square mean is at least
$2r_1(s)$ since $(\chi-2r_1(s))w_s$ has nonnegative coefficients
and the marked transfer is positive. For the coefficient check use
$2r_1(s)<1$ and decreasing coefficients of each of the two weights.

### The four-cycle part

Denote the centred degree-$j$ kernel by $K_j$.
For a square with three or four links free, temporarily remove its
own weight. Each of these links has three remaining unary factors.
The means of its holonomy characters are bounded by
$y_m=(m+1)c_m^v$, $v=3,4$, where $c_m$ now denotes the **three-factor**
row in §2 and is 1 after index 12. Let $C_m=(m+1)R_m(B)$,
zero at negative indices. The restoration denominator is at least
$D_v=1-\sum_{m\ge1}C_my_m$. The absolute conditional deviation
of the fundamental character from $2r_1(s)$ is bounded by
$$
 D_v^{-1}\sum_{m\ge1}
 (C_{m-1}+C_{m+1}-.36^2{\bf1}_{m=1})y_m .
$$
This is below $.460$ and $.231$ respectively. The variance of
a square is bounded by
$$
 1+D_4^{-1}\left(C_2+\sum_{m\ge1}
 (C_{m-2}+C_m+C_{m+2})y_m\right)-.36^2<1.120 .
$$
These scalar sums use the same series in §2 through index 20 with
factorial bounds thereafter. In particular $D_3>.8238$, $D_4>.9016$.
For the unweighted square covariance norm $Y$, the 12 edge neighbors
per square permit conditioning on the three exclusive edges.
For disjoint pairs sum a row of squared covariances against the
conditional mean on the full square exterior, bounding the covariance
operator norm by $Y$. Thus
$$
 Y^2\le192(1.120)^2+2304(.460)^2(1.120)+192(.231)^2Y .
$$
Winding lines are orthogonal to squares and to lines in different
directions by the three centre flips. Their four links are mutually
free conditionally, with four unary factors each. Put
$V=1+3(.339)^4$, $b=2(.725)^4$. Along the four adjacent parallels
use the conditional mean for one line, and along the other eleven
use both means on the common exterior. This gives
$$
 \|K_4\|_{\rm HS}\le(.23527)^4
 \sqrt{Y^2+48(V^2+4b^2V+11b^4)}<.111 .
$$

### The six-cycle part and the raise

Use the [six-cycle inventories](SecondRungWilsonSpectrumAndFullBoxCredit4D.md)
§§8–9. All assignments of degree six are simple fundamental cycles,
and the counts according to maximum numbers of free edges $2,3,4$
are $1152,256,1152$. There are 352000 ordered sharing pairs with
matching wrap parity. The free edges imply second moment at most
$1+3(.339)^2$ and conditional mean squared at most $4(.725)^{2j}$
on a cycle exterior when $j$ edges are available. On disjoint pairs
sum each row against its own conditional mean as above. With
$r=.23527$ and $h=\|K_6\|_{\rm HS}$ this gives
$$
 h^2\le352000r^{12}(1+3(.339)^2)^2
  +4r^6(1152(.725)^4+256(.725)^6+1152(.725)^8)h ,
 \qquad h<.353 .
$$

Use the [raised partition calculation](RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md)
§§2–7 at $z=1.4875$, $P\le65.0613$. This numerical input was
reported in double precision. Its upper bound also applies along
the interpolation. The spatial and temporal coefficients in its
site sums are majorized by the original coefficients at $B$.
To see the monotonicity, distribute each factor $c_p(S_p)$ in
Lemma 3 to the four corners with exponent $1/4$ before comparing.
This cancels every denominator in $\omega$, leaving the positive
sums with unnormalized coefficients. The doubling polynomial also
has nonnegative coefficients. The spatial partition lower bound
one uses positivity and the constant coefficient one as in §2 there.
The raised constant-constant entry is at least $1+.026z^4$.
Subtract its square and compress, then use positivity of each
$K_j$ and the absence of odd degrees and nonconstant degrees below four.
The result is
$$
 \|Q_0TQ_0\|_{\rm HS}
 \le .111(1-z^{-4})+.353(1-z^{-2})
   +z^{-8}\sqrt{65.0613-(1+.026z^4)^2}<.616 .
$$
Consequently (6) exceeds $.735$. The two full-period responses
are equal by isotropy. Retaining the half-period temporal response
in their signed sum saves a fraction $.735/2$ of the negative
allowance, so $D>-.000695(1-.735/2)>-.000440$.

This paper calculation used scalar arithmetic and the cited inventories.
It includes no rerun of the project programs, Lean check, registration
or commit. The low-index signed moment at the target scale remains open.
