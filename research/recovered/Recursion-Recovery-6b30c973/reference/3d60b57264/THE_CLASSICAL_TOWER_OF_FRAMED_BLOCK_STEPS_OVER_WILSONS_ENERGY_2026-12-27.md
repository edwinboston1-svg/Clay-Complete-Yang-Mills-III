# The classical tower of framed block steps over Wilson's energy

2026-12-27, 11:59 EST. BY HAND. Subject: what section 11.12 of `DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md` names as left, under (K_L): the least energy `S_n` of a chain of `n` framed block steps of side `L` over Wilson's energy, with constants that do not see `n`. "The page on one step" is `DOCS/A_FIELD_THAT_CANNOT_SAVE_IS_THE_LEAST_FIELD_ONE_BLOCK_STEP_OF_SIDE_L_2026-12-27.md`; its lemmas A to D and its facts (S), (M), (L8), (P2) for Wilson's energy are used here.

WHAT IT HOLDS, for unit fields of SU(2) in four dimensions, unit frames and sharp blocks, all constants free of the number `n` of steps, with powers of `log L` where they are written:
THEOREM 1. A chain with a small energy is near the unit at EVERY level in one gauge. So a chain of any energy pays for its coarse field (corollary 1).
THEOREM 2. Over a field with a small energy there is one least chain up to gauge; `S_n` is smooth, and its second derivative is that at the unit field up to the root of the energy: property (P2) of the page on one step.
THEOREM 3. Inside a cell of the top the energy falls like a fixed positive power of the scale. So the least field one level below the top has plaquettes at most `C L^(−θ)` times the root of the energy, `θ > 0` absolute; the same for the curl of a lift (corollary 3), and one more difference at the unit field costs `L^(−3/4)` (corollary 4).
PROPOSITION 5. For clean fields with a large energy `S_n` is a sum of local energies that has the exchange, (P1) and (P2).
Section 6: with this the statements (K_L) and (G_L) of section 11.12 hold over every `S_n`, in the form that the induction of section 11.11 reads.
STATUS: one road, read by its writer only. Nothing of it is in the kernel. Section 7 has the programs.
THE IDEA. In four dimensions an average over a block takes the factor `1/L` away from the square norm of a field and leaves `‖∇a‖₂` and `‖a‖₄` as they are. All that a non-abelian step adds to the linear average is of the second order and lives in the square norm. So the additions of all levels form a geometric series.

## 0. Letters

LEVELS. `Λ_k = L^k Z⁴`, `k = 0, …, n`; `L` is a power of two, at least an absolute number. A field of the level `k` lives on the links `(y, y + L^k e_ν)` of `Λ_k`. Fields are unit quaternions. All sums at the level `k` are sums over the links, sites or plaquettes of `Λ_k` with no weight; `∇` and `d` are differences over one link of the level.
ONE FRAMED STEP from the level `k − 1` to the level `k` is that of section 11.12 with the spacing `L^(k−1)`: `B_y` is the cube `|z − y| ≤ (3/2) L^k`, `b_y` the block `|z − y| ≤ L^k/2` with product weights `w_y`, half at the ends, sum one; `s_y` a frame on `B_y`;

    M_ℓ = ∑_z w_y(z) s_y(z)^(−1) u_(k−1)(z → z + L^k e_ν) s_(y')(z + L^k e_ν),    N_ℓ = |M_ℓ| − Re(M_ℓ* u_k(ℓ)),    X_y = m₀ (Q_y(u_(k−1), s_y) − min Q_y),

`m₀ = μ/κ`, `L^(−2) ≤ m₀ ≤ 1`. The frames are free. They are not the least frames of the field: the law of section 11.12 has its largest weight where the noises and the `X_y` together are least. (With least frames, `X_y = 0`, everything below holds as well and is shorter.)
A CHAIN is `x = (u_0, s¹, u_1, …, sⁿ, u_n)`, its ENERGY

    Φ(x)  =  ½ ∑_p f(u_0; p)²  +  ∑_(k=1)^n ( ∑_ℓ 2 N^k_ℓ + ∑_y X^k_y ) ,        S_n(V) = least Φ(x) over the chains with u_n = V .

`E(u)` is the sum of `f(p)²`. `C`, `c` are absolute, `b` too; `Λ = 1 + log L`. NO CONSTANT SEES `n`; the only dependence on `L` is a power of `Λ` where it is written.
NORM. For a field `a` of vectors on the links of `Z⁴` (or of a level) that falls to zero at infinity: `‖a‖ = ‖∇a‖₂`. Sobolev in four dimensions: `‖a‖₄ ≤ C ‖∇a‖₂`, for fields and for functions; `|a_e| ≤ ‖a‖₄`; and `‖∇a‖₂² = ‖da‖₂² + ‖d*a‖₂²`.
THE LINEAR AVERAGE. `Qa(ℓ) = ∑_z w_y(z) ∑_(e on the line from z to z + L^k e_ν) a_e`, and for functions `Pλ(y) = ∑_z w_y(z) λ(z)`.

(Q1) `‖Qa‖₂ ≤ L^(−1) ‖a‖₂`,   `‖Qa‖₄ ≤ ‖a‖₄`,   `‖∇Qa‖₂ ≤ ‖∇a‖₂`,   `Q dλ = d Pλ`,   `‖Pλ‖₂ ≤ L^(−2) ‖λ‖₂`,   `‖∇Pλ‖₄ ≤ ‖∇λ‖₄`.
PROOF. The kernel of `Q` is not negative; its sum over the fine links is `L`, its sum over the coarse links is `L · L^(−4)`. So its norm on `ℓ^p` is at most `L^(1 − 1/p) L^(−3/p) = L^(1 − 4/p)`. A difference of `Qa` over a coarse link is a sum of `L` fine differences: the two sums are `L²` and `L^(−2)`. `Q dλ` telescopes along each line, and `w_(y')(z + L^k e_ν) = w_y(z)`. For `P` the sums are `1` and `L^(−4)`. ∎
Every other statement on many levels comes from the first of these: in the square norm a step takes away a factor `L`.

SETTING. `V` is a field of the level `n`, the unit field off a finite box, with a gauge `V = e^v`, `‖∇v‖₂ ≤ ε`. The lattice is all of `Z⁴`. `ε Λ^b ≤ c₄` with absolute `b, c₄`. Fields whose energy is small near every place and not small as a whole are the subject of section 5.

## 1. One gauge for all levels; a chain pays for its coarse field

THEOREM 1. There are absolute `c₄, C*`. Let `x` be a chain with `Φ(x) = ε² ≤ c₄`. There is a gauge at every level (a function `g_k` on `Λ_k`; the frames are turned by `s_y ↦ g_(k−1) s_y g_k(y)^(−1)`) in which `u_k = e^(a_k)` and, for every `k ≤ n`,

    ‖∇a_k‖₂ ≤ C* ε ,        a_k = Q a_(k−1) + τ_k + p_k ,        ‖τ_k‖₂² ≤ C ∑_ℓ N^k_ℓ ,        ‖p_k‖₂ ≤ C ε² .                     (1.1)

PROOF. THE GAUGE. At the level 0 it is the Coulomb gauge: lemma C of the page on one step, on cubes that grow to all of `Z⁴`; its constant does not see the side. So `d*(Im u_0) = 0` and `‖∇a_0‖₂ ≤ C ε`. At the level `k` turn the frames so that the weighted mean `∑_z w_y(z) s_y(z)` is a positive number.
ONE STEP. Write `U = e^a` for the field of the level `k − 1`, and `avg` for the mean with the weights `w_y`. Put `h_y = L^(−2) ‖a‖²_(2, B_y) + E(U; B_y) + X_y`.
(i) `avg |s_y − 1|² ≤ C h_y`. In the frame `s = s_y` a link has the value `u = s(z)^(−1) U s(z')`, so `|s(z') − s(z)| ≤ |U − 1| + |u − 1|`, and the sum of the squares over `B_y` is at most `C (‖a‖²_(2, B_y) + Q_y)`. By (L8) `Q_y ≤ C L² (E(U; B_y) + X_y)`, because `m₀ ≥ L^(−2)`. With `q = avg s_y > 0` Poincaré gives `avg |s_y − q|² ≤ C h_y`, and `1 − q² = avg |s_y − q|²` since `|s_y| = 1`.
(ii) `|M_ℓ − 1 − Qa(ℓ)| ≤ C (h_y + h_(y'))`. Expand the three factors. The terms of first order are the mean of the line sums of `a`, which is `Qa(ℓ)`, and `− avg Im s_y + avg Im s_(y')`, which is zero by the choice of the gauge. All others are products of two factors of the first order, at most the mean of `|s_y − 1|² + |s_(y')− 1|² + (∑_(line) |a|)²`, and `avg (∑_(line) |a|)² ≤ L · L · L^(−4) ‖a‖²₂` near `ℓ`.
(iii) Write `u_k(ℓ) = (M_ℓ/|M_ℓ|) e^(τ_ℓ)`. If `|M_ℓ| ≥ 1/2` then `N_ℓ = |M_ℓ| (1 − cos |τ_ℓ|) ≥ |τ_ℓ|²/10`. So `a_k = Qa + τ + p` with `|p_ℓ| ≤ C (h_y + h_(y') + |τ_ℓ|²)`.
(iv) THE SQUARE NORM. A cube `B_y` has at most `C L⁴` links, so `(L^(−2) ‖a‖²_(2, B_y))² ≤ C ‖a‖⁴_(4, B_y)`. The cubes overlap at most `C` times. So `‖p‖₂² ≤ C ∑_y h_y² + C ∑ |τ|⁴ ≤ C (‖a‖₄⁴ + E(U)² + (∑ X_y)² + ‖τ‖₂⁴)`, and `E(U) ≤ C (‖∇a‖₂² + ‖a‖₄⁴)`.
ALL LEVELS. Let (1.1) hold below the level `k`. Then `‖p_i‖₂ ≤ C₁ C*⁴ ε²` for `i ≤ k`, and

    a_k = Q^k a_0 + ∑_(i ≤ k) Q^(k−i) (τ_i + p_i) ,

where `Q^j` stands for `j` averages one after the other. By (Q1) the first term has the norm at most `C ε`, and `‖∇Q^j b‖₂ ≤ C ‖Q^j b‖₂ ≤ C L^(−j) ‖b‖₂`. The sum over `i` is geometric. So `‖∇a_k‖₂ ≤ C₂ ε + C₃ C*⁴ ε²`, which is at most `C* ε` for `C* = 2 C₂` and small `ε`. (`|M_ℓ| ≥ 1/2` and the logarithms are in order because `|Qa(ℓ)| ≤ ‖Qa‖₄ ≤ C ε`.) ∎

THE SAME IN A BOX. Let `𝔹` be a cube of fine sites with half side `ρ` round `z₀`, and let `Φ(x; 𝔹)` be the part of the energy that reads `𝔹` only. At the level `k` read the links with ends within `ρ − 4 L^k` of `z₀`; the step to them reads the level `k − 1` within `ρ − 4 L^(k−1)`. If `Φ(x; 𝔹) = ε² ≤ c₄`, then (1.1) holds there for all `k` with `8 L^k ≤ ρ`, with `‖∇a‖₂ + ‖a‖₄ + (L^k/ρ) ‖a‖₂` in the place of `‖∇a‖₂`. The proof is the same with (S) of the page on one step in the place of Sobolev on `Z⁴`.

COROLLARY 1 (A CHAIN PAYS FOR ITS COARSE FIELD). For every chain and every `y` in `Λ_n`: the sum of `f(u_n; p)²` over the plaquettes of the level `n` within one cell of `y` is at most `C Φ(x; within 16 cells of y)`. So `E(V) ≤ C S_n(V)`, for every field `V`, small or not.
PROOF. If the right side is above `c₄` the left side is smaller than `C` times it, because `f ≤ 2`. If not, the box form of theorem 1 gives `E ≤ C (‖∇a_n‖₂² + ‖a_n‖₄⁴)` there. ∎
In the kernel the same inequality stands for another average (root 2904).

## 2. The second derivative, with constants that do not see the number of levels

VARIABLES. In the gauge of theorem 1 a chain is given by `x = (a_0; (ξ^k_y)_y, (τ^k_ℓ)_ℓ, k = 1, …, n)`: the finest field, the deviations of the frames (`s_y = σ_y e^(ξ_y)`, `σ_y` a least frame of the field, turned so that the weighted mean of `ξ_y` is zero and that of `s_y` is positive) and the noises. The fields `a_k = a_k(x)`, `k ≥ 1`, are computed from them by `e^(a_k(ℓ)) = (M_ℓ/|M_ℓ|) e^(τ_ℓ)`. In these variables no level is tied to another one, except through the number `|M_ℓ|` in front of a noise:

    Φ(x)  =  S_0(e^(a_0)) + ∑_k ( ∑_ℓ 2 |M_ℓ| (1 − cos |τ_ℓ|) + ∑_y X_y ) .                                                  (2.1)

A direction is `Z = (w_0; ξ̇, σ)`, and `‖Z‖² = ‖∇w_0‖₂² + ∑_k ( ‖σ^k‖₂² + m₀ ∑_y ‖∇ξ̇_y‖₂² )`. The same number for `x` itself is at most `C Φ(x)`, by theorem 1 and because `X_y ≥ c m₀ ‖∇ξ_y‖₂²` (lemma A of the page on one step). `x` is called SMALL if it is at most `ε²`.

THE FRAMES READ THE FIELD ON ONE CUBE ONLY. `B_y` has `3L` sites of the level `k − 1` a side, so lemma D of the page on one step holds at every level with powers of `1 + log L`. For the deviation: with `u = σ^(−1) U σ'`, `u = u₀ + ū`,

    X_y = m₀ ∑_e ( u₀ |χ(z) − χ(z')|² − 2 Re(χ(z)* ū_e (χ(z') − χ(z))) ),     χ = e^ξ ,

and `d*ū = 0`. So the derivative of `X_y` when the field moves by `w` and `ξ` is held is at most `C Λ^b X_y ‖w‖_(H(B_y))`, and the second one at most `C Λ^b X_y ‖w‖²_(H(B_y))`: insert the derivative of `ū`, which has `d* = 0` too, and use (S). And `(avg |ξ_y|²)^(1/2) ≤ C L^(−1) ‖∇ξ_y‖₂ ≤ C (m₀)^(1/2) ‖∇ξ_y‖₂`.
Write `[Z]_ℓ` for the local size of a direction at a coarse link `ℓ` of the level `k`: `‖∇w_(k−1)‖₂ + ‖w_(k−1)‖₄` on the two cubes of `ℓ`, plus `m₀^(1/2) ‖∇ξ̇‖₂` there, plus `|σ_ℓ|`; `[x]_ℓ` the same for `x`.

LEMMA 2 (THE LEVELS AS FUNCTIONS OF THE VARIABLES). For small `x` with `ε Λ^b ≤ c`, `w_k = Da_k[Z]`, `z_k = D²a_k[Z, Z]`:

    ‖∇w_k‖₂ ≤ C ‖Z‖ ,     ‖w_k − Q w_(k−1) − σ^k‖₂ ≤ C ε Λ^b ‖Z‖ ,     ‖z_k − Q z_(k−1)‖₂ ≤ C Λ^b ‖Z‖² ,     ‖z_k‖₂ ≤ C Λ^b ‖Z‖² .

PROOF. `p_ℓ = a_k(ℓ) − Qa_(k−1)(ℓ) − τ_ℓ` is a smooth function of the field and the frames on the two cubes and of `τ_ℓ`; by (ii), (iii) of theorem 1 it starts with quadratic terms, products of two of the numbers in (i) to (iii). With the lemma on the frames `|Dp_ℓ[Z]| ≤ C Λ^b [x]_ℓ [Z]_ℓ` and `|D²p_ℓ[Z, Z]| ≤ C Λ^b [Z]_ℓ²`. Now `∑_ℓ [x]_ℓ⁴ ≤ C (‖∇a‖₂⁴ + ‖a‖₄⁴ + …) ≤ C ε⁴`, because the cubes overlap at most `C` times and `∑ t_y² ≤ (∑ t_y)²`; the same for `Z`. By Cauchy–Schwarz over the links `‖Dp^k[Z]‖₂ ≤ C Λ^b ε ‖Z‖_(k−1)` and `‖D²p^k[Z, Z]‖₂ ≤ C Λ^b ‖Z‖²_(k−1)`, with `‖Z‖_(k−1)² = ‖∇w_(k−1)‖₂² + ‖σ^k‖₂² + m₀ ∑ ‖∇ξ̇^k‖₂²`. As in theorem 1

    w_k = Q^k w_0 + ∑_(i ≤ k) Q^(k−i) (σ^i + Dp^i[Z]) ,        z_k = ∑_(i ≤ k) Q^(k−i) D²p^i[Z, Z] ,

and the sums are geometric in the square norm. ∎

LEMMA 3 (THE SECOND DERIVATIVE). Let `B₀(Z) = ‖dw_0‖₂² + 2 ∑_k ‖σ^k‖₂² + 2 m₀ ∑_(k, y) ‖∇ξ̇^k_y‖₂²`. For small `x` with `ε Λ^b ≤ c`: `|D²Φ(x)[Z, Z] − B₀(Z)| ≤ C ε Λ^b ‖Z‖²`, and `|D³Φ(x)[Z, Z, Z]| ≤ C Λ^b ‖Z‖³`.
PROOF. `S_0`: (P2) for Wilson's energy, on `Z⁴`. A noise: `|M_ℓ| − 1`, its derivative and its second derivative are at most `C Λ^b` times `[x]_ℓ²`, `[x]_ℓ [Z]_ℓ`, `[Z]_ℓ²`. So `D²(2 |M_ℓ| (1 − cos |τ_ℓ|)) = 2 |σ_ℓ|²` up to `C Λ^b ( [x]_ℓ² |σ_ℓ|² + [x]_ℓ [Z]_ℓ |τ_ℓ| |σ_ℓ| + [Z]_ℓ² |τ_ℓ|² )`.
HERE THE SUM OVER THE LEVELS IS PAID: `[x]_ℓ ≤ C ε` and `[Z]_ℓ ≤ C ‖Z‖` at every link of every level, and `∑_k ∑_ℓ |τ_ℓ|² ≤ C ε²`, `∑_k ∑_ℓ |σ_ℓ|² ≤ ‖Z‖²`. So the sum over all links of all levels is at most `C ε² Λ^b ‖Z‖²`. The `X_y` in the same way with `X_y` and `m₀ ‖∇ξ̇_y‖₂²` in the place of `|τ|²`, `|σ|²`. One more derivative costs one more factor `[Z]_ℓ`. ∎
WHY THE VARIABLES MATTER. As a function of the fields of all levels, with the noises `log(M̂_ℓ* u_k(ℓ))`, the same energy has at every level an error `ε ‖Z‖²` with nothing to sum it: the field has the same norm at every level. In the variables `(a_0, ξ, τ)` the errors stand in `|M_ℓ|` only and carry two factors that are summable.

THE TOP. `V` is held, up to its gauge: the last noise is not free, `e^(τ_ℓ) = (M_ℓ/|M_ℓ|)* V^h(ℓ)`, `V^h(ℓ) = h(y)^(−1) V_ℓ h(y')`, with a free function `h = e^η` on `Λ_n`, `∇η` in `ℓ⁴`, `η → 0` at infinity. All other variables are free. A direction is `(Z, ρ, v̇)`: `h` moves by `h e^ρ`, `V = e^v` by `v̇`, and `σ^n` is computed from them:

    σ^n  =  v̇ + dρ − Q^n w_0 + r ,        ‖r‖₂ ≤ C ‖Z‖ + C ε Λ^b (‖Z‖ + ‖ρ‖₄ + ‖∇v̇‖₂) .                                    (2.2)

(`r` holds the averages of the lower noises, a geometric series by (Q1), the `Dp^i`, and the products of `v` with `ρ` and `v̇`.) A gauge direction of `V` is a change of `ρ`, so let `d*v = 0` and `d*v̇ = 0`.
LEMMA 3′ (THE GAUGE FUNCTION AT THE TOP). If `d*w_0 = 0` and `d*v̇ = 0`, then `‖∇ρ‖₂ + ‖ρ‖₄ ≤ C (‖Z‖ + ε Λ^b ‖∇v̇‖₂)`.
PROOF. Multiply (2.2) by `dρ`: `‖dρ‖₂² = ⟨dρ, σ^n − r⟩ + ⟨dρ, Q^n w_0⟩`, because `⟨dρ, v̇⟩ = 0`. The last term is at most `C ‖dρ‖₂ ‖∇w_0‖₂`. For let `b` be the weight of the `n`-fold block average in one coordinate: it is even, its sum is one, its translates by `L^n` sum to `L^(−n)`. Because `Q^n d = d P^n` the kernel of `Q^n` for a link in the direction `ν` is `b` in the three other coordinates and `b ∗ 1_[0, L^n)` along `ν`. A summation by parts in the direction `ν` gives

    (Q^n)* dρ  =  dμ + (∇_ν g_ν)_ν ,        μ(z) = L^(2n) ∑_y ρ(y) ∏_κ b(z_κ − y_κ) ,

`g_ν` the same sum with `b ∗ 1 ∗ 1 − L^(2n) b` in the place of `L^(2n) b` along `ν`. Now `⟨dμ, w_0⟩ = 0`, and in `⟨∇_ν g_ν, w_0⟩` the difference goes over to `w_0`. The bracket has sum zero over the translates, so `g_ν` does not see a constant in `ρ`: `|g_ν| ≤ C L^(−2n) |∇ρ|` near the place, at `L^(4n)` sites of a cell, `‖g_ν‖₂ ≤ C ‖∇ρ‖₂`. So `‖∇ρ‖₂ ≤ C (‖σ^n‖₂ + ‖r‖₂ + ‖∇w_0‖₂)`, and `‖ρ‖₄ ≤ C ‖∇ρ‖₂` closes the estimate of `r`. (A function with `∇ρ` in `ℓ⁴` that solves this equation is the only one, by Liouville's theorem.) ∎
The same holds for the chain itself: `‖∇η‖₂ + ‖η‖₄ ≤ C ε`. NO LOGARITHM OF THE SIZE OF THE LATTICE ENTERS: in the square norm the gradient `dρ` is paid by the noises.

THEOREM 2. Let `V = e^v`, `‖∇v‖₂ ≤ ε`, `ε Λ^b ≤ c`.
(1) There is a least chain over `V`; it is one up to gauge, its energy is at most `C ‖dv‖₂² + C ε⁴`, and `S_n` is smooth at such `V`.
(2) `c ‖dw‖₂² ≤ D²S_n(1)[w, w] ≤ C ‖dw‖₂²`; the form is the same for all translations of `Λ_n`, it is zero on gradients, and its kernel falls like `e^(−c dist)`, distance in cells of `Λ_n`.
(3) (P2)   `| D²S_n(e^v)[w, w'] − D²S_n(1)[w, w'] |  ≤  C ε Λ^b ‖∇w‖₂ ‖∇w'‖₂` .
(4) The lift: the derivative `Z_w` of the least chain when `V` moves by `w` has, in a gauge with `d*w_0 = 0`, `‖Z_w‖ ≤ C ‖∇w‖₂`; the second derivative of the least chain has a norm at most `C Λ^b ‖∇w‖₂²`. If `w` lives at one link, the parts of `Z_w` in the cells at the distance `r` have a norm at most `C e^(−cr)`.
PROOF. AN UPPER BOUND. Let `W` be the Whitney interpolation from `Λ_n` to `Z⁴`: `(Wv)_e` for a link in the direction `ν` is `L^(−n)` times the multilinear interpolation of `v_(·, ν)` in the three other directions. `dW = W₂ d`, `W dλ = d W₀λ`, `‖W₂ dv‖₂ ≤ C ‖dv‖₂`, `‖Wv‖₄ ≤ ‖v‖₄`. Take `a_0 = Wv`, least frames, no noise below the level `n`. The proof of theorem 1 reads `‖a_0‖₄` and the energy only, so `Q^n W v + O(ε²)` is the top field before the last noise, with the remainder in the square norm.
`T = Q^n W − 1` is a map of the lattice of the level `n` that reads neighbours only, commutes with translations and has `T d = d T₀` with `T₀` zero on constants. So `T = d K + K' d` with `K, K'` that read neighbours only (the lattice has no cohomology), with bounds free of `n`. The gradient `d(Kv)` is a change of `h`; the last noise is `O(|dv|) + O(ε²)`. So `S_n(V) ≤ C ‖dv‖₂² + C ε⁴`.
COERCIVITY. Let `x` be small, `v̇ = 0`, `d*w_0 = 0`. Then `‖∇w_0‖₂ = ‖dw_0‖₂`, so `‖Z‖² ≤ B₀(Z)`, the noise `σ^n` counted on both sides. Besides `2 |σ^n|²` the second derivative of the last noises has `2 ∑ τ^n · φ`, `φ` the change of the second order of the top field. Every part of `φ` is at most `C Λ^b ‖Z‖²` in the square norm: `Q z_(n−1)` and `D²p^n` by lemma 2, `[ρ, dρ]` by `‖ρ‖₄ ‖dρ‖₄`, `|v| |ρ|²` by `‖v‖₄ ‖ρ‖₄²`, with lemma 3′. And `‖τ^n‖₂ ≤ C ε`. So with lemma 3

    D²Φ(x)[Z, Z]  ≥  (1 − C ε Λ^b) ‖Z‖² .                                                                                    (2.3)

ONE CHAIN. By theorem 1 and lemma 3′ every chain over `V` with an energy at most `C ε²` lies, after a gauge transformation, in the ball `‖x‖ ≤ C ε` of the linear space `d*a_0 = 0` (from `d*(Im u_0) = 0` to `d*a_0 = 0` is a step of the third order). On this ball `Φ` is uniformly convex by (2.3), read along straight lines in `(a_0, ξ, τ, η)`. So it has one least point there, and no other critical one; this is the least chain. The implicit function theorem gives the smoothness of `S_n` and (4), with lemma 3 for the second derivative.
(2) AND (3). `D²S_n(e^v)[w, w]` is the least value of `D²Φ` over the directions with `v̇ = w`. At the unit field this is the least value of `B₀` with `σ^n = w + dρ − Q w_(n−1)`, `w_k = Q w_(k−1) + σ^k`. The upper bound is `W`. The lower one: `dw = d Q^n w_0 + ∑_(i ≤ n) d Q^(n−i) σ^i`, so `‖dw‖₂ ≤ ‖dw_0‖₂ + ∑ C L^(−(n−i)) ‖σ^i‖₂ ≤ C B₀^(1/2)`. For (3) put the least direction of each of the two forms into the other one; both have a norm at most `C ‖∇w‖₂`, the last noises differ by `C ε Λ^b ‖∇w‖₂` in the square norm, by (2.2) and lemma 3′, and lemma 3 bounds the rest.
GAUGE DIRECTIONS. At a least chain `D²Φ` does not change when a gauge direction is added to `Z`: `Φ` is invariant and its first derivative is zero. For a function `λ` on `Z⁴` the direction moves `a_0` by `D_a λ = dλ + O(|a| |λ|)`, turns the frames, the deviations and the noises, and moves `h` by the weighted means `P^n λ`. The equation `d*D_a λ = d*w_0` has a solution, because `‖[a, λ]‖₂ ≤ C ‖a‖₄ ‖λ‖₄ ≤ C ε ‖∇λ‖₂` in four dimensions. So (2.3) bounds `‖dw_0‖₂² + ∑ ‖σ^k‖₂² + m₀ ∑ ‖∇ξ̇‖₂²` for every direction with `v̇ = 0`, in any gauge. NO LARGEST VALUE OF A FUNCTION ON THE FINEST LATTICE IS USED.
A LOCAL GAUGE. For a fall the gauge has to be local. For a direction `(Z, ρ)` with `v̇ = 0` near a place let `λ` make `L^(−2n) ‖w_0 − D_a λ‖₂² + ‖ρ − P^n λ‖₂²` least. Here `L^(−2n) ‖D_a λ‖₂² + ‖P^n λ‖₂² ≥ c L^(−4n) ‖λ‖₂²` (Poincaré in each cell), so `λ` depends on the direction with a fall `e^(−c dist/L^n)`. After this gauge direction is taken away

    L^(−n) ‖w_0‖₂ + ‖ρ‖₂  ≤  C ( ‖dw_0‖₂ + ∑_k L^(k−n) ‖σ^k‖₂ ) + C ε Λ^b ( … ) ,                                              (2.4)

also with a weight `e^(δ |z|/L^n)` in all the norms, `δ` small and absolute; the last bracket holds the numbers of the left side and is absorbed. For `W` and `Q^n` commute with `d`, so `1 − W Q^n = dJ + J'd` with `J, J'` that read within `C` cells and have norms at most `C L^n`; and `Q^n w_0 = dρ − σ^n + r`. So `λ = J w_0 + W₀ ρ` leaves `J' dw_0 − W(σ^n − r)`, up to `[a, λ]`.
THE FALL. Take a direction in the local gauge and the weight `θ = e^(δ |z|/L^n)`. The source is `D²Φ[Z, θ² Z]`, and this is `D²Φ[θZ, θZ]` up to commutators: one of `θ` with `d`, with `Q` or with `P` costs `δ L^(k−n)` times a field of the level `k`, and the sum over the levels is geometric by (Q1) and (2.4). So for small absolute `δ` the weighted squares are at most `C` times the source, by (2.3). ∎

## 3. Inside one cell: the field of the next lower level is smooth

Let `x` be the least chain over `V`, and look at the field `u_(n−1)` of the level below the top. Lengths are counted in links of `Λ_(n−1)`: a cell of the top has the side `L`. `𝔹_ρ` is the cube of fine sites with half side `ρ` round a site `z₀` of `Λ_(n−1)`, and

    ψ(ρ)²  =  the part of Φ(x) that reads 𝔹_ρ only, without the last step:  S_0 and the noises and deviations of the steps 1, …, n − 1 .

Let the energy of the chain within three cells of the top of `z₀` be at most `ε²`, the last step counted.

THEOREM 3. There is an absolute `θ > 0`, `θ < 1`, such that for `ε Λ^b ≤ c` and `16 ≤ ρ ≤ L/16`

    ψ(ρ)  ≤  C (ρ/L)^θ ε ,        and so every plaquette of u_(n−1) near z₀ is at most  C L^(−θ) ε .

No constant sees the number of levels, and `L` enters through `Λ` only.
PROOF. ONE COMPARISON. Use the gauge of theorem 1 in the box `𝔹_(4ρ)`: `‖a_0‖_H ≤ C ψ(4ρ)` there, and the levels up to `n − 1` are functions of `(a_0, ξ, τ)`. Let `χ` be one on `𝔹_ρ`, zero off `𝔹_(2ρ)`, with `|∇χ| ≤ C/ρ`. On the shell `𝔹_(3ρ) ∖ 𝔹_ρ` there is a function `λ` with

    ‖a_0 − dλ‖₂ ≤ C ρ ‖da_0‖₂  on the shell  (ρ in fine links),        ‖a_0 − dλ‖_H ≤ C ψ(4ρ)  on 𝔹_(3ρ) .                (3.1)

(Cover the shell by finitely many cubes of side `ρ/2` that lie in it; in each take the function that makes `a_0 − dλ_i` free of `d*`, so that (1) of the page on one step bounds it by `da_0`. The differences `λ_i − λ_j` are constants up to terms of the size of `da_0`; the shell has no loop that is not a boundary, so the constants can be chosen to agree up to such terms. Join the `λ_i` by a partition of unity and continue the function into `𝔹_ρ`. Everything here is linear: no largest value of a function is used.)
THE TEST. `Z = (χ² (a_0 − dλ); χ² ξ, χ² τ)`, `χ` read at the site or at the link of the level. `‖Z‖ ≤ C ψ(4ρ)`. The levels below the top change in `𝔹_(2ρ + 5)` only, because each step reads three halves of its cell; so nothing outside `𝔹_(3ρ)` moves, and at the top `V` and the frames of the last step are held.
As in lemma 3, with `DΦ` as an integral of `D²Φ` along the segment from the unit field, the derivative of the inner energy is

    ∑ da_0 · d(χ² (a_0 − dλ)) + 2 ∑ χ² |τ|² + 2 m₀ ∑ χ² |∇ξ|²  +  O(Λ^b ψ(4ρ)³)   ≥   c ψ(ρ)² − C (ψ(3ρ)² − ψ(ρ)²) − C Λ^b ψ(4ρ)³ ,

because `d dλ = 0`, and the term with `∇χ` is at most `C ρ^(−1) ‖da_0‖₂ ‖a_0 − dλ‖₂` on the shell. EVERY LEVEL ENTERS WITH ITS SQUARES AND WITH THE GOOD SIGN; the shell is paid once, at the finest level, not once for each level.
THE LAST STEP. The least chain is a joint least point over fields and frames, so the frames of the last step may be held. The field `u_(n−1)` moves by `w`, zero off `𝔹_(3ρ)`, with `‖w‖₄ ≤ C ‖Z‖`. The derivative of `2 N_ℓ` is at most `C |τ_ℓ| |DM_ℓ|`, and a line sum with the weights `w_y` gives `|DM_ℓ| ≤ L^(−3) ∑ |w_e| ≤ C (ρ/L)³ ‖w‖₄`.
The derivative of `X_y` at a held frame `s = σ e^ξ` is `m₀` times the difference of the derivatives of `Q_y` at `s` and at `σ`, at most `C m₀ ‖w‖₂ ‖∇ξ‖₂ ≤ C ρ ‖w‖₄ m₀^(1/2) X_y^(1/2)`. The frames are least for `N + X`: going back from `s` to `σ` would raise the noise by at most `C ε |τ| (avg |ξ|²)^(1/2) ≤ C ε |τ| L^(−1) (X_y/m₀)^(1/2)`. So `X_y^(1/2) ≤ C ε² L^(−1) m₀^(−1/2)`, and this derivative is at most `C (ρ/L) ε² ‖w‖₄`.
The sum of the two derivatives is zero. With `ψ(4ρ) ≤ C ε`:

    ψ(ρ)²  ≤  C₁ (ψ(4ρ)² − ψ(ρ)²) + C ε Λ^b ψ(4ρ)² + C (ρ/L) ε ψ(4ρ)     ⇒     ψ(ρ)²  ≤  θ₁ ψ(4ρ)² + C (ρ/L)² ε² ,

`θ₁ < 1` absolute, for `ε Λ^b` small. Go from `ρ = L/16` down by factors of 4: `ψ(ρ)² ≤ C (ρ/L)^(2θ) ε²` with `4^(−2θ) = max(θ₁, 1/8)`. At `ρ = 16` corollary 1 for the chain up to the level `n − 1` gives the plaquettes. ∎
It is the filling of holes, done in the finest field and in the noises of all levels at once. The exponent is small and not computed. A LARGER ONE: for the abelian tower the exponent is 2; a proof of `L^(−2)` at every level for fields of SU(2), by the balance of the force at one link, is under way on another road (`hand_20261210b/proofplan_1219/rp/plan_1224/kq`). The induction of section 6 reads one positive number.

COROLLARY 2 (THE SHIFT OF THE FRAMES). At the least chain every deviation has `X_y ≤ C ε⁴ L^(−2)/m₀ ≤ C ε⁴`: the frames of the least chain are the least frames of its fields up to a term of the second order. They are not equal to them, so the least value is always taken over fields and frames together. Hold the frames and move ONE link of the level `k − 1`: the derivative of `X_y` is at most `C m₀ ‖∇ξ_y‖₂ ≤ C m₀^(1/2) X_y^(1/2) ≤ C ε² L^(−1)`. So the balance of the force at one link is that of a chain with `X_y = 0`, up to a term of the second order in `ε` with the factor `L^(−1)`.

## 4. The lifts, and the unit field

COROLLARY 3 (THE CURL OF A LIFT AT EVERY PLAQUETTE). Let `V` be as in theorem 2, let `V` move at one link by a unit vector, and let `Y` be the derivative of `u_(n−1)`. In a gauge that follows the plaquette, its curl at each plaquette is at most `C Λ^b (L^(−θ/2) + ε)`.
PROOF. Move `V` at the link by the angle `t`, `|t| ≤ t₀`, and let `F(t)` be the logarithm of the plaquette of `u_(n−1)`. The energy near it is at most `C (ε + t₀)²`, so `|F(t)| ≤ C L^(−θ) (ε + t₀)` by theorem 3, and `|F''| ≤ C Λ^b` by theorem 2 (4). So `|F'(0)| ≤ |F(t₀) − F(−t₀)|/(2 t₀) + t₀ C Λ^b`. Take `t₀ = max(ε, L^(−θ/2))`. ∎
Both numbers are negative powers of `x` in the recursion, `ε` because the threshold of a clean field is one.

COROLLARY 4 (ONE MORE DIFFERENCE AT THE UNIT FIELD). At `V = 1` let `y` be the lift, at the level `n − 1`, of a unit vector at one link of `Λ_n`. For every direction `e` of `Λ_(n−1)`, with `Δ_e` the difference over one link: `‖d Δ_e y‖₂ ≤ C L^(−3/4)`.
PROOF. Let `H = D²S_(n−1)(1)`. At the unit field the frames drop out of the linear terms, and `H y = 2 Q* m` with `m` the noise of the last step; `d*m = 0`, because the rotations of the frames are free. `H` is the same for all translations of `Λ_(n−1)` (theorem 2 (2)), so `H Δ_e y = 2 Δ_e Q* m`, and

    c ‖dΔ_e y‖₂²  ≤  ⟨Δ_e y, H Δ_e y⟩  =  2 ⟨Δ_e y, Δ_e Q* m⟩ .

The right side does not see a gradient in `Δ_e y`, so `Δ_e y` may be taken with `d* = 0`, where `‖Δ_e y‖₄ ≤ C ‖dΔ_e y‖₂`. And `‖Δ_e Q* m‖_(4/3) ≤ C L^(−3/4)`: `Q* m` is at most `L^(−3) |m|`; across a face of a block it jumps by this much, at `C L³` links, which gives `(L³ L^(−4))^(3/4)`; along the lines it changes by `L^(−4) |m|` at `C L⁴` links, which gives `L^(−1)`; and `m` falls away from the link by theorem 2. ∎
So a form with a fall that is zero on gradients and has no part of the second order in the momentum is at most `C L^(−3/4)` times its size along two such lifts.

## 5. Clean fields with a large energy: `S_n` as a sum of local energies

In the recursion a field is `t`-clean, `t` a negative power of `x = log κ`, on `Z⁴` or on a torus, with at most `κ^C` cells. Near one place its energy is small, as a whole it need not be. `w₀ = x²`, `t w₀^C ≤ 1` for the absolute numbers `C` used here, and the sides of a torus are at least `20 w₀`.
THE PIECES. For a cell `c` of `Λ_n` let `U^((c))` be `U` cut off round `c`: in the radial gauge at `c`, where `U = e^a` and `|a_ℓ| ≤ C t |ℓ − c|`, it is `e^(χ a)` with `χ = 1` within `2 w₀` of `c` and `χ = 0` beyond `4 w₀`. It is a field on `Z⁴`, `C t`-clean, one up to gauge, and `‖∇(χ a)‖₂ ≤ C t w₀³`. So theorem 2 holds for it, with one least chain `x(U^((c)))`. Let `e_c(U)` be the energy of this chain in the cell `c` (each plaquette, link and site counted for one cell). DEFINITION:

    S_n(U)  =  ∑_c e_c(U) .                                                                                                  (5.1)

If the energy of `U` is small as a whole this is the least energy up to `κ^C e^(−c w₀)`, with its first three derivatives, by the fall in theorem 2 (4). `e^(−c w₀) = κ^(−c x)` is below every power of `κ`; I write TAILS for such terms.

LEMMA 4 (THE ENERGY OF THE LEAST CHAIN IS LOCAL). Let the energy of `U` be small as a whole, `x` its least chain, `A(ρ)` the energy of `x` within `ρ` cells of `c`. Then `A(1) ≤ C ∑_(j ≥ 0) θ^j E(U; within C(j + 1) cells of c)` with an absolute `θ < 1`.
PROOF. The test of theorem 3 on the scale of the cells, with the top. In the box of `ρ + C` cells take a gauge `U = e^u` with `‖u‖₂ ≤ C ρ ‖du‖₂`, and for the chain the local gauge of theorem 2, with `a_0, η, τ` for `w_0, ρ, σ` and with `u` as a further source:

    L^(−n) ‖a_0‖₂ + ‖η‖₂  ≤  C ( ‖da_0‖₂ + ∑_k L^(k−n) ‖τ^k‖₂ + ‖u‖₂ )      near every place, with constants that do not see ρ .

The direction `(χ² a_0; χ² ξ, χ² τ^k; χ² η)` with `v̇ = 0` has at the top `σ^n = χ² (τ^n − u)`, up to commutators of `χ²` on the shell. So `DΦ[Z] = 0` gives `c A(ρ) ≤ C (A(ρ + C) − A(ρ)) + C ε Λ^b A(ρ + C) + C ρ² E(U; ρ + C)`: the number in front of the shell does not grow with `ρ`, because the gauge is local. Go outward from `ρ = 1`; `A` is bounded as a whole. ∎

PROPOSITION 5. On the `t`-clean fields of this section `S_n` has:
(a) it does not change under gauge transformations, translations and reflections of `Λ_n`;
(b) a change of `U` beyond `4 w₀` from `c` does not change `e_c`: the exchange holds with nothing left beyond a layer of the width `8 w₀`;
(P1) if `U, U'` are equal off a region `G`, then `S_n(U') − S_n(U) ≤ C₂ E(U'; G⁺) − c₂ E(U; G) +` tails, `G⁺` the points within `6 w₀` of `G`;
(P2) let `U = e^a` near a set, and let `w, w'` be directions there. Then `|D²S_n(U)[w, w'] − D²S_n(1)[w, w']|` is at most `w₀^C` times the sum over the places of `f |w| |w'| + |a| |w| |dw'| + |a| |w'| |dw| + |a|² |w| |w'| + f |dw| |dw'|`, each product read within `4 w₀`, plus tails.
PROOF. (a) and (b) are in the definition. (P1): cells farther than `4 w₀` from `G` drop out. For the others `e_c(U) ≥ 0`, and by corollary 1 the sum of the `e_c(U)` within 16 cells of a place pays for `E(U)` there; so `∑ e_c(U) ≥ c₂ E(U; G) −` tails (two chains `x(U^((c)))`, `x(U^((c')))` with `|c − c'| ≤ 16` agree near `c` up to tails). And `∑ e_c(U') ≤ C₂ E(U'; G⁺) +` tails by lemma 4. Nothing has to be glued.
(P2): at one cell take the radial gauge there; `a` becomes `a^c` with `|a^c| ≤ C w₀ max f`, and `w` becomes `w^c = w + D_a λ` with `|w^c| ≤ C w₀ max |d_a w|`, `λ` a line sum of `w`, so `|λ| ≤ C w₀ max |w|`. Since `e_c` is invariant, `D²e_c(U)[w, w'] = D²e_c(U)[w^c, w'^c]` up to its first derivative, which is at most `C w₀^C max f`, times products of `λ` and `w'`: these are the terms `f |w| |w'|`. By lemma 3 and theorem 2 (4) `D²e_c(U)[w^c, w'^c] = D²e_c(1)[w^c, w'^c] + O(w₀^C max f max |dw| max |dw'|)`, and `d_a w − dw` is at most `|a| |w|`. At the unit field the sum of the `D²e_c(1)` is `D²S_n(1)`, and gradients drop out. ∎
Each product in (P2) is bounded by norms of `‖·‖₂` and `‖·‖₄` with exponents that add up to one, `‖f‖₂ ‖w‖₄ ‖w'‖₄` and so on, on cubes of any side. So this is (P2) of the page on one step with `ε w₀^C Λ^b` in the place of `ε`: a power of `x` with an absolute exponent, and the thresholds are chosen after it. No term `|a| |w| |w'|` with no derivative stands there.

## 6. What the recursion gets from this

THE STEP OVER `S_n`. Let `V` be a field of the level `n + 1`, `T_c`-clean, and, after the cut-off of section 11.2 of the recursion page, flat off a box of a side `x^C`, `x^C T_c` small. The functional is `S_n(U) + ∑ 2 N_ℓ + ∑ X_y`. By (5.1) and theorem 2 its least value is `S_(n+1)(V)` up to tails, and the least point is the top part of the least chain.
(K_L) HOLDS OVER EVERY `S_n` WITH CONSTANTS THAT DO NOT SEE `n`: one least field up to gauge, a second derivative at least `c` near it, the fall `e^(−c dist)` (theorem 2); its plaquettes at most `C L^(−θ)` times the root of the energy (theorem 3); the curl of a lift at most `C Λ^b (L^(−θ/2) + ε)` at every plaquette (corollary 3), and in the mean of the squares `C` for a unit vector at one link; at the unit field one more difference costs `L^(−3/4)` (corollary 4).
(G_L) HOLDS OVER EVERY `S_n`, by the page on one step, from (P1) and (P2) in proposition 5. There a field that is far from the least one is `T_r`-clean, as that page asks.
WHAT IT CHANGES IN SECTIONS 11.11 AND 11.12 OF THE RECURSION PAGE. The factor `λ` of one step is `C w₀^C L^(−θ)` in the place of `C L^(−2)`: a negative power of `x`, as soon as `C₅ θ` is above an absolute number. So

    g_j(t)  ≤  2 x^(a₀) g_(j+1)(2 λ t + s) + s ,      and after at most  x/(θ C₅ log x)  steps the argument is below 3 s ,

and the product of the factors `2 x^(a₀)` over so many steps is at most `κ^ω`, `ω ≤ (a₀ + 1)/(θ C₅)`. At the unit field `g_j(0) ≤ x^(a₀) L^(−3/4) g_(j+1)(0) + s`, which stays below `2 s` if `L^(3/4) ≥ 2 x^(a₀)`. The third derivative asks `x^(a₀) (g + Λ^b (L^(−θ/2) + ε)) ≤ 1/2`: a condition on `C₅` and on `P_c`. The order of the choices stays: absolute constants (`a₀`, `θ`, `C`), `P_c`, `P_r > P_c`, `C₅`, `κ*`.
In the definition of `G_j = F_j − κ_j S_j` the function `S_j` is (5.1). Section 11.3 of that page uses of `S` the properties (a), (b) and the comparison at its end, which is (P1).
Two lifts enter 1 (ii) of section 11.11 through `‖dY‖₂ ≤ C`, `‖Y‖₄ ≤ C` and the root of the energy of the background near the place, so no rate at single plaquettes is read there; three lifts read corollary 3.
SCOPE: couplings above `κ*`, which is a very large number, and levels with at least `20 w₀` cells a side.

## 7. Checks, and what would refute it

Folder `H/proofplan_1219/vf/tower`, `H` the folder `hand_20261210b`. `tower_form.c` (`tower_form.exe form L n 4`) computes `D²S_n(1)` for an abelian field in momentum space, where it is the inverse of one covariance: the averaged propagator plus half the square of the averages of each level. Column: the least value of `D²S_n(1)[v, v]/‖dv‖₂²` over a grid of coarse momenta and over small ones; the largest value is `1` at small momenta in every row.

    side L^n =          2       4       8       16      32      64
    L = 2             .1248   .1240   .1239   .1239   .1239     –
    L = 4               –     .1242     –     .1234     –     .1234
    L = 8               –       –     .1239     –       –     .1236
    one line, L = 2   .0833   .0285   .0122   .0056     –       –

The last row is the control: one straight line from the corner of the block in the place of the mean over the block. There the square norm does not contract, and the least value falls with every step, as it has to. This is theorem 2 (2) in the abelian case.
`tower_form.exe lift L n`: the largest curl of the least field one level below the top, times `L²`, over the largest curl of a coarse wave, for three waves: `.487, .540, .551, .554` for `L = 2`, `n = 1, …, 4`; `.534, .570` for `L = 4`, `n = 1, 2`; `.565` for `L = 8`, `n = 1`. So in the abelian case the exponent of theorem 3 is 2, uniformly in the depth.
WHAT WOULD REFUTE IT: a chain of small energy over a coarse field whose energy is larger by a factor that grows with the number of levels; a value in the first table that goes on falling with `n`; a least chain with a plaquette one level below the top that does not fall with `L`.
WHERE A READER SHOULD START: (iv) in the proof of theorem 1 (the square norm), then the paragraph HERE THE SUM OVER THE LEVELS IS PAID in lemma 3, lemma 3′ (the gauge function at the top), the local gauge in theorem 2, then the test in theorem 3.
