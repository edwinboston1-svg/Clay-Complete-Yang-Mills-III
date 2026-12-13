/-
  Aperanton/WilsonLatticeGroup4D.lean -- ΚΥΒΟΣ (`kybos`), lane B2 of 2026-11-15, parts 2 to 5:
  THE ACTION OF THE 384 SIGNED PERMUTATIONS OF THE FOUR AXES ON COMPATIBLE PERIODIC LATTICES,
  INVARIANCE OF HAAR MEASURE, THE WILSON ACTION, AND YANG-MILLS EXPECTATION, SITE REFLECTION OF
  EVERY AXIS, AND OSTERWALDER-SCHRADER REFLECTION POSITIVITY ACROSS EVERY AXIS.

  Serves: `DOCS/III-WILSON-LATTICE-GROUP-4D-THE-LATTICE-ACTION-AND-ALL-AXIS-REFLECTION-POSITIVITY.md`
          (completing statements 2 to 5 of lane B2 atop `SignedPermGroup4D` `de375c2df1`).

  What is proved here, for every compact topological group `G`, every continuous class function
  `s : G → ℝ` with `s(g u g⁻¹) = s(u)` and `s(u⁻¹) = s(u)`, and every coupling `β : ℝ`:
    1. `actSite`, `pullLink`, `actConf` (statement 2): for every `g : SignedPerm4` and compatible
       4D periodic lattices `N, N' : Fin 4 → ℕ` (`h : ∀ μ, N (g.perm μ) = N' μ`), covariant left
       action on `Site4D` and link configurations `(Link4D N → G) → (Link4D N' → G)` satisfying
       `actConf 1 _ U = U` and `actConf (g * k) _ U = actConf g _ (actConf k _ U)`, preserving the
       product Haar measure (`measurePreserving_actConf`), the Wilson action
       (`wilsonAction4D_actConf`), the partition function (`wilsonPartition4D_eq_of_signedPerm`),
       and the Yang-Mills expectation (`ymExpect4D_actConf`).
    2. `actConfIso`, `ymExpect4D_actConfIso`, `actConfAxis0Fix`, `ymExpect4D_actConfAxis0Fix`
       (statement 3): the two corollaries — the full 384-element group `SignedPerm4` acts as
       measure- and expectation-preserving symmetries on every isotropic 4-torus `fun _ ↦ L`, and
       the 48-element spatial subgroup `SignedPerm4.axis0Fix` acts as symmetries on every
       space-isotropic torus `fun μ ↦ if μ = 0 then L else M`.
    3. `reflSiteAxis`, `reflLinkConfigAxis` (statement 4): explicit site reflection along every
       axis `μ : Fin 4` (`x μ ↦ -x μ`, inverting links in direction `μ` at `-x μ - 1` and leaving
       links in directions `ν ≠ μ` uninverted at `-x μ`), agreeing at `μ = 0` with
       `ContinuumRungBridge4D.reflSite0` and `reflLinkConfig0`, involutive, and preserving
       `linkHaar4D`, `wilsonAction4D`, and `ymExpect4D`.
    4. `ymExpect4D_site_reflection_positive_axis` (statement 5): Osterwalder-Schrader site
       reflection positivity across EVERY coordinate axis `μ : Fin 4` whenever `N μ = 2 * n`
       (`0 < n`), for every continuous observable independent of the negative half-torus
       `isNegHalfLinkAxis μ n`.

  Scope (Law 51). Classical discrete hyperoctahedral symmetry and reflection positivity on finite
  4D Wilson lattices (`W = 0`). Discrete hypercubic symmetry is NOT continuous `O(4)` rotational
  invariance (`TaxicabKernel4D` satisfies the same 384 symmetries without `O(4)`), and the 4D
  continuum Yang-Mills mass gap is not proved here.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SignedPermGroup4D
import Aperanton.WilsonTimeSymmetries4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.flexible false
set_option linter.hashCommand false

open Filter Topology MeasureTheory

namespace Aperanton.LatticeGroup4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D
open SignedPerm4

noncomputable section

/-! ## 1. `zmodCast` and the action of `SignedPerm4` on `Site4D` -/

/-- Ring-preserving cast along an equality of moduli `m = n`. -/
def zmodCast {m n : ℕ} (h : m = n) (z : ZMod m) : ZMod n :=
  match h with
  | rfl => z

@[simp] lemma zmodCast_rfl {n : ℕ} (z : ZMod n) : zmodCast rfl z = z := rfl

lemma zmodCast_proof_irrel {m n : ℕ} (h₁ h₂ : m = n) (z : ZMod m) :
    zmodCast h₁ z = zmodCast h₂ z := rfl

@[simp] lemma zmodCast_trans {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (z : ZMod k) :
    zmodCast h₂ (zmodCast h₁ z) = zmodCast (h₁.trans h₂) z := by
  cases h₁; cases h₂; rfl

@[simp] lemma zmodCast_symm {m n : ℕ} (h : m = n) (z : ZMod m) :
    zmodCast h.symm (zmodCast h z) = z := by
  cases h; rfl

@[simp] lemma zmodCast_zero {m n : ℕ} (h : m = n) : zmodCast h (0 : ZMod m) = 0 := by
  cases h; rfl

@[simp] lemma zmodCast_one {m n : ℕ} (h : m = n) : zmodCast h (1 : ZMod m) = 1 := by
  cases h; rfl

@[simp] lemma zmodCast_neg {m n : ℕ} (h : m = n) (z : ZMod m) :
    zmodCast h (-z) = -zmodCast h z := by
  cases h; rfl

@[simp] lemma zmodCast_add {m n : ℕ} (h : m = n) (a b : ZMod m) :
    zmodCast h (a + b) = zmodCast h a + zmodCast h b := by
  cases h; rfl

@[simp] lemma zmodCast_sub {m n : ℕ} (h : m = n) (a b : ZMod m) :
    zmodCast h (a - b) = zmodCast h a - zmodCast h b := by
  cases h; rfl

@[simp] lemma zmodCast_val {m n : ℕ} (h : m = n) (z : ZMod m) :
    (zmodCast h z).val = z.val := by
  cases h; rfl

private lemma signed_zmodCast_comp {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
    (b₂ b₁ : Bool) (z : ZMod m₁) :
    (if (b₂ ^^ b₁) then -zmodCast (h₁.trans h₂) z else zmodCast (h₁.trans h₂) z) =
      (if b₂ then -zmodCast h₂ (if b₁ then -zmodCast h₁ z else zmodCast h₁ z)
       else zmodCast h₂ (if b₁ then -zmodCast h₁ z else zmodCast h₁ z)) := by
  cases h₁; cases h₂; cases b₂ <;> cases b₁ <;> simp

/-- Lattice side compatibility for `1 : SignedPerm4`. -/
lemma oneCompat (N : Fin 4 → ℕ) : ∀ μ, N ((1 : SignedPerm4).perm μ) = N μ := fun _ ↦ rfl

/-- Lattice side compatibility for `reflAxis μ`. -/
lemma reflAxisCompat (μ : Fin 4) (N : Fin 4 → ℕ) :
    ∀ ν, N ((reflAxis μ).perm ν) = N ν := fun _ ↦ rfl

/-- Lattice side compatibility for `g⁻¹` from compatibility for `g`. -/
lemma invCompat {g : SignedPerm4} {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ) :
    ∀ ν, N' (g⁻¹.perm ν) = N ν := fun ν ↦
  (h (g.perm⁻¹ ν)).symm.trans (congrArg N (g.perm.apply_symm_apply ν))

/-- Lattice side compatibility for a product `g * k`. -/
lemma mulCompat {g k : SignedPerm4} {N₁ N₂ N₃ : Fin 4 → ℕ}
    (hk : ∀ ν, N₁ (k.perm ν) = N₂ ν) (hg : ∀ μ, N₂ (g.perm μ) = N₃ μ) :
    ∀ μ, N₁ ((g * k).perm μ) = N₃ μ := fun μ ↦
  (hk (g.perm μ)).trans (hg μ)

/-- **Action of `g : SignedPerm4` on lattice sites** between compatible lattices `N` and `N'`. -/
def actSite (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ)
    (x : Site4D N) : Site4D N' :=
  fun μ ↦
    let z : ZMod (N' μ) := zmodCast (h μ) (x (g.perm μ))
    if g.neg μ then -z else z

lemma actSite_apply (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ)
    (x : Site4D N) (μ : Fin 4) :
    actSite g h x μ =
      if g.neg μ then -zmodCast (h μ) (x (g.perm μ)) else zmodCast (h μ) (x (g.perm μ)) := rfl

lemma actSite_congr_elem {g₁ g₂ : SignedPerm4} (heq : g₁ = g₂) {N N' : Fin 4 → ℕ}
    (h₁ : ∀ μ, N (g₁.perm μ) = N' μ) (h₂ : ∀ μ, N (g₂.perm μ) = N' μ) (x : Site4D N) :
    actSite g₁ h₁ x = actSite g₂ h₂ x := by
  subst heq
  rfl

@[simp] theorem actSite_one {N : Fin 4 → ℕ}
    (h : ∀ μ, N ((1 : SignedPerm4).perm μ) = N μ := oneCompat N) (x : Site4D N) :
    actSite 1 h x = x := by
  have hc : actSite 1 h x = actSite 1 (oneCompat N) x := rfl
  rw [hc]
  funext μ
  rfl

/-- **Covariant group-action law on `Site4D`.** -/
theorem actSite_mul (g k : SignedPerm4) {N₁ N₂ N₃ : Fin 4 → ℕ}
    (hk : ∀ ν, N₁ (k.perm ν) = N₂ ν) (hg : ∀ μ, N₂ (g.perm μ) = N₃ μ) (x : Site4D N₁) :
    actSite (g * k) (mulCompat hk hg) x = actSite g hg (actSite k hk x) := by
  funext μ
  exact signed_zmodCast_comp (hk (g.perm μ)) (hg μ) (g.neg μ) (k.neg (g.perm μ))
    (x (k.perm (g.perm μ)))

@[simp] theorem actSite_inv_left (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (x : Site4D N) :
    actSite g⁻¹ (invCompat h) (actSite g h x) = x :=
  (actSite_mul g⁻¹ g h (invCompat h) x).symm.trans
    ((actSite_congr_elem (inv_mul_cancel g) _ (oneCompat N) x).trans (actSite_one (oneCompat N) x))

@[simp] theorem actSite_inv_right (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (y : Site4D N') :
    actSite g h (actSite g⁻¹ (invCompat h) y) = y :=
  (actSite_mul g g⁻¹ (invCompat h) h y).symm.trans
    ((actSite_congr_elem (mul_inv_cancel g) _ (oneCompat N') y).trans (actSite_one (oneCompat N') y))

/-- Equivalence of `Site4D N` and `Site4D N'` induced by `g : SignedPerm4`. -/
def actSiteEquiv (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ) :
    Site4D N ≃ Site4D N' where
  toFun := actSite g h
  invFun := actSite g⁻¹ (invCompat h)
  left_inv := actSite_inv_left g h
  right_inv := actSite_inv_right g h

/-- Agreement of `actSite (reflAxis 0)` with `ContinuumRungBridge4D.reflSite0`. -/
theorem actSite_reflAxis0 {N : Fin 4 → ℕ}
    (h : ∀ μ, N ((reflAxis 0).perm μ) = N μ := reflAxisCompat 0 N) (x : Site4D N) :
    actSite (reflAxis 0) h x = reflSite0 x := by
  have hc : actSite (reflAxis 0) h x = actSite (reflAxis 0) (reflAxisCompat 0 N) x := rfl
  rw [hc]
  funext μ
  rw [actSite_apply]
  by_cases hμ : μ = 0
  · subst hμ
    simp [reflSite0]
  · simp [reflSite0, hμ]

/-- **Shift transport law for `actSite`**: updating `x` at `g.perm μ` by `+ c` updates `actSite g h x`
at `μ` by `± zmodCast (h μ) c`. -/
lemma actSite_update_add (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ)
    (x : Site4D N) (μ : Fin 4) (c : ZMod (N (g.perm μ))) :
    actSite g h (Function.update x (g.perm μ) (x (g.perm μ) + c)) =
      Function.update (actSite g h x) μ
        (actSite g h x μ + if g.neg μ then -zmodCast (h μ) c else zmodCast (h μ) c) := by
  funext κ
  by_cases hκ : κ = μ
  · subst hκ
    simp only [actSite_apply, Function.update_self, zmodCast_add]
    cases g.neg κ <;> simp [neg_add_rev, add_comm]
  · have hp : g.perm κ ≠ g.perm μ := fun e ↦ hκ (g.perm.injective e)
    simp [actSite_apply, hκ, hp]

/-! ## 2. Links and gauge configurations: `pullLink`, `actConf`, composition, Haar invariance -/

/-- Backward unit step along axis `α` on `Site4D N`. -/
def backSite {N : Fin 4 → ℕ} (x : Site4D N) (α : Fin 4) : Site4D N :=
  Function.update x α (x α - 1)

@[simp] lemma backSite_shiftSite4D {N : Fin 4 → ℕ} (x : Site4D N) (α : Fin 4) :
    backSite (shiftSite4D x α) α = x := by
  funext ν
  by_cases hν : ν = α
  · subst hν
    simp only [backSite, shiftSite4D, Function.update_self]
    ring
  · simp [backSite, shiftSite4D, hν]

@[simp] lemma shiftSite4D_backSite {N : Fin 4 → ℕ} (x : Site4D N) (α : Fin 4) :
    shiftSite4D (backSite x α) α = x := by
  funext ν
  by_cases hν : ν = α
  · subst hν
    simp only [backSite, shiftSite4D, Function.update_self]
    ring
  · simp [backSite, shiftSite4D, hν]

/-- Preimage of a target link `e : Link4D N'` on the source lattice `Link4D N`. -/
def pullLink (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ)
    (e : Link4D N') : Link4D N :=
  let x := actSite g⁻¹ (invCompat h) e.1
  if g.neg e.2 then (backSite x (g.perm e.2), g.perm e.2) else (x, g.perm e.2)

@[simp] lemma pullLink_snd (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ)
    (e : Link4D N') : (pullLink g h e).2 = g.perm e.2 := by
  unfold pullLink
  dsimp only
  split_ifs <;> rfl

lemma pullLink_congr_elem {g₁ g₂ : SignedPerm4} (heq : g₁ = g₂) {N N' : Fin 4 → ℕ}
    (h₁ : ∀ μ, N (g₁.perm μ) = N' μ) (h₂ : ∀ μ, N (g₂.perm μ) = N' μ) (e : Link4D N') :
    pullLink g₁ h₁ e = pullLink g₂ h₂ e := by
  subst heq
  rfl

@[simp] theorem pullLink_one {N : Fin 4 → ℕ}
    (h : ∀ μ, N ((1 : SignedPerm4).perm μ) = N μ := oneCompat N) (e : Link4D N) :
    pullLink 1 h e = e := by
  have hc : pullLink 1 h e = pullLink 1 (oneCompat N) e := rfl
  rw [hc]
  rcases e with ⟨x, μ⟩
  have hx : actSite (1 : SignedPerm4)⁻¹ (invCompat (oneCompat N)) x = x :=
    (actSite_congr_elem inv_one _ (oneCompat N) x).trans (actSite_one (oneCompat N) x)
  simp [pullLink, hx]

/-- **Contravariant composition of `pullLink`**: `pullLink (g * k) = pullLink k ∘ pullLink g`. -/
theorem pullLink_mul (g k : SignedPerm4) {N₁ N₂ N₃ : Fin 4 → ℕ}
    (hk : ∀ ν, N₁ (k.perm ν) = N₂ ν) (hg : ∀ μ, N₂ (g.perm μ) = N₃ μ) (e : Link4D N₃) :
    pullLink (g * k) (mulCompat hk hg) e = pullLink k hk (pullLink g hg e) := by
  rcases e with ⟨y, μ⟩
  set x : Site4D N₁ := actSite k⁻¹ (invCompat hk) (actSite g⁻¹ (invCompat hg) y)
  have hx_mul : actSite (g * k)⁻¹ (invCompat (mulCompat hk hg)) y = x := by
    rw [actSite_congr_elem (mul_inv_rev g k) _ (mulCompat (invCompat hg) (invCompat hk)),
      actSite_mul]
  set ν : Fin 4 := k.perm (g.perm μ)
  have hkp : k⁻¹.perm ν = g.perm μ := by
    simp [ν]
  have hkn : k⁻¹.neg ν = k.neg (g.perm μ) := by
    simp [ν]
  have hback_w : actSite k⁻¹ (invCompat hk) (backSite (actSite g⁻¹ (invCompat hg) y) (g.perm μ)) =
      Function.update x ν (x ν + if k.neg (g.perm μ) then 1 else -1) := by
    have heq_bw : backSite (actSite g⁻¹ (invCompat hg) y) (g.perm μ) =
        Function.update (actSite g⁻¹ (invCompat hg) y) (k⁻¹.perm ν)
          (actSite g⁻¹ (invCompat hg) y (k⁻¹.perm ν) + (-1)) := by
      rw [hkp]
      funext κ
      by_cases hκ : κ = g.perm μ
      · subst hκ; simp [backSite, sub_eq_add_neg]
      · simp [backSite, hκ]
    rw [heq_bw, actSite_update_add k⁻¹ (invCompat hk) (actSite g⁻¹ (invCompat hg) y) ν (-1), hkn]
    simp only [zmodCast_neg, zmodCast_one, neg_neg]
    rfl
  unfold pullLink
  dsimp only
  rw [hx_mul, mul_neg_apply, mul_perm, Equiv.Perm.mul_apply]
  cases hg_neg : g.neg μ <;> cases hk_neg : k.neg (g.perm μ)
  · simp only [Bool.xor_false, ↓reduceIte, Bool.false_eq_true, hk_neg]
    rfl
  · simp only [Bool.xor_true, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, hk_neg]
    rfl
  · simp only [Bool.xor_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, hk_neg, hback_w]
    refine Prod.ext ?_ rfl
    funext κ
    by_cases hκ : κ = ν
    · subst hκ; simp [ν, backSite, sub_eq_add_neg]
    · simp [ν, backSite, hκ]
  · simp only [Bool.xor_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true, hk_neg, hback_w]
    have hsh : Function.update x ν (x ν + 1) = shiftSite4D x ν := rfl
    rw [hsh, backSite_shiftSite4D]

@[simp] theorem pullLink_inv_left (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (e : Link4D N') :
    pullLink g⁻¹ (invCompat h) (pullLink g h e) = e :=
  (pullLink_mul g g⁻¹ (invCompat h) h e).symm.trans
    ((pullLink_congr_elem (mul_inv_cancel g) _ (oneCompat N') e).trans (pullLink_one (oneCompat N') e))

@[simp] theorem pullLink_inv_right (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (d : Link4D N) :
    pullLink g h (pullLink g⁻¹ (invCompat h) d) = d :=
  (pullLink_mul g⁻¹ g h (invCompat h) d).symm.trans
    ((pullLink_congr_elem (inv_mul_cancel g) _ (oneCompat N) d).trans (pullLink_one (oneCompat N) d))

/-- Equivalence of `Link4D N'` and `Link4D N` induced by `pullLink g h`. -/
def pullLinkEquiv (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ) :
    Link4D N' ≃ Link4D N where
  toFun := pullLink g h
  invFun := pullLink g⁻¹ (invCompat h)
  left_inv := pullLink_inv_left g h
  right_inv := pullLink_inv_right g h

/-- **Action of `g : SignedPerm4` on 4D gauge configurations** between compatible lattices `N, N'`. -/
def actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ)
    {G : Type*} [Group G] (U : Link4D N → G) (e : Link4D N') : G :=
  if g.neg e.2 then (U (pullLink g h e))⁻¹ else U (pullLink g h e)

lemma actConf_congr_elem {g₁ g₂ : SignedPerm4} (heq : g₁ = g₂) {N N' : Fin 4 → ℕ}
    (h₁ : ∀ μ, N (g₁.perm μ) = N' μ) (h₂ : ∀ μ, N (g₂.perm μ) = N' μ)
    {G : Type*} [Group G] (U : Link4D N → G) :
    actConf g₁ h₁ U = actConf g₂ h₂ U := by
  subst heq
  rfl

@[simp] theorem actConf_one {N : Fin 4 → ℕ}
    (h : ∀ μ, N ((1 : SignedPerm4).perm μ) = N μ := oneCompat N)
    {G : Type*} [Group G] (U : Link4D N → G) :
    actConf 1 h U = U := by
  have hc : actConf 1 h U = actConf 1 (oneCompat N) U := rfl
  rw [hc]
  funext e
  simp [actConf]

/-- **Covariant group-action law on 4D gauge configurations.** -/
theorem actConf_mul (g k : SignedPerm4) {N₁ N₂ N₃ : Fin 4 → ℕ}
    (hk : ∀ ν, N₁ (k.perm ν) = N₂ ν) (hg : ∀ μ, N₂ (g.perm μ) = N₃ μ)
    {G : Type*} [Group G] (U : Link4D N₁ → G) :
    actConf (g * k) (mulCompat hk hg) U = actConf g hg (actConf k hk U) := by
  funext e
  unfold actConf
  rw [pullLink_mul g k hk hg e, pullLink_snd g hg e, mul_neg_apply]
  cases g.neg e.2 <;> cases k.neg (g.perm e.2) <;>
    simp [Bool.xor_false, Bool.xor_true, inv_inv]

@[simp] theorem actConf_inv_left (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) {G : Type*} [Group G] (U : Link4D N → G) :
    actConf g⁻¹ (invCompat h) (actConf g h U) = U :=
  (actConf_mul g⁻¹ g h (invCompat h) U).symm.trans
    ((actConf_congr_elem (inv_mul_cancel g) _ (oneCompat N) U).trans (actConf_one (oneCompat N) U))

@[simp] theorem actConf_inv_right (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) {G : Type*} [Group G] (V : Link4D N' → G) :
    actConf g h (actConf g⁻¹ (invCompat h) V) = V :=
  (actConf_mul g g⁻¹ (invCompat h) h V).symm.trans
    ((actConf_congr_elem (mul_inv_cancel g) _ (oneCompat N') V).trans (actConf_one (oneCompat N') V))

/-- Agreement of `pullLink (reflAxis 0)` with `ContinuumRungBridge4D.reflLinkPerm0`. -/
theorem pullLink_reflAxis0 {N : Fin 4 → ℕ}
    (h : ∀ μ, N ((reflAxis 0).perm μ) = N μ := reflAxisCompat 0 N) (e : Link4D N) :
    pullLink (reflAxis 0) h e = reflLinkPerm0 e := by
  have hc : pullLink (reflAxis 0) h e = pullLink (reflAxis 0) (reflAxisCompat 0 N) e := rfl
  rw [hc]
  rcases e with ⟨y, μ⟩
  have hx : actSite (reflAxis 0)⁻¹ (invCompat (reflAxisCompat 0 N)) y = reflSite0 y :=
    (actSite_congr_elem (reflAxis_inv 0) _ (reflAxisCompat 0 N) y).trans
      (actSite_reflAxis0 (reflAxisCompat 0 N) y)
  unfold pullLink
  dsimp only
  rw [hx]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [reflAxis_neg_apply, decide_true, ↓reduceIte, reflAxis_perm, Equiv.Perm.one_apply,
      reflLinkPerm0_apply, Prod.mk.injEq, and_true]
    funext ν
    by_cases hν : ν = 0
    · subst hν; simp [backSite, reflSite0]
    · simp [backSite, reflSite0, hν]
  · simp [hμ, reflLinkPerm0_apply]

/-- Agreement of `actConf (reflAxis 0)` with `ContinuumRungBridge4D.reflLinkConfig0`. -/
theorem actConf_reflAxis0 {N : Fin 4 → ℕ}
    (h : ∀ μ, N ((reflAxis 0).perm μ) = N μ := reflAxisCompat 0 N)
    {G : Type*} [Group G] (U : Link4D N → G) :
    actConf (reflAxis 0) h U = reflLinkConfig0 U := by
  have hc : actConf (reflAxis 0) h U = actConf (reflAxis 0) (reflAxisCompat 0 N) U := rfl
  rw [hc]
  funext e
  unfold actConf reflLinkConfig0
  rw [pullLink_reflAxis0 (reflAxisCompat 0 N) e]
  by_cases hμ : e.2 = 0
  · simp [hμ]
  · simp [hμ]

section HaarMeasure

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem continuous_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ) :
    Continuous (actConf g h : (Link4D N → G) → (Link4D N' → G)) := by
  refine continuous_pi fun e ↦ ?_
  by_cases hneg : g.neg e.2
  · have hfn : (fun U : Link4D N → G ↦ actConf g h U e) = fun U ↦ (U (pullLink g h e))⁻¹ := by
      funext U; simp [actConf, hneg]
    rw [hfn]
    exact (continuous_apply (pullLink g h e)).inv
  · have hfn : (fun U : Link4D N → G ↦ actConf g h U e) = fun U ↦ U (pullLink g h e) := by
      funext U; simp [actConf, hneg]
    rw [hfn]
    exact continuous_apply (pullLink g h e)

/-- Measurable equivalence of gauge configurations induced by `g : SignedPerm4`. -/
def actConfEquiv (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (h : ∀ μ, N (g.perm μ) = N' μ) :
    (Link4D N → G) ≃ᵐ (Link4D N' → G) where
  toFun := actConf g h
  invFun := actConf g⁻¹ (invCompat h)
  left_inv := actConf_inv_left g h
  right_inv := actConf_inv_right g h
  measurable_toFun := (continuous_actConf G g h).measurable
  measurable_invFun := (continuous_actConf G g⁻¹ (invCompat h)).measurable

lemma actConfEquiv_apply (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (h : ∀ μ, N (g.perm μ) = N' μ)
    (U : Link4D N → G) : actConfEquiv G g h U = actConf g h U := rfl

omit [T2Space G] in
/-- **HAAR MEASURE INVARIANCE UNDER EVERY `SignedPerm4`** between compatible lattices `N, N'`. -/
theorem measurePreserving_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (h : ∀ μ, N (g.perm μ) = N' μ) :
    MeasurePreserving (actConf g h : (Link4D N → G) → (Link4D N' → G))
      (linkHaar4D G N) (linkHaar4D G N') := by
  have hmeas : Measurable (actConf g h : (Link4D N → G) → (Link4D N' → G)) :=
    (continuous_actConf G g h).measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let eqv : Link4D N' ≃ Link4D N := pullLinkEquiv g h
  let t : Link4D N → Set G := fun d ↦
    let e := eqv.symm d
    if g.neg e.2 then Inv.inv ⁻¹' (s e) else s e
  have hpre : (actConf g h : (Link4D N → G) → (Link4D N' → G)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi t := by
    ext U
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hU d
      set e := eqv.symm d
      have hd : pullLink g h e = d := eqv.apply_symm_apply d
      have he := hU e
      unfold actConf at he
      rw [hd] at he
      by_cases hneg : g.neg e.2
      · simp only [t, e, hneg, ↓reduceIte, Set.mem_preimage]
        simpa [hneg] using he
      · simp only [t, e, hneg, ↓reduceIte]
        simpa [hneg] using he
    · intro hU e
      set d := pullLink g h e
      have he : eqv.symm d = e := eqv.symm_apply_apply e
      have hd := hU d
      unfold actConf
      by_cases hneg : g.neg e.2
      · simp only [t, he, hneg, ↓reduceIte, Set.mem_preimage] at hd
        simpa [hneg] using hd
      · simp only [t, he, hneg, ↓reduceIte] at hd
        simpa [hneg] using hd
  rw [hpre, Measure.pi_pi]
  rw [← Equiv.prod_comp eqv.symm (fun e : Link4D N' ↦ probHaar G (s e))]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  set e := eqv.symm d
  by_cases hneg : g.neg e.2
  · simp only [t, e, hneg, ↓reduceIte]
    have hinv : MeasurePreserving (Inv.inv : G → G) (probHaar G) (probHaar G) :=
      ⟨continuous_inv.measurable, probHaar_inv G⟩
    exact hinv.measure_preimage (hs e).nullMeasurableSet
  · simp [t, e, hneg]

end HaarMeasure

/-! ## 3. Invariance of `wilsonAction4D`, `wilsonBoltzmann4D`, `wilsonPartition4D`, `ymExpect4D` -/

/-- Pure axis-permutation invariance of `wilsonAction4D` between compatible lattices `N, N'`. -/
theorem wilsonAction4D_actConf_ofPerm (σ : Equiv.Perm (Fin 4)) {N N' : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (h : ∀ μ, N (σ μ) = N' μ)
    {G : Type*} [Group G] (s : G → ℝ) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (U : Link4D N → G) :
    wilsonAction4D s β (actConf (ofPerm σ) h U) = wilsonAction4D s β U := by
  let hσ : ∀ μ, N ((ofPerm σ).perm μ) = N' μ := h
  change wilsonAction4D s β (actConf (ofPerm σ) hσ U) = wilsonAction4D s β U
  unfold wilsonAction4D
  congr 1
  let ePlaq : Plaquette4D N' ≃ Plaquette4D N :=
    (actSiteEquiv (ofPerm σ) hσ).symm.prodCongr (permPlane4D σ)
  rw [← Equiv.sum_comp ePlaq.symm (fun p : Plaquette4D N' ↦
    s (plaquetteHolonomy4D (actConf (ofPerm σ) hσ U) p))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨x, ⟨⟨α, γ⟩, hαγ⟩⟩
  obtain ⟨⟨⟨a, b⟩, hab⟩, hperm, hplane⟩ : ∃ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      permPlane4D σ pq = ⟨(α, γ), hαγ⟩ ∧
        ePlaq.symm (x, ⟨(α, γ), hαγ⟩) = (actSite (ofPerm σ) hσ x, pq) := by
    refine ⟨(permPlane4D σ).symm ⟨(α, γ), hαγ⟩, (permPlane4D σ).apply_symm_apply _, ?_⟩
    rfl
  rw [hplane]
  set y : Site4D N' := actSite (ofPerm σ) hσ x
  have hpull_shift : ∀ c : Fin 4,
      actSite (ofPerm σ)⁻¹ (invCompat hσ) (shiftSite4D y c) =
        shiftSite4D x (σ c) := fun c ↦ by
    have hfw : actSite (ofPerm σ) hσ (shiftSite4D x (σ c)) = shiftSite4D y c := by
      have hupd := actSite_update_add (ofPerm σ) hσ x c 1
      rw [zmodCast_one (hσ c)] at hupd
      simp only [ofPerm_perm, ofPerm_neg_apply, ↓reduceIte, Bool.false_eq_true] at hupd
      exact hupd
    rw [← hfw, actSite_inv_left (ofPerm σ) hσ]
  have hlink : ∀ (z : Site4D N') (c : Fin 4),
      actConf (ofPerm σ) hσ U (z, c) =
        U (actSite (ofPerm σ)⁻¹ (invCompat hσ) z, σ c) := fun z c ↦ by
    simp [actConf, pullLink]
  have hxy : actSite (ofPerm σ)⁻¹ (invCompat hσ) y = x :=
    actSite_inv_left (ofPerm σ) hσ x
  by_cases hlt : σ a < σ b
  · have hpq : permPlane4D σ ⟨(a, b), hab⟩ = ⟨(σ a, σ b), hlt⟩ := by
      simp [permPlane4D, hlt]
    have heq_pair : (σ a, σ b) = (α, γ) := Subtype.ext_iff.mp (hpq.symm.trans hperm)
    have hα : σ a = α := (Prod.mk.inj heq_pair).1
    have hγ : σ b = γ := (Prod.mk.inj heq_pair).2
    simp only [plaquetteHolonomy4D, hlink, hpull_shift, hxy, hα, hγ]
  · have hgt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hlt)
      (fun heq ↦ (ne_of_lt hab) (σ.injective heq.symm))
    have hpq : permPlane4D σ ⟨(a, b), hab⟩ = ⟨(σ b, σ a), hgt⟩ := by
      simp [permPlane4D, hlt]
    have heq_pair : (σ b, σ a) = (α, γ) := Subtype.ext_iff.mp (hpq.symm.trans hperm)
    have hα : σ b = α := (Prod.mk.inj heq_pair).1
    have hγ : σ a = γ := (Prod.mk.inj heq_pair).2
    simp only [plaquetteHolonomy4D, hlink, hpull_shift, hxy, hα, hγ]
    have hinv_hol : U (x, γ) * U (shiftSite4D x γ, α) *
          (U (shiftSite4D x α, γ))⁻¹ * (U (x, α))⁻¹ =
        (U (x, α) * U (shiftSite4D x α, γ) *
          (U (shiftSite4D x γ, α))⁻¹ * (U (x, γ))⁻¹)⁻¹ := by
      group
    rw [hinv_hol, hs_inv]

/-- Site-reflection invariance of `wilsonAction4D` along EVERY axis `μ : Fin 4`. -/
theorem wilsonAction4D_actConf_reflAxis (μ : Fin 4) {N : Fin 4 → ℕ} [∀ ν, NeZero (N ν)]
    (h : ∀ ν, N ((reflAxis μ).perm ν) = N ν := reflAxisCompat μ N)
    {G : Type*} [Group G] (s : G → ℝ) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (U : Link4D N → G) :
    wilsonAction4D s β (actConf (reflAxis μ) h U) = wilsonAction4D s β U := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  let N₀ : Fin 4 → ℕ := fun ν ↦ N (σ ν)
  let _ : ∀ ν, NeZero (N₀ ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  have h₁ : ∀ ν, N ((ofPerm σ).perm ν) = N₀ ν := fun _ ↦ rfl
  have h₂ : ∀ ν, N₀ ((ofPerm σ).perm ν) = N ν := fun ν ↦ congrArg N (Equiv.swap_apply_self 0 μ ν)
  have hconj : ofPerm σ * reflAxis 0 * ofPerm σ = reflAxis μ := by
    have hinv : (ofPerm σ)⁻¹ = ofPerm σ := by
      rw [← ofPerm_inv, Equiv.swap_inv]
    have hc := ofPerm_conj_reflAxis σ 0
    rw [hinv, Equiv.swap_apply_left] at hc
    exact hc
  have hdecomp : actConf (reflAxis μ) h U =
      actConf (ofPerm σ) h₂ (actConf (reflAxis 0) (reflAxisCompat 0 N₀) (actConf (ofPerm σ) h₁ U)) := by
    rw [← actConf_mul, ← actConf_mul]
    exact actConf_congr_elem hconj.symm h _ U
  rw [hdecomp, wilsonAction4D_actConf_ofPerm σ h₂ s hs_inv, actConf_reflAxis0 (reflAxisCompat 0 N₀),
    wilsonAction4D_reflLinkConfig0 s hs_conj hs_inv, wilsonAction4D_actConf_ofPerm σ h₁ s hs_inv]

/-- Pure sign-flip element `⟨1, f⟩ : SignedPerm4`. -/
def signElem (f : Fin 4 → Bool) : SignedPerm4 := ⟨1, f⟩

lemma signElemCompat (f : Fin 4 → Bool) (N : Fin 4 → ℕ) :
    ∀ ν, N ((signElem f).perm ν) = N ν := fun _ ↦ rfl

lemma signedPerm4_eq_signElem_mul_ofPerm (g : SignedPerm4) :
    g = signElem g.neg * ofPerm g.perm := by
  ext μ
  · simp [signElem]
  · simp [signElem]

lemma signElem_eq_prod_reflAxis (f : Fin 4 → Bool) :
    signElem f =
      ((if f 0 then reflAxis 0 else 1) *
       (if f 1 then reflAxis 1 else 1)) *
      (if f 2 then reflAxis 2 else 1) *
      (if f 3 then reflAxis 3 else 1) := by
  have hp : ∀ (κ : Fin 4) (b : Bool), (if b then reflAxis κ else 1).perm = 1 := by
    intro κ b; cases b <;> rfl
  have hn : ∀ (κ μ : Fin 4) (b : Bool),
      (if b then reflAxis κ else 1).neg μ = (b && decide (μ = κ)) := by
    intro κ μ b; cases b <;> simp
  ext μ
  · simp only [signElem, mul_perm, hp, mul_one]
  · simp only [signElem, mul_neg_apply, mul_perm, hp, Equiv.Perm.mul_def, Equiv.Perm.one_apply,
      Equiv.trans_apply, hn]
    fin_cases μ <;> simp

/-- **STATEMENT 2 (`wilsonAction4D_actConf`)**: `wilsonAction4D` is invariant under EVERY
`g : SignedPerm4` between compatible lattices `N, N'`. -/
theorem wilsonAction4D_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (h : ∀ μ, N (g.perm μ) = N' μ)
    {G : Type*} [Group G] (s : G → ℝ) (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (U : Link4D N → G) :
    wilsonAction4D s β (actConf g h U) = wilsonAction4D s β U := by
  have hopt : ∀ (κ : Fin 4) (b : Bool)
      (hb : ∀ ν, N' ((if b then reflAxis κ else 1).perm ν) = N' ν) (V : Link4D N' → G),
      wilsonAction4D s β (actConf (if b then reflAxis κ else 1) hb V) = wilsonAction4D s β V := by
    intro κ b
    cases b <;> intro hb V
    · exact congrArg (wilsonAction4D s β) (actConf_one hb V)
    · exact wilsonAction4D_actConf_reflAxis κ hb s hs_conj hs_inv β V
  have hsign : ∀ V : Link4D N' → G,
      wilsonAction4D s β (actConf (signElem g.neg) (signElemCompat g.neg N') V) =
        wilsonAction4D s β V := by
    intro V
    set e0 : SignedPerm4 := if g.neg 0 then reflAxis 0 else 1
    set e1 : SignedPerm4 := if g.neg 1 then reflAxis 1 else 1
    set e2 : SignedPerm4 := if g.neg 2 then reflAxis 2 else 1
    set e3 : SignedPerm4 := if g.neg 3 then reflAxis 3 else 1
    have hp0 : ∀ ν, N' (e0.perm ν) = N' ν := fun ν ↦ by dsimp [e0]; cases g.neg 0 <;> rfl
    have hp1 : ∀ ν, N' (e1.perm ν) = N' ν := fun ν ↦ by dsimp [e1]; cases g.neg 1 <;> rfl
    have hp2 : ∀ ν, N' (e2.perm ν) = N' ν := fun ν ↦ by dsimp [e2]; cases g.neg 2 <;> rfl
    have hp3 : ∀ ν, N' (e3.perm ν) = N' ν := fun ν ↦ by dsimp [e3]; cases g.neg 3 <;> rfl
    have hfac : actConf (signElem g.neg) (signElemCompat g.neg N') V =
        actConf e0 hp0 (actConf e1 hp1 (actConf e2 hp2 (actConf e3 hp3 V))) := by
      rw [← actConf_mul, ← actConf_mul, ← actConf_mul]
      exact actConf_congr_elem (signElem_eq_prod_reflAxis g.neg) (signElemCompat g.neg N') _ V
    rw [hfac, hopt 0 (g.neg 0) hp0, hopt 1 (g.neg 1) hp1, hopt 2 (g.neg 2) hp2, hopt 3 (g.neg 3) hp3]
  let hp : ∀ μ, N ((ofPerm g.perm).perm μ) = N' μ := h
  have hfull : actConf g h U =
      actConf (signElem g.neg) (signElemCompat g.neg N') (actConf (ofPerm g.perm) hp U) := by
    rw [← actConf_mul]
    exact actConf_congr_elem (signedPerm4_eq_signElem_mul_ofPerm g) h _ U
  rw [hfull, hsign, wilsonAction4D_actConf_ofPerm g.perm h s hs_inv]

theorem wilsonBoltzmann4D_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (h : ∀ μ, N (g.perm μ) = N' μ)
    {G : Type*} [Group G] (s : G → ℝ) (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D s β (actConf g h U) = wilsonBoltzmann4D s β U := by
  unfold wilsonBoltzmann4D
  rw [wilsonAction4D_actConf g h s hs_conj hs_inv β U]

section ExpectationInvariance

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **PARTITION FUNCTION INVARIANCE UNDER `SignedPerm4`.** -/
theorem wilsonPartition4D_eq_of_signedPerm (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (h : ∀ μ, N (g.perm μ) = N' μ)
    {s : G → ℝ} (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) :
    wilsonPartition4D G s β N' = wilsonPartition4D G s β N := by
  set me := actConfEquiv G g h
  have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N') :=
    measurePreserving_actConf G g h
  unfold wilsonPartition4D
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact wilsonBoltzmann4D_actConf g h s hs_conj hs_inv β U

omit [T2Space G] in
/-- **STATEMENT 2 (`ymExpect4D_actConf`)**: `ymExpect4D` is invariant under EVERY `g : SignedPerm4`
between compatible lattices `N, N'`. -/
theorem ymExpect4D_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (h : ∀ μ, N (g.perm μ) = N' μ)
    {s : G → ℝ} (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (F : (Link4D N' → G) → ℝ) :
    ymExpect4D G s β N' F = ymExpect4D G s β N (fun U ↦ F (actConf g h U)) := by
  set me := actConfEquiv G g h
  have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N') :=
    measurePreserving_actConf G g h
  unfold ymExpect4D
  rw [wilsonPartition4D_eq_of_signedPerm G g h hs_conj hs_inv β]
  congr 1
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  show wilsonBoltzmann4D s β (actConf g h U) * F (actConf g h U) =
    wilsonBoltzmann4D s β U * F (actConf g h U)
  rw [wilsonBoltzmann4D_actConf g h s hs_conj hs_inv β U]

/-! ### Statement 3: Corollaries on isotropic 4-tori and space-isotropic time-tori -/

lemma isoCompat (L : ℕ) (g : SignedPerm4) :
    ∀ μ, (fun _ : Fin 4 ↦ L) (g.perm μ) = (fun _ : Fin 4 ↦ L) μ := fun _ ↦ rfl

/-- Action of the full 384-element group `SignedPerm4` on an isotropic 4-torus `fun _ ↦ L`. -/
def actConfIso {L : ℕ} (g : SignedPerm4) (U : Link4D (fun _ ↦ L) → G) :
    Link4D (fun _ ↦ L) → G :=
  actConf g (isoCompat L g) U

@[simp] theorem actConfIso_one {L : ℕ} (U : Link4D (fun _ ↦ L) → G) :
    actConfIso G 1 U = U := actConf_one (isoCompat L 1) U

theorem actConfIso_mul {L : ℕ} (g k : SignedPerm4) (U : Link4D (fun _ ↦ L) → G) :
    actConfIso G (g * k) U = actConfIso G g (actConfIso G k U) :=
  actConf_mul g k (isoCompat L k) (isoCompat L g) U

omit [T2Space G] in
/-- **STATEMENT 3A (`ymExpect4D_actConfIso`)**: all 384 signed permutations preserve `ymExpect4D`
on every isotropic 4-torus `fun _ ↦ L`. -/
theorem ymExpect4D_actConfIso {L : ℕ} [NeZero L] (g : SignedPerm4)
    {s : G → ℝ} (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (F : (Link4D (fun _ ↦ L) → G) → ℝ) :
    ymExpect4D G s β (fun _ ↦ L) (fun U ↦ F (actConfIso G g U)) =
      ymExpect4D G s β (fun _ ↦ L) F :=
  (ymExpect4D_actConf G g (isoCompat L g) hs_conj hs_inv β F).symm

/-- Space-isotropic torus side function `(L, M, M, M)`. -/
def spaceIsoSides (L M : ℕ) (μ : Fin 4) : ℕ := if μ = 0 then L else M

instance instNeZeroSpaceIsoSides (L M : ℕ) [NeZero L] [NeZero M] (μ : Fin 4) :
    NeZero (spaceIsoSides L M μ) := by
  unfold spaceIsoSides
  split_ifs <;> infer_instance

lemma spaceIsoSides_compat {L M : ℕ} (g : axis0Fix) (μ : Fin 4) :
    spaceIsoSides L M (g.1.perm μ) = spaceIsoSides L M μ := by
  have hg0 : g.1.perm 0 = 0 := ((mem_axis0Fix g.1).mp g.2).1
  unfold spaceIsoSides
  by_cases hμ : μ = 0
  · subst hμ; simp [hg0]
  · have hne : g.1.perm μ ≠ 0 := fun e ↦ hμ (g.1.perm.injective (e.trans hg0.symm))
    simp [hμ, hne]

/-- Action of the 48-element spatial group `axis0Fix` on `(L, M, M, M)`. -/
def actConfAxis0Fix {L M : ℕ} (g : axis0Fix) (U : Link4D (spaceIsoSides L M) → G) :
    Link4D (spaceIsoSides L M) → G :=
  actConf g.1 (spaceIsoSides_compat g) U

@[simp] theorem actConfAxis0Fix_one {L M : ℕ} (U : Link4D (spaceIsoSides L M) → G) :
    actConfAxis0Fix G 1 U = U := actConf_one (spaceIsoSides_compat 1) U

theorem actConfAxis0Fix_mul {L M : ℕ} (g k : axis0Fix)
    (U : Link4D (spaceIsoSides L M) → G) :
    actConfAxis0Fix G (g * k) U = actConfAxis0Fix G g (actConfAxis0Fix G k U) :=
  actConf_mul g.1 k.1 (spaceIsoSides_compat k) (spaceIsoSides_compat g) U

omit [T2Space G] in
/-- **STATEMENT 3B (`ymExpect4D_actConfAxis0Fix`)**: all 48 spatial signed permutations preserve
`ymExpect4D` on every space-isotropic torus `(L, M, M, M)`. -/
theorem ymExpect4D_actConfAxis0Fix {L M : ℕ} [NeZero L] [NeZero M] (g : axis0Fix)
    {s : G → ℝ} (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (F : (Link4D (spaceIsoSides L M) → G) → ℝ) :
    ymExpect4D G s β (spaceIsoSides L M) (fun U ↦ F (actConfAxis0Fix G g U)) =
      ymExpect4D G s β (spaceIsoSides L M) F :=
  (ymExpect4D_actConf G g.1 (spaceIsoSides_compat g) hs_conj hs_inv β F).symm

end ExpectationInvariance

/-! ## 4. Statement 4 & Statement 5: Site Reflection and Reflection Positivity Across Every Axis -/

/-- Site reflection along coordinate axis `μ : Fin 4` (`x ↦ Function.update x μ (-x μ)`). -/
def reflSiteAxis (μ : Fin 4) {N : Fin 4 → ℕ} (x : Site4D N) : Site4D N :=
  Function.update x μ (-x μ)

theorem actSite_reflAxis (μ : Fin 4) {N : Fin 4 → ℕ}
    (h : ∀ ν, N ((reflAxis μ).perm ν) = N ν := reflAxisCompat μ N) (x : Site4D N) :
    actSite (reflAxis μ) h x = reflSiteAxis μ x := by
  have hc : actSite (reflAxis μ) h x = actSite (reflAxis μ) (reflAxisCompat μ N) x := rfl
  rw [hc]
  funext ν
  rw [actSite_apply]
  by_cases hν : ν = μ
  · subst hν; simp [reflSiteAxis]
  · simp [reflSiteAxis, hν]

@[simp] theorem reflSiteAxis_zero {N : Fin 4 → ℕ} (x : Site4D N) :
    reflSiteAxis 0 x = reflSite0 x := rfl

@[simp] theorem reflSiteAxis_involutive (μ : Fin 4) {N : Fin 4 → ℕ} (x : Site4D N) :
    reflSiteAxis μ (reflSiteAxis μ x) = x := by
  rw [← actSite_reflAxis μ (reflAxisCompat μ N),
    ← actSite_reflAxis μ (reflAxisCompat μ N), ← actSite_mul]
  exact (actSite_congr_elem (reflAxis_mul_self μ) _ (oneCompat N) x).trans
    (actSite_one (oneCompat N) x)

/-- **STATEMENT 4 (`reflLinkConfigAxis`)**: site reflection of 4D gauge configurations across any
coordinate axis `μ : Fin 4`. -/
def reflLinkConfigAxis (μ : Fin 4) {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) : Link4D N → G :=
  actConf (reflAxis μ) (reflAxisCompat μ N) U

theorem reflLinkConfigAxis_apply (μ : Fin 4) {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ν : Fin 4) :
    reflLinkConfigAxis μ U (x, ν) =
      if ν = μ then (U (Function.update x μ (-x μ - 1), μ))⁻¹
      else U (reflSiteAxis μ x, ν) := by
  unfold reflLinkConfigAxis actConf pullLink
  dsimp only
  have hx : actSite (reflAxis μ)⁻¹ (invCompat (reflAxisCompat μ N)) x = reflSiteAxis μ x :=
    (actSite_congr_elem (reflAxis_inv μ) _ (reflAxisCompat μ N) x).trans
      (actSite_reflAxis μ (reflAxisCompat μ N) x)
  rw [hx]
  by_cases hν : ν = μ
  · subst hν
    simp only [reflAxis_neg_apply, decide_true, ↓reduceIte, reflAxis_perm, Equiv.Perm.one_apply]
    congr 1
    congr 1
    refine Prod.ext ?_ rfl
    funext κ
    by_cases hκ : κ = ν
    · subst hκ; simp [backSite, reflSiteAxis]
    · simp [backSite, reflSiteAxis, hκ]
  · simp [hν]

@[simp] theorem reflLinkConfigAxis_zero {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) : reflLinkConfigAxis 0 U = reflLinkConfig0 U :=
  actConf_reflAxis0 (reflAxisCompat 0 N) U

@[simp] theorem reflLinkConfigAxis_involutive (μ : Fin 4) {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) :
    reflLinkConfigAxis μ (reflLinkConfigAxis μ U) = U := by
  unfold reflLinkConfigAxis
  rw [← actConf_mul]
  exact (actConf_congr_elem (reflAxis_mul_self μ) _ (oneCompat N) U).trans
    (actConf_one (oneCompat N) U)

/-- Strictly negative-half links along coordinate axis `μ : Fin 4` (`N μ = 2 * n`). -/
def isNegHalfLinkAxis (μ : Fin 4) {N : Fin 4 → ℕ} (n : ℕ) (e : Link4D N) : Prop :=
  if e.2 = μ then n ≤ (e.1 μ).val else n < (e.1 μ).val

/-- Fixed-hyperplane links (`x μ = 0` or `x μ = n`, direction `≠ μ`) along axis `μ : Fin 4`. -/
def isSliceLinkAxis (μ : Fin 4) {N : Fin 4 → ℕ} (n : ℕ) (e : Link4D N) : Prop :=
  e.2 ≠ μ ∧ ((e.1 μ).val = 0 ∨ (e.1 μ).val = n)

/-- Strictly positive-half links along coordinate axis `μ : Fin 4`. -/
def isPosHalfLinkAxis (μ : Fin 4) {N : Fin 4 → ℕ} (n : ℕ) (e : Link4D N) : Prop :=
  if e.2 = μ then (e.1 μ).val < n else 0 < (e.1 μ).val ∧ (e.1 μ).val < n

@[simp] theorem isNegHalfLinkAxis_zero {N : Fin 4 → ℕ} (n : ℕ) (e : Link4D N) :
    isNegHalfLinkAxis 0 n e ↔ isNegHalfLink n e := Iff.rfl

/-- **STATEMENT 5 (`ymExpect4D_site_reflection_positive_axis`)**:
Osterwalder-Schrader site reflection positivity across EVERY coordinate axis `μ : Fin 4` on any
periodic 4D lattice `Site4D N` with even side `N μ = 2 * n` (`0 < n`), for every continuous
observable `F : (Link4D N → G) → ℝ` independent of the negative half-torus `isNegHalfLinkAxis μ n`. -/
theorem ymExpect4D_site_reflection_positive_axis
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Fin 4) {N : Fin 4 → ℕ} [∀ ν, NeZero (N ν)] {n : ℕ} (hNμ : N μ = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hF_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLinkAxis μ n e → U e = V e) → F U = F V) :
    0 ≤ ymExpect4D G s β N (fun U ↦ F (reflLinkConfigAxis μ U) * F U) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  let N₀ : Fin 4 → ℕ := fun ν ↦ N (σ ν)
  let _ : ∀ ν, NeZero (N₀ ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  have hN0 : N₀ 0 = 2 * n := by
    show N (Equiv.swap 0 μ 0) = 2 * n
    rw [Equiv.swap_apply_left]
    exact hNμ
  have h₁ : ∀ ν, N₀ ((ofPerm σ).perm ν) = N ν := fun ν ↦ congrArg N (Equiv.swap_apply_self 0 μ ν)
  have h₂ : ∀ ν, N ((ofPerm σ).perm ν) = N₀ ν := fun _ ↦ rfl
  let F₀ : (Link4D N₀ → G) → ℝ := fun W ↦ F (actConf (ofPerm σ) h₁ W)
  have hF₀ : Continuous F₀ := hF.comp (continuous_actConf G (ofPerm σ) h₁)
  have hσ_inv : (ofPerm σ)⁻¹ = ofPerm σ := by
    rw [← ofPerm_inv, Equiv.swap_inv]
  have hF₀_supp : ∀ W₁ W₂ : Link4D N₀ → G,
      (∀ d : Link4D N₀, ¬ isNegHalfLink n d → W₁ d = W₂ d) → F₀ W₁ = F₀ W₂ := by
    intro W₁ W₂ hW
    refine hF_supp _ _ fun e he ↦ ?_
    simp only [actConf, ofPerm_neg_apply, ↓reduceIte, Bool.false_eq_true]
    refine hW (pullLink (ofPerm σ) h₁ e) fun hneg0 ↦ he ?_
    have hpull0 : (pullLink (ofPerm σ) h₁ e).2 = σ e.2 ∧
        ((pullLink (ofPerm σ) h₁ e).1 0).val = (e.1 μ).val := by
      refine ⟨rfl, ?_⟩
      unfold pullLink
      simp only [ofPerm_neg_apply, ↓reduceIte, Bool.false_eq_true]
      rw [actSite_congr_elem hσ_inv _ h₂, actSite_apply]
      simp only [ofPerm_neg_apply, ↓reduceIte, Bool.false_eq_true]
      rw [zmodCast_val (h₂ 0)]
      exact congrArg (fun κ ↦ (e.1 κ).val) (Equiv.swap_apply_left 0 μ)
    unfold isNegHalfLink at hneg0
    unfold isNegHalfLinkAxis
    rw [hpull0.1, hpull0.2] at hneg0
    have hiff : (σ e.2 = 0) ↔ (e.2 = μ) := by
      constructor
      · intro h0
        have := congrArg σ h0
        simpa [σ, Equiv.swap_apply_self, Equiv.swap_apply_left] using this
      · intro hμ
        subst hμ
        exact Equiv.swap_apply_right 0 e.2
    by_cases heμ : e.2 = μ
    · have hs0 : σ e.2 = 0 := hiff.mpr heμ
      simp only [hs0, ↓reduceIte] at hneg0
      simpa only [heμ, ↓reduceIte] using hneg0
    · have hs0 : σ e.2 ≠ 0 := fun h0 ↦ heμ (hiff.mp h0)
      simp only [hs0, ↓reduceIte] at hneg0
      simpa only [heμ, ↓reduceIte] using hneg0
  have hrp0 := ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β hF₀ hF₀_supp
  rw [ymExpect4D_actConf G (ofPerm σ) h₂ hs_conj hs_inv β
    (fun W ↦ F₀ (reflLinkConfig0 W) * F₀ W)] at hrp0
  have hconj : ofPerm σ * reflAxis 0 * ofPerm σ = reflAxis μ := by
    have hc := ofPerm_conj_reflAxis σ 0
    rw [hσ_inv, Equiv.swap_apply_left] at hc
    exact hc
  have hself : ofPerm σ * ofPerm σ = 1 := by
    rw [← ofPerm_mul, Equiv.swap_mul_self, ofPerm_one]
  have hfun : (fun U : Link4D N → G ↦
      F₀ (reflLinkConfig0 (actConf (ofPerm σ) h₂ U)) * F₀ (actConf (ofPerm σ) h₂ U)) =
      fun U ↦ F (reflLinkConfigAxis μ U) * F U := by
    funext U
    dsimp only [F₀]
    have hfac1 : actConf (ofPerm σ) h₁ (reflLinkConfig0 (actConf (ofPerm σ) h₂ U)) =
        reflLinkConfigAxis μ U := by
      rw [← actConf_reflAxis0 (reflAxisCompat 0 N₀), ← actConf_mul, ← actConf_mul]
      exact actConf_congr_elem hconj _ (reflAxisCompat μ N) U
    have hfac2 : actConf (ofPerm σ) h₁ (actConf (ofPerm σ) h₂ U) = U := by
      rw [← actConf_mul]
      exact (actConf_congr_elem hself _ (oneCompat N) U).trans (actConf_one (oneCompat N) U)
    rw [hfac1, hfac2]
  rwa [hfun] at hrp0

end

end Aperanton.LatticeGroup4D

#print axioms Aperanton.LatticeGroup4D.actSite_mul
#print axioms Aperanton.LatticeGroup4D.pullLink_mul
#print axioms Aperanton.LatticeGroup4D.actConf_mul
#print axioms Aperanton.LatticeGroup4D.actConf_reflAxis0
#print axioms Aperanton.LatticeGroup4D.measurePreserving_actConf
#print axioms Aperanton.LatticeGroup4D.wilsonAction4D_actConf
#print axioms Aperanton.LatticeGroup4D.wilsonPartition4D_eq_of_signedPerm
#print axioms Aperanton.LatticeGroup4D.ymExpect4D_actConf
#print axioms Aperanton.LatticeGroup4D.ymExpect4D_actConfIso
#print axioms Aperanton.LatticeGroup4D.ymExpect4D_actConfAxis0Fix
#print axioms Aperanton.LatticeGroup4D.reflLinkConfigAxis_apply
#print axioms Aperanton.LatticeGroup4D.reflLinkConfigAxis_involutive
#print axioms Aperanton.LatticeGroup4D.ymExpect4D_site_reflection_positive_axis
