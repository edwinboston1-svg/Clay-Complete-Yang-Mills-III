/-
  Aperanton/OffDiagTwoPoint4D.lean -- THE TWO-POINT FUNCTION OF THE DATUM OF THE OFF-DIAGONAL
  FAMILY IN COMPLEX TIME AND REAL SPACE, AND WHAT THE FORM OF THE DATUM REPRODUCES.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 40
  (stake `c7acf5a6b9`, alone, before this file).

  The pieces are the real time of the datum (`OffDiagRealTime4D`, section 37), the translations of
  its space (`OffDiagSpaceTime4D`, section 38), the two controls (`OffDiagCoinControl4D`,
  `OffDiagWaveControl4D`), lane A7's `osSymmOp_commute_osEvolve` and `continuousOn_evo_apply₂`,
  `RungSchwingerLimit.latticeSchwinger_im_eq_zero` and `LatticeGaugeModel4D.thetaMat4D`.

  What is proved, for every family `S` with the four properties, `D` its datum.
   Z1  `osCT hS z s = osEvolve D z * Cx.map (spaceOp hS s)`: `osCT_add` (the law on the closed
       half plane times `ℝ³`), `norm_osCT_apply_le`, `osCT_imag` (on the imaginary axis it is the
       operator of section 38), `differentiableOn_osCT`, `osCT_gap`.
   Z2  `twoPt hS x y z s`: `twoPt_ofReal`, `twoPt_zero` (its Euclidean values are the form of the
       datum at the translated combination), `norm_twoPt_le`, `differentiableOn_twoPt`,
       `continuousOn_twoPt`.
   Z3  `pair_swap_apply`, `pairVal_symm_of_perm_o4`: for a family invariant under the
       permutations and `O(4)`, `pairVal S Q P = pairVal S P Q`.  `pairVal_im_eq_zero_of_real`,
       `kern_eq_pairVal`: with reality, `(kern S P Q : ℂ) = pairVal S P Q`.  `twoPt_single`: the
       value of `twoPt` at a real time is the family itself on the reflected product with the
       translated generator.
   Z4  `im_eq_zero_of_lattice_limit`, `carrier_cube_twoPoint_ball`: on the hypotheses of A3.
   Y″  `coin_kern_eq_pairVal`.   N″  `wave_pairVal_not_real`, `wave_pairVal_not_symm`.

  What this is not: it is not `tubeFn 1` of the target (one complex time and three real
  coordinates, between two smeared generators); no measure on the forward cone is constructed;
  nothing at `m ≥ 2`.

  NOT proved: the three hypotheses of A3 on the lattice.  The four-dimensional continuum gap is
  not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagWaveControl4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime

noncomputable section

/-! ## Z1. The translations by a complex time and a vector of the space -/

section ComplexTime

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)

/-- The translations of the space commute with the evolution on the closed right half plane. -/
theorem spaceOp_commute_evolve (s : Fin 3 → ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    Cx.map (spaceOp hS s) * osEvolve (osDataOfOffDiag hS) z =
      osEvolve (osDataOfOffDiag hS) z * Cx.map (spaceOp hS s) :=
  osSymmOp_commute_osEvolve _ _ _ (fun {t} ht x ↦ stransLin_shiftLin s ht x) hz

/-- **THE OPERATOR OF THE TRANSLATION BY THE COMPLEX TIME `z` AND THE VECTOR `s` OF THE SPACE.** -/
def osCT (z : ℂ) (s : Fin 3 → ℝ) :
    OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) :=
  osEvolve (osDataOfOffDiag hS) z * Cx.map (spaceOp hS s)

theorem osCT_apply (z : ℂ) (s : Fin 3 → ℝ) (x : OSHilbertC (osDataOfOffDiag hS)) :
    osCT hS z s x = osEvolve (osDataOfOffDiag hS) z (Cx.map (spaceOp hS s) x) := rfl

/-- **Z1: THE LAW ON THE CLOSED HALF PLANE TIMES `ℝ³`.** -/
theorem osCT_add {z z' : ℂ} (hz : 0 ≤ z.re) (hz' : 0 ≤ z'.re) (s s' : Fin 3 → ℝ) :
    osCT hS (z + z') (s + s') = osCT hS z s * osCT hS z' s' := by
  unfold osCT
  rw [osEvolve_add (osDataOfOffDiag hS) hz hz', spaceOp_add, Cx.map_mul]
  calc osEvolve (osDataOfOffDiag hS) z * osEvolve (osDataOfOffDiag hS) z' *
        (Cx.map (spaceOp hS s) * Cx.map (spaceOp hS s'))
      = osEvolve (osDataOfOffDiag hS) z *
          ((osEvolve (osDataOfOffDiag hS) z' * Cx.map (spaceOp hS s)) *
            Cx.map (spaceOp hS s')) := by simp only [mul_assoc]
    _ = osEvolve (osDataOfOffDiag hS) z *
          ((Cx.map (spaceOp hS s) * osEvolve (osDataOfOffDiag hS) z') *
            Cx.map (spaceOp hS s')) := by rw [spaceOp_commute_evolve hS s hz']
    _ = osEvolve (osDataOfOffDiag hS) z * Cx.map (spaceOp hS s) *
          (osEvolve (osDataOfOffDiag hS) z' * Cx.map (spaceOp hS s')) := by
        simp only [mul_assoc]

/-- **Z1: A CONTRACTION.** -/
theorem norm_osCT_apply_le {z : ℂ} (hz : 0 ≤ z.re) (s : Fin 3 → ℝ)
    (x : OSHilbertC (osDataOfOffDiag hS)) : ‖osCT hS z s x‖ ≤ ‖x‖ := by
  rw [osCT_apply]
  have h1 := (osEvolve (osDataOfOffDiag hS) z).le_opNorm (Cx.map (spaceOp hS s) x)
  have h2 := norm_osEvolve_le (osDataOfOffDiag hS) hz
  have h3 : ‖Cx.map (spaceOp hS s) x‖ = ‖x‖ := Cx_norm_map_of_norm (norm_spaceOp hS s) x
  rw [h3] at h1
  have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
  rw [one_mul] at h4
  exact h1.trans h4

/-- **Z1: ON THE IMAGINARY AXIS IT IS THE OPERATOR OF SECTION 38.** -/
theorem osCT_imag (t : ℝ) (s : Fin 3 → ℝ) :
    osCT hS ⟨0, t⟩ s = osST (osDataOfOffDiag hS) (spaceOp hS) t s := by
  unfold osCT osST
  rw [osEvolve_imag]

/-- **Z1: DIFFERENTIABLE IN THE COMPLEX TIME** on the open right half plane, in operator norm. -/
theorem differentiableOn_osCT (s : Fin 3 → ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ osCT hS z s) {z : ℂ | 0 < z.re} :=
  (differentiableOn_osEvolve (osDataOfOffDiag hS)).mul_const (Cx.map (spaceOp hS s))

/-- **Z1: WITH THE GAP, THE RATE `Δ · Re z`** on the complex orthogonal complement of the
vacuum. -/
theorem osCT_gap {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    {x : OSHilbertC (osDataOfOffDiag hS)}
    (hx : inner ℂ (osVacuumC (osDataOfOffDiag hS)) x = 0) {z : ℂ} (hz : 0 < z.re)
    (s : Fin 3 → ℝ) :
    ‖osCT hS z s x‖ ≤ Real.exp (-Δ * z.re) * ‖x‖ := by
  have hc := spaceOp_commute_evolve hS s hz.le
  have e : osCT hS z s x = Cx.map (spaceOp hS s) (osEvolve (osDataOfOffDiag hS) z x) := by
    show (osEvolve (osDataOfOffDiag hS) z * Cx.map (spaceOp hS s)) x = _
    rw [← hc]
    rfl
  rw [e, Cx_norm_map_of_norm (norm_spaceOp hS s)]
  exact offDiag_evolve_gap hS hgap hx hz

/-! ## Z2. The two-point function of two combinations -/

/-- **THE TWO-POINT FUNCTION OF TWO COMBINATIONS**, at a complex time and a vector of the
space. -/
def twoPt (x y : PChain →₀ ℝ) (z : ℂ) (s : Fin 3 → ℝ) : ℂ :=
  inner ℂ (Cx.ofReal (osEmbed (osDataOfOffDiag hS) x))
    (osCT hS z s (Cx.ofReal (osEmbed (osDataOfOffDiag hS) y)))

/-- **Z2: AT A REAL TIME IT IS THE FORM OF THE DATUM AT THE TRANSLATED COMBINATION.** -/
theorem twoPt_ofReal (x y : PChain →₀ ℝ) {t : ℝ} (ht : 0 < t) (s : Fin 3 → ℝ) :
    twoPt hS x y (t : ℂ) s = ((form S x (shiftLin t (stransLin s y)) : ℝ) : ℂ) := by
  show inner ℂ (Cx.ofReal (osEmbed (osDataOfOffDiag hS) x))
    (osEvolve (osDataOfOffDiag hS) (t : ℂ)
      (Cx.map (spaceOp hS s) (Cx.ofReal (osEmbed (osDataOfOffDiag hS) y)))) = _
  rw [osEvolve_ofReal (osDataOfOffDiag hS) ht, Cx.map_ofReal, Cx.map_ofReal, Cx.inner_ofReal,
    spaceOp_embed, osSemigroup_embed (osDataOfOffDiag hS) ht.le, osEmbed_inner]
  rfl

/-- **Z2, AT THE TIME ZERO**: the evolution at `0` is the real time at `0`, which is the identity
(section 37). -/
theorem twoPt_zero (x y : PChain →₀ ℝ) (s : Fin 3 → ℝ) :
    twoPt hS x y 0 s = ((form S x (shiftLin 0 (stransLin s y)) : ℝ) : ℂ) := by
  have h0 : osEvolve (osDataOfOffDiag hS) 0 = 1 := by
    have e : (0 : ℂ) = ⟨0, 0⟩ := rfl
    rw [e, osEvolve_imag, (offDiag_realTimeLaws hS).zero]
  show inner ℂ (Cx.ofReal (osEmbed (osDataOfOffDiag hS) x))
    (osEvolve (osDataOfOffDiag hS) 0
      (Cx.map (spaceOp hS s) (Cx.ofReal (osEmbed (osDataOfOffDiag hS) y)))) = _
  rw [h0, Cx.map_ofReal, spaceOp_embed, shiftLin_zero]
  show inner ℂ (Cx.ofReal (osEmbed (osDataOfOffDiag hS) x))
    (Cx.ofReal (osEmbed (osDataOfOffDiag hS) (stransLin s y))) = _
  rw [Cx.inner_ofReal, osEmbed_inner]
  rfl

/-- **Z2: BOUNDED ON THE CLOSED HALF PLANE.** -/
theorem norm_twoPt_le (x y : PChain →₀ ℝ) {z : ℂ} (hz : 0 ≤ z.re) (s : Fin 3 → ℝ) :
    ‖twoPt hS x y z s‖ ≤
      ‖osEmbed (osDataOfOffDiag hS) x‖ * ‖osEmbed (osDataOfOffDiag hS) y‖ := by
  unfold twoPt
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (Cx.ofReal (osEmbed (osDataOfOffDiag hS) x))
    (osCT hS z s (Cx.ofReal (osEmbed (osDataOfOffDiag hS) y)))
  have h2 := norm_osCT_apply_le hS hz s (Cx.ofReal (osEmbed (osDataOfOffDiag hS) y))
  rw [Cx.norm_ofReal] at h1 h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-- **Z2: DIFFERENTIABLE IN THE COMPLEX TIME** on the open right half plane, at every vector of
the space. -/
theorem differentiableOn_twoPt (x y : PChain →₀ ℝ) (s : Fin 3 → ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ twoPt hS x y z s) {z : ℂ | 0 < z.re} := by
  have h1 : DifferentiableOn ℂ
      (fun z : ℂ ↦ osCT hS z s (Cx.ofReal (osEmbed (osDataOfOffDiag hS) y)))
      {z : ℂ | 0 < z.re} :=
    (differentiableOn_osCT hS s).clm_apply (differentiableOn_const _)
  exact (innerSL ℂ (Cx.ofReal (osEmbed (osDataOfOffDiag hS) x))).differentiable.comp_differentiableOn
    h1

/-- **Z2: CONTINUOUS IN THE TIME AND THE SPACE TOGETHER**, up to the imaginary axis. -/
theorem continuousOn_twoPt (x y : PChain →₀ ℝ) :
    ContinuousOn (fun p : ℂ × (Fin 3 → ℝ) ↦ twoPt hS x y p.1 p.2)
      ({z : ℂ | 0 ≤ z.re} ×ˢ Set.univ) := by
  have hE := continuousOn_evo_apply₂ (osGen_nonneg (osDataOfOffDiag hS))
    (osGen_norm_le (osDataOfOffDiag hS))
  have hV : Continuous fun s : Fin 3 → ℝ ↦
      Cx.map (spaceOp hS s) (Cx.ofReal (osEmbed (osDataOfOffDiag hS) y)) :=
    continuous_cxmap_apply (continuous_spaceOp_apply hS) _
  have hpair : Continuous fun p : ℂ × (Fin 3 → ℝ) ↦
      ((p.1, Cx.map (spaceOp hS p.2) (Cx.ofReal (osEmbed (osDataOfOffDiag hS) y))) :
        ℂ × OSHilbertC (osDataOfOffDiag hS)) :=
    continuous_fst.prodMk (hV.comp continuous_snd)
  have hcomp : ContinuousOn (fun p : ℂ × (Fin 3 → ℝ) ↦
      evo (osGen (osDataOfOffDiag hS)) p.1
        (Cx.map (spaceOp hS p.2) (Cx.ofReal (osEmbed (osDataOfOffDiag hS) y))))
      ({z : ℂ | 0 ≤ z.re} ×ˢ Set.univ) :=
    hE.comp hpair.continuousOn (fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩)
  exact continuousOn_const.inner hcomp

end ComplexTime

/-! ## Z3. What the form of the datum reproduces -/

/-- The transport of an off-diagonal test function along an equality of orders. -/
def castOD {n m : ℕ} (h : n = m) (F : OffDiagSchwartzSubmodule n) : OffDiagSchwartzSubmodule m :=
  h ▸ F

lemma castOD_apply {n m : ℕ} (h : n = m) (F : OffDiagSchwartzSubmodule n) (x : SpacetimeN m) :
    (castOD h F).1 x = F.1 (fun i ↦ x (Fin.cast h i)) := by
  subst h
  rfl

lemma S_castOD (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) {n m : ℕ} (h : n = m)
    (F : OffDiagSchwartzSubmodule n) : S m (castOD h F) = S n F := by
  subst h
  rfl

lemma rev_cast_castAdd (a b : ℕ) (i : Fin a) :
    Fin.rev (Fin.cast (Nat.add_comm a b) (Fin.castAdd b i)) = Fin.natAdd b (Fin.rev i) := by
  apply Fin.ext
  show b + a - ((i : ℕ) + 1) = b + (a - ((i : ℕ) + 1))
  have := i.isLt
  omega

lemma rev_cast_natAdd (a b : ℕ) (j : Fin b) :
    Fin.rev (Fin.cast (Nat.add_comm a b) (Fin.natAdd a j)) = Fin.castAdd a (Fin.rev j) := by
  apply Fin.ext
  show b + a - (a + (j : ℕ) + 1) = b - ((j : ℕ) + 1)
  have := j.isLt
  omega

/-- The time reflection as the element `thetaMat4D` of `O(4)`. -/
lemma o4Equiv4_theta (v : Spacetime4) : o4Equiv4 thetaMat4D v = timeReflEquiv4 v := by
  funext μ
  show Matrix.mulVec (Matrix.diagonal (fun i : Fin 4 ↦ if i = 0 then (-1 : ℝ) else 1)) v μ =
    (if μ = 0 then -v 0 else v μ)
  rw [Matrix.mulVec_diagonal]
  by_cases hμ : μ = 0
  · subst hμ
    simp
  · simp [hμ]

/-- **THE REFLECTED PRODUCT OF `Q` WITH `P` IS THE REFLECTED PRODUCT OF `P` WITH `Q` AT THE
REFLECTED POINTS IN THE REVERSED ORDER.** -/
theorem pair_swap_apply (P Q : PChain) (x : SpacetimeN (Q.r + P.r)) :
    (timeOrderedOSPairOffDiag Q.toChain P.toChain).1 x =
      (timeOrderedOSPairOffDiag P.toChain Q.toChain).1
        (fun k : Fin (P.r + Q.r) ↦
          timeReflEquiv4 (x (Fin.rev (Fin.cast (Nat.add_comm P.r Q.r) k)))) := by
  refine (timeOrderedOSPairOffDiag_apply Q.toChain P.toChain x).trans ?_
  refine Eq.trans ?_ (timeOrderedOSPairOffDiag_apply P.toChain Q.toChain _).symm
  rw [Fin.prod_univ_add, Fin.prod_univ_add, mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Eq.trans (Finset.prod_congr rfl fun j _ ↦ ?_)
      ((Equiv.prod_comp Fin.revPerm
        (fun j : Fin P.r ↦ P.f j (x (Fin.natAdd Q.r j)))).symm.trans
        (Finset.prod_congr rfl fun i _ ↦ ?_))
    · exact DFunLike.congr_fun (osPairFactors_right Q.toChain P.toChain j) _
    · refine Eq.trans ?_ (DFunLike.congr_fun (osPairFactors_left P.toChain Q.toChain i) _).symm
      show P.f (Fin.rev i) (x (Fin.natAdd Q.r (Fin.rev i))) =
        reflFn (P.f (Fin.rev i)) (timeReflEquiv4
          (x (Fin.rev (Fin.cast (Nat.add_comm P.r Q.r) (Fin.castAdd Q.r i)))))
      rw [reflFn_apply, timeRefl_timeRefl, rev_cast_castAdd]
  · refine Eq.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
      ((Equiv.prod_comp Fin.revPerm
        (fun i : Fin Q.r ↦ reflFn (Q.f (Fin.rev i)) (x (Fin.castAdd P.r i)))).symm.trans
        (Finset.prod_congr rfl fun j _ ↦ ?_))
    · exact DFunLike.congr_fun (osPairFactors_left Q.toChain P.toChain i) _
    · refine Eq.trans ?_ (DFunLike.congr_fun (osPairFactors_right P.toChain Q.toChain j) _).symm
      show reflFn (Q.f (Fin.rev (Fin.rev j))) (x (Fin.castAdd P.r (Fin.rev j))) =
        Q.f j (timeReflEquiv4
          (x (Fin.rev (Fin.cast (Nat.add_comm P.r Q.r) (Fin.natAdd P.r j)))))
      rw [reflFn_apply, Fin.rev_rev, rev_cast_natAdd]

/-- **Z3: FOR A FAMILY INVARIANT UNDER THE PERMUTATIONS OF THE POINTS AND UNDER `O(4)`, THE VALUE
ON THE REFLECTED PRODUCT IS SYMMETRIC IN THE TWO GENERATORS.** -/
theorem pairVal_symm_of_perm_o4 {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hperm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagPermN n σ F) = S n F)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (P Q : PChain) : pairVal S Q P = pairVal S P Q := by
  have h : P.r + Q.r = Q.r + P.r := Nat.add_comm P.r Q.r
  have e : timeOrderedOSPairOffDiag Q.toChain P.toChain =
      offDiagPermN (Q.r + P.r) Fin.revPerm
        (offDiagO4N (Q.r + P.r) thetaMat4D
          (castOD h (timeOrderedOSPairOffDiag P.toChain Q.toChain))) := by
    apply Subtype.ext
    ext x
    rw [pair_swap_apply P Q x]
    show _ = (castOD h (timeOrderedOSPairOffDiag P.toChain Q.toChain)).1
      (o4EquivN (Q.r + P.r) thetaMat4D (permEquivN (Q.r + P.r) Fin.revPerm x))
    rw [castOD_apply]
    congr 1
    funext k
    show timeReflEquiv4 (x (Fin.rev (Fin.cast h k))) =
      o4Equiv4 thetaMat4D (x (Fin.revPerm (Fin.cast h k)))
    rw [o4Equiv4_theta]
    rfl
  unfold pairVal
  rw [e, hperm, ho4, S_castOD]

/-- A family that is real on the real functions is real on the reflected products. -/
theorem pairVal_im_eq_zero_of_real {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)
    (P Q : PChain) : (pairVal S P Q).im = 0 := by
  unfold pairVal
  refine hreal _ _ fun x ↦ ?_
  rw [timeOrderedOSPairOffDiag_apply]
  refine Finset.prod_induction (fun k ↦ osPairFactors P.toChain Q.toChain k (x k))
    (fun z : ℂ ↦ z.im = 0) (fun a b ha hb ↦ ?_) Complex.one_im
    (fun k _ ↦ osPairFactors_real P.toChain Q.toChain k (x k))
  rw [Complex.mul_im, ha, hb, mul_zero, zero_mul, add_zero]

/-- **Z3: WITH THE SYMMETRY AND THE REALITY, THE KERNEL OF THE DATUM IS THE VALUE OF THE FAMILY ON
THE REFLECTED PRODUCT.** -/
theorem kern_eq_pairVal {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hsymm : ∀ P Q : PChain, pairVal S Q P = pairVal S P Q)
    (hre : ∀ P Q : PChain, (pairVal S P Q).im = 0) (P Q : PChain) :
    ((kern S P Q : ℝ) : ℂ) = pairVal S P Q := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    unfold kern
    rw [hsymm P Q]
    ring
  · rw [Complex.ofReal_im, hre P Q]

/-- **Z3: THE TWO-POINT FUNCTION AT A REAL TIME IS THE FAMILY ITSELF** on the reflected product of
`P` with the translate of `Q`. -/
theorem twoPt_single {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (hsymm : ∀ P Q : PChain, pairVal S Q P = pairVal S P Q)
    (hre : ∀ P Q : PChain, (pairVal S P Q).im = 0) (P Q : PChain) {t : ℝ} (ht : 0 < t)
    (s : Fin 3 → ℝ) :
    twoPt hS (Finsupp.single P 1) (Finsupp.single Q 1) (t : ℂ) s =
      pairVal S P ((Q.strans s).shift t ht.le) := by
  rw [twoPt_ofReal hS _ _ ht s, stransLin_apply, Finsupp.mapDomain_single, shiftLin_apply,
    Finsupp.mapDomain_single, shiftT_of_nonneg ht.le, form_single,
    ← kern_eq_pairVal hsymm hre P ((Q.strans s).shift t ht.le)]
  congr 1
  ring

/-! ## The two controls -/

/-- **Y″: FOR THE FAIR SIGN THE KERNEL OF THE DATUM IS THE VALUE OF THE FAMILY.** -/
theorem coin_kern_eq_pairVal (P Q : PChain) :
    ((kern modelS P Q : ℝ) : ℂ) = pairVal modelS P Q := by
  rw [weight_kern coin_hSW P Q, weight_pairVal coin_hSW P Q]

/-- The vector of the space `(π/2, 0, 0)`. -/
def sHalfPi : Fin 3 → ℝ := fun k ↦ if k = 0 then Real.pi / 2 else 0

lemma sHalfPi_zero : sHalfPi 0 = Real.pi / 2 := by
  unfold sHalfPi
  rw [ite_eq_left rfl]

lemma ph_half_pi : ph (Real.pi / 2) = Complex.I := by
  unfold ph
  rw [mul_comm]
  have h : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by simp
  rw [h]
  exact Complex.exp_pi_div_two_mul_I

lemma ph_neg_half_pi : ph (-(Real.pi / 2)) = -Complex.I := by
  rw [ph_neg, ph_half_pi, Complex.conj_I]

/-- The value of the sign with a phase in the space on the reflected product of the witness
generator with its translate by `(π/2, 0, 0)`: `−i|a|²`. -/
lemma wave_pairVal_witness_half :
    pairVal (waveS 1) witnessP (witnessP.strans sHalfPi) =
      -Complex.I * ((Complex.normSq (cInt (-1) witnessF) : ℝ) : ℂ) := by
  have h2 : Even (witnessP.r + (witnessP.strans sHalfPi).r) := ⟨1, rfl⟩
  have hphase : ph (-((1 : ℝ) * sHalfPi 0)) = -Complex.I := by
    rw [sHalfPi_zero, one_mul]
    exact ph_neg_half_pi
  rw [wave_pairVal, ite_eq_left h2, waveA_witnessP, waveA_strans_witnessP, hphase,
    Complex.normSq_eq_conj_mul_self]
  ring

/-- The value on the reflected product in the other order: `+i|a|²`. -/
lemma wave_pairVal_witness_half' :
    pairVal (waveS 1) (witnessP.strans sHalfPi) witnessP =
      Complex.I * ((Complex.normSq (cInt (-1) witnessF) : ℝ) : ℂ) := by
  have h2 : Even ((witnessP.strans sHalfPi).r + witnessP.r) := ⟨1, rfl⟩
  have hphase : ph (-((1 : ℝ) * sHalfPi 0)) = -Complex.I := by
    rw [sHalfPi_zero, one_mul]
    exact ph_neg_half_pi
  rw [wave_pairVal, ite_eq_left h2, waveA_witnessP, waveA_strans_witnessP, hphase, map_mul,
    map_neg, Complex.conj_I, Complex.normSq_eq_conj_mul_self]
  ring

/-- **N″: THE SIGN WITH A PHASE IN THE SPACE IS NOT REAL ON A REFLECTED PRODUCT.** -/
theorem wave_pairVal_not_real :
    (pairVal (waveS 1) witnessP (witnessP.strans sHalfPi)).im ≠ 0 := by
  rw [wave_pairVal_witness_half]
  have hpos : 0 < Complex.normSq (cInt (-1) witnessF) :=
    Complex.normSq_pos.mpr cInt_witnessF_ne_zero
  have him : (-Complex.I * ((Complex.normSq (cInt (-1) witnessF) : ℝ) : ℂ)).im =
      -Complex.normSq (cInt (-1) witnessF) := by
    simp
  rw [him]
  linarith

/-- **N″: NOR SYMMETRIC IN THE TWO GENERATORS**: there the form of the datum does not reproduce the
family. -/
theorem wave_pairVal_not_symm :
    pairVal (waveS 1) (witnessP.strans sHalfPi) witnessP ≠
      pairVal (waveS 1) witnessP (witnessP.strans sHalfPi) := by
  rw [wave_pairVal_witness_half, wave_pairVal_witness_half']
  intro h
  have hpos : 0 < Complex.normSq (cInt (-1) witnessF) :=
    Complex.normSq_pos.mpr cInt_witnessF_ne_zero
  have him := congrArg Complex.im h
  have e1 : (Complex.I * ((Complex.normSq (cInt (-1) witnessF) : ℝ) : ℂ)).im =
      Complex.normSq (cInt (-1) witnessF) := by
    simp
  have e2 : (-Complex.I * ((Complex.normSq (cInt (-1) witnessF) : ℝ) : ℂ)).im =
      -Complex.normSq (cInt (-1) witnessF) := by
    simp
  rw [e1, e2] at him
  linarith

/-! ## Z4. On the hypotheses of A3 -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A LIMIT OF THE LATTICE IS REAL ON THE REAL FUNCTIONS**, along any sequence of rungs. -/
theorem im_eq_zero_of_lattice_limit
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ) {s : G → ℝ}
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (ν : ℕ → ℕ) (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F)))
    (n : ℕ) (F : OffDiagSchwartzSubmodule n) (hF : ∀ x : SpacetimeN n, (F.1 x).im = 0) :
    (S n F).im = 0 := by
  have h1 : Tendsto (fun k : ℕ ↦ (latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
      (a_lat (ν k)) (φ_lat (ν k)) n F.1).im) atTop (𝓝 (S n F).im) :=
    (Complex.continuous_im.tendsto _).comp (hconv n F)
  have h2 : Tendsto (fun k : ℕ ↦ (latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
      (a_lat (ν k)) (φ_lat (ν k)) n F.1).im) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    exact (Aperanton.RungSchwingerLimit.latticeSchwinger_im_eq_zero s (β_lat (ν k))
      (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n F.1 hF).symm
  exact tendsto_nhds_unique h1 h2

/-- **Z4 (page section 40): THE TWO-POINT FUNCTION OF A3'S LIMIT.**  On the hypotheses of A3 and
nothing more, on A3's one subsequence: the limit is real on the real functions, the kernel of its
datum is the value of the limit on the reflected products, and the two-point function of two
generators at a real time `t > 0` and a vector `s` of the space is the limit itself on the
reflected product of `P` with the translate of `Q`.  None of the three hypotheses on the lattice
is proved. -/
theorem carrier_cube_twoPoint_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
            (∀ x : SpacetimeN r, (F.1 x).im = 0) → (S r F).im = 0) ∧
          (∀ P Q : PChain, ((kern S P Q : ℝ) : ℂ) = pairVal S P Q) ∧
          ∀ (P Q : PChain) {t : ℝ} (ht : 0 < t) (s : Fin 3 → ℝ),
            twoPt hS (Finsupp.single P 1) (Finsupp.single Q 1) (t : ℂ) s =
              pairVal S P ((Q.strans s).shift t ht.le) := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, hψ⟩ :=
    carrier_cube_euclidean_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  have hreal : ∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
      (∀ x : SpacetimeN r, (F.1 x).im = 0) → (S r F).im = 0 := fun r F hF ↦
    im_eq_zero_of_lattice_limit N_lat a_lat β_lat
      (fun m ↦ selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos) ν S hconv r F hF
  have hsymm : ∀ P Q : PChain, pairVal S Q P = pairVal S P Q :=
    pairVal_symm_of_perm_o4 hEuc.2.2.2.2.2.1 hEuc.2.2.2.2.1
  have hre : ∀ P Q : PChain, (pairVal S P Q).im = 0 := pairVal_im_eq_zero_of_real hreal
  exact ⟨ν, hν, S, hconv, hEuc, hS, hgapD, hreal, kern_eq_pairVal hsymm hre,
    fun P Q {t} ht s ↦ twoPt_single hS hsymm hre P Q ht s⟩

end Lattice

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.osCT_add
#print axioms Aperanton.OffDiagOSDatum.norm_osCT_apply_le
#print axioms Aperanton.OffDiagOSDatum.osCT_imag
#print axioms Aperanton.OffDiagOSDatum.differentiableOn_osCT
#print axioms Aperanton.OffDiagOSDatum.osCT_gap
#print axioms Aperanton.OffDiagOSDatum.twoPt_ofReal
#print axioms Aperanton.OffDiagOSDatum.twoPt_zero
#print axioms Aperanton.OffDiagOSDatum.norm_twoPt_le
#print axioms Aperanton.OffDiagOSDatum.differentiableOn_twoPt
#print axioms Aperanton.OffDiagOSDatum.continuousOn_twoPt
#print axioms Aperanton.OffDiagOSDatum.pair_swap_apply
#print axioms Aperanton.OffDiagOSDatum.pairVal_symm_of_perm_o4
#print axioms Aperanton.OffDiagOSDatum.pairVal_im_eq_zero_of_real
#print axioms Aperanton.OffDiagOSDatum.kern_eq_pairVal
#print axioms Aperanton.OffDiagOSDatum.twoPt_single
#print axioms Aperanton.OffDiagOSDatum.coin_kern_eq_pairVal
#print axioms Aperanton.OffDiagOSDatum.wave_pairVal_not_real
#print axioms Aperanton.OffDiagOSDatum.wave_pairVal_not_symm
#print axioms Aperanton.OffDiagOSDatum.im_eq_zero_of_lattice_limit
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_twoPoint_ball
