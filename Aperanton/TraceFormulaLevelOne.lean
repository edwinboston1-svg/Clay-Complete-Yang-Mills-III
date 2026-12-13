/-
  Aperanton/TraceFormulaLevelOne.lean

  THE TRACE FORMULA OF EICHLER AND SELBERG AT LEVEL ONE, AT EVERY EVEN WEIGHT `k ≥ 4` AND EVERY PRIME, AND THE LAW
  AT EVERY EVEN WEIGHT AT `p ≥ 5`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 73, module D, items TF0, TF1, TF, TF12, LW, staked at dc3c981876 before this file existed.  Seat
  bb5b99c7, 2026-11-18.  It is the node (N6) of the route of 63.3, and the last clause of item 1 of 13.1.

  `m` is even, `k = m + 2`; `cuspSpace m` is Mathlib's `cuspFormSubmodule 𝒮ℒ (m + 2)`; `heckeCusp m p` is
  `heckeMF p (m + 2)` on it.

  WHAT THIS FILE PROVES.
    TF0  `periodVec_mem_periodSpace`, `e0C_mem_periodSpace`, `conjVec_mem_periodSpace`: the period vector of a
         cusp form, the vector of `X^m - 1`, and the conjugate of a vector of the period space lie in the period
         space.
    TF1  `bigPeriod m (f, g, c) = periodVec f + conjVec (periodVec (conjMF g)) + c • e0C m` is linear, injective
         (`bigPeriod_injective`), and its range is the period space (`range_bigPeriod`, `m ≥ 2`).
    TF   `traceFormula_levelOne`: for `m` even, `m ≥ 2`, `p` prime,
         `LinearMap.trace ℂ (cuspSpace m) (heckeCusp m p) = traceFormulaRHS p m`, with
         `traceFormulaRHS p m = -1 - (1/2) Σ_{t² < 4p} heckeSeq t p m * hurwitzH (4p - t²)`.
    TF12 `traceFormulaTwelve_of_levelOne`: at `m = 10`, (TF) gives `TraceFormulaTwelve p`.
    LW   `law_levelOne`: for `m` even, `m ≥ 2`, `p ≥ 5` prime,
         `galoisSum p m = -(p - 1) * (1 + trace (heckeCusp m p))`.

  THE ROAD.  The period function of a cusp form, and `z^m - 1`, are `g z - z^m g(-1/z)` for a function `g` of
  period one, so they satisfy the two relations (`period_relations_of_periodic`); `slashM_evalPoly` and
  `poly_eq_of_eqOn_UHP` read the relations on the vectors.  `bigPeriod` is injective by `periodVec_independent`;
  its source has the dimension `2 dim S + 1`, which is that of the period space (`finrank_periodSpace`).  It
  carries `(T_p, T_p, 1 + p^(m+1))` to `matRpC m (pzTtilde p)` (`periodVec_heckeMF`, `heckeMF_conjMF`,
  `matRpC_mulVec_conjVec`, `pzTtilde_mulVec_e0C`).  So the trace of `pzTtilde p` on the period space is
  `2 Tr(T_p) + 1 + p^(m+1)`; it is also its trace on the whole space (`trace_pzTtilde_periodSpace`), which is
  `p^(m+1) - 1 - Σ` (`pzTtilde_trace`).  LW follows `lawAt_of_deuringCount_and_hasse` (desk agy-r2) with `m` for
  `10`, on `hasseAt_of_prime` and on Deuring's count at every trace (`lawAt_of_prime_ge_five`, seat iii-6f).

  Textbook mathematics (Eichler 1957; Selberg 1956; Shimura 1959; Popa and Zagier 2020; Birch 1968), W = 0:
  the claim is the build.
-/
module

public import Mathlib
public import Aperanton.PeriodSpace
public import Aperanton.ConjugateForm
public import Aperanton.HasseBound
public import Aperanton.DeuringLiftAtEveryTrace

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.TraceFormulaLevelOne

open Finset Filter Set Topology UpperHalfPlane ModularForm Matrix
open scoped MatrixGroups ComplexConjugate
open Aperanton.HeckeSatake Aperanton.HeckeLevelOne Aperanton.DiscriminantEigen
open Aperanton.PopaZagierCones
open Aperanton.EichlerBridgeTwelve (UHP uhp_ne_zero neg_inv_mem_UHP)
open Aperanton.EichlerSelbergTwelve (HasseAt hasseSupport mem_hasseSupport_iff)
open Aperanton.DeltaLaw (hurwitzH tauZ tauZ_cast TraceFormulaTwelve galoisSum frobTrace pairsWithTrace
  DeuringCount LawAt)
open Aperanton.EichlerPeriodWeightK Aperanton.SymmetricPowerAction Aperanton.HeckePeriodEquivariance
  Aperanton.HeckeEigenNonvanishing Aperanton.PeriodIndependence Aperanton.SymmetricPowerTrace
  Aperanton.PeriodSpace Aperanton.ConjugateForm

noncomputable section

/-! ### A. The slash action at `U` and `U²`; two points of the upper half plane; polynomials -/

theorem slashM_matU (m : ℕ) (h : ℂ → ℂ) (w : ℂ) : slashM m h matU w = w ^ m * h ((w - 1) / w) := by
  unfold slashM matU
  dsimp only
  push_cast
  have harg : (1 * w + (-1 : ℂ)) / (1 * w + 0) = (w - 1) / w := by
    rw [one_mul, add_zero, ← sub_eq_add_neg]
  rw [harg, one_mul, add_zero]

theorem slashM_matU2 (m : ℕ) (h : ℂ → ℂ) (w : ℂ) :
    slashM m h matU2 w = (w - 1) ^ m * h (-(w - 1)⁻¹) := by
  unfold slashM matU2
  dsimp only
  push_cast
  have harg : (0 * w + (-1 : ℂ)) / (1 * w + (-1 : ℂ)) = -(w - 1)⁻¹ := by
    rw [zero_mul, zero_add, one_mul, ← sub_eq_add_neg, neg_div, one_div]
  rw [harg, one_mul, ← sub_eq_add_neg]

theorem sub_one_mem_UHP {z : ℂ} (hz : z ∈ UHP) : z - 1 ∈ UHP := by
  change 0 < (z - 1).im
  change 0 < z.im at hz
  rw [Complex.sub_im, Complex.one_im, sub_zero]
  exact hz

theorem sub_one_div_mem_UHP {z : ℂ} (hz : z ∈ UHP) : (z - 1) / z ∈ UHP := by
  have hz0 : z ≠ 0 := uhp_ne_zero hz
  have h : (z - 1) / z = -z⁻¹ + 1 := by
    rw [sub_div, div_self hz0, one_div]
    ring
  have h2 : -z⁻¹ ∈ UHP := neg_inv_mem_UHP hz
  rw [h]
  change 0 < (-z⁻¹ + 1).im
  change 0 < (-z⁻¹).im at h2
  rw [Complex.add_im, Complex.one_im, add_zero]
  exact h2

theorem evalPoly_add_vec (m : ℕ) (v w : Fin (m + 1) → ℂ) (z : ℂ) :
    evalPoly m (v + w) z = evalPoly m v z + evalPoly m w z := by
  unfold evalPoly
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.add_apply, add_mul]

theorem evalPoly_zero_vec (m : ℕ) (z : ℂ) : evalPoly m (0 : Fin (m + 1) → ℂ) z = 0 := by
  unfold evalPoly
  exact Finset.sum_eq_zero fun j _ ↦ by rw [Pi.zero_apply, zero_mul]

/-! ### B. TF0: the period space holds the period vectors, their conjugates and the vector of `X^m - 1` -/

section PeriodSpaceMembers

variable (m : ℕ)

/-- A vector whose polynomial is `g z - z^m g(-1/z)` on the upper half plane, for a function `g` of period
one, lies in the period space. -/
theorem mem_periodSpace_of_periodOf (hm : Even m) (g : ℂ → ℂ)
    (hper : ∀ w ∈ UHP, g (w + 1) = g w) (v : Fin (m + 1) → ℂ)
    (hv : ∀ w ∈ UHP, evalPoly m v w = periodOf m g w) : v ∈ periodSpace m := by
  obtain ⟨r, hr⟩ := hm
  have hrel : ∀ z ∈ UHP, periodOf m g z + z ^ m * periodOf m g (-z⁻¹) = 0 ∧
      periodOf m g z + z ^ m * periodOf m g ((z - 1) / z) +
        (z - 1) ^ m * periodOf m g (-(z - 1)⁻¹) = 0 := by
    intro z hz
    have h := period_relations_of_periodic r g hper hz
    rw [← hr] at h
    exact h
  have hS : ∀ z ∈ UHP, evalPoly m ((1 + matOfZC m matS) *ᵥ v) z = 0 := by
    intro z hz
    rw [Matrix.add_mulVec, Matrix.one_mulVec, evalPoly_add_vec,
      ← slashM_evalPoly m v (M := matS) (by decide) hz, slashM_matS, hv z hz,
      hv _ (neg_inv_mem_UHP hz)]
    exact (hrel z hz).1
  have hU : ∀ z ∈ UHP,
      evalPoly m ((1 + matOfZC m matU + matOfZC m matU2) *ᵥ v) z = 0 := by
    intro z hz
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, evalPoly_add_vec,
      evalPoly_add_vec, ← slashM_evalPoly m v (M := matU) (by decide) hz,
      ← slashM_evalPoly m v (M := matU2) (by decide) hz, slashM_matU, slashM_matU2, hv z hz,
      hv _ (sub_one_div_mem_UHP hz), hv _ (neg_inv_mem_UHP (sub_one_mem_UHP hz))]
    exact (hrel z hz).2
  rw [mem_periodSpace, mem_kerS, mem_kerU]
  exact ⟨poly_eq_of_eqOn_UHP m _ _ fun z hz ↦ (hS z hz).trans (evalPoly_zero_vec m z).symm,
    poly_eq_of_eqOn_UHP m _ _ fun z hz ↦ (hU z hz).trans (evalPoly_zero_vec m z).symm⟩

/-- **TF0.** The period vector of a cusp form lies in the period space. -/
theorem periodVec_mem_periodSpace (hm : Even m) (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))
    (hf : IsCuspForm f) : periodVec f ∈ periodSpace m :=
  mem_periodSpace_of_periodOf m hm (eichlerInt f) (fun w _ ↦ eichlerInt_periodic f w) (periodVec f)
    (fun _ hw ↦ (periodFun_eq f hf hw).symm)

/-- **TF0.** The vector of `X^m - 1` lies in the period space. -/
theorem e0C_mem_periodSpace (hm : Even m) : e0C m ∈ periodSpace m :=
  mem_periodSpace_of_periodOf m hm (fun _ ↦ (-1 : ℂ)) (fun _ _ ↦ rfl) (e0C m) (fun w _ ↦ by
    rw [evalPoly_e0C]
    unfold periodOf
    ring)

/-- A rational matrix commutes with the conjugation of the coordinates. -/
theorem castM_mulVec_conjVec (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (v : Fin (m + 1) → ℂ) :
    castM m A *ᵥ conjVec v = conjVec (castM m A *ᵥ v) := by
  funext i
  simp only [conjVec, Matrix.mulVec, dotProduct, castM, RingHom.mapMatrix_apply, Matrix.map_apply,
    map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eq_ratCast, map_ratCast]

/-- **TF0.** The conjugation of the coordinates preserves the period space. -/
theorem conjVec_mem_periodSpace {v : Fin (m + 1) → ℂ} (hv : v ∈ periodSpace m) :
    conjVec v ∈ periodSpace m := by
  rw [mem_periodSpace, mem_kerS, mem_kerU] at hv ⊢
  have eS : (1 + matOfZC m matS) = castM m (1 + matOfZ m matS) := by
    rw [map_add, map_one, ← matOfZC_eq_castM]
  have eU : (1 + matOfZC m matU + matOfZC m matU2) =
      castM m (1 + matOfZ m matU + matOfZ m matU2) := by
    rw [map_add, map_add, map_one, ← matOfZC_eq_castM, ← matOfZC_eq_castM]
  constructor
  · rw [eS, castM_mulVec_conjVec, ← eS, hv.1, conjVec_zero]
  · rw [eU, castM_mulVec_conjVec, ← eU, hv.2, conjVec_zero]

end PeriodSpaceMembers

/-! ### C. TF1: the cusp forms, twice, and a line, onto the period space -/

section BigPeriod

variable (m : ℕ)

/-- The cusp forms of weight `m + 2` and level one. -/
abbrev cuspSpace : Submodule ℂ (ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) :=
  cuspFormSubmodule 𝒮ℒ ((m + 2 : ℕ) : ℤ)

/-- The Hecke operator of the prime `p` on the cusp forms of weight `m + 2`. -/
def heckeCusp (p : ℕ) [Fact p.Prime] : cuspSpace m →ₗ[ℂ] cuspSpace m :=
  (heckeMF p ((m + 2 : ℕ) : ℤ)).restrict (fun _ hf ↦ heckeMF_isCuspForm p _ hf)

theorem heckeCusp_coe (p : ℕ) [Fact p.Prime] (f : cuspSpace m) :
    ((heckeCusp m p f : cuspSpace m) : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) =
      heckeMF p ((m + 2 : ℕ) : ℤ) (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) := rfl

/-- The period vector, linear on the cusp forms. -/
def periodLin : cuspSpace m →ₗ[ℂ] (Fin (m + 1) → ℂ) where
  toFun f := periodVec (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))
  map_add' f g := periodVec_add _ _ f.2 g.2
  map_smul' c f := periodVec_smul c _ f.2

/-- The conjugate of the period vector of the conjugate form: linear on the cusp forms. -/
def conjPeriodLin : cuspSpace m →ₗ[ℂ] (Fin (m + 1) → ℂ) where
  toFun g := conjVec (periodVec (conjMF _ (g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))))
  map_add' f g := by
    show conjVec (periodVec (conjMF _ ((f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) +
        (g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))))) =
      conjVec (periodVec (conjMF _ (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)))) +
        conjVec (periodVec (conjMF _ (g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))))
    rw [conjMF_add, periodVec_add _ _ ((isCuspForm_conjMF _).mpr f.2)
      ((isCuspForm_conjMF _).mpr g.2), conjVec_add]
  map_smul' c g := by
    show conjVec (periodVec (conjMF _ (c • (g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))))) =
      c • conjVec (periodVec (conjMF _ (g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))))
    rw [conjMF_smul, periodVec_smul _ _ ((isCuspForm_conjMF _).mpr g.2), conjVec_smul,
      Complex.conj_conj]

/-- **TF1.** `(f, g, c) ↦ periodVec f + conjVec (periodVec (conjMF g)) + c • e0C m`. -/
def bigPeriod : (cuspSpace m × cuspSpace m × ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ) :=
  (periodLin m).coprod ((conjPeriodLin m).coprod (LinearMap.toSpanSingleton ℂ _ (e0C m)))

theorem bigPeriod_apply (f g : cuspSpace m) (c : ℂ) :
    bigPeriod m (f, g, c) =
      periodVec (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) +
        (conjVec (periodVec (conjMF _ (g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)))) + c • e0C m) :=
  rfl

/-- **TF1.** The map is injective: the independence of the periods. -/
theorem bigPeriod_injective (hm : Even m) (hm1 : 1 ≤ m) : Function.Injective (bigPeriod m) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨f, g, c⟩ hx
  rw [LinearMap.mem_ker, bigPeriod_apply, ← add_assoc] at hx
  obtain ⟨hf, hg, hc⟩ := periodVec_independent hm hm1 _ _ f.2 ((isCuspForm_conjMF _).mpr g.2) c hx
  have hg' : (g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ)) = 0 := (conjMF_eq_zero_iff _).mp hg
  exact Prod.ext (Subtype.ext hf) (Prod.ext (Subtype.ext hg') hc)

/-- **TF1.** The map lands in the period space. -/
theorem bigPeriod_mem (hm : Even m) (x : cuspSpace m × cuspSpace m × ℂ) :
    bigPeriod m x ∈ periodSpace m := by
  obtain ⟨f, g, c⟩ := x
  rw [bigPeriod_apply]
  exact Submodule.add_mem _ (periodVec_mem_periodSpace m hm _ f.2)
    (Submodule.add_mem _
      (conjVec_mem_periodSpace m
        (periodVec_mem_periodSpace m hm _ ((isCuspForm_conjMF _).mpr g.2)))
      (Submodule.smul_mem _ c (e0C_mem_periodSpace m hm)))

/-- **TF1.** For `m` even, `m ≥ 2`, the range of the map is the period space. -/
theorem range_bigPeriod (hm : Even m) (hm2 : 2 ≤ m) :
    LinearMap.range (bigPeriod m) = periodSpace m := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    exact bigPeriod_mem m hm x
  · rw [LinearMap.finrank_range_of_inj (bigPeriod_injective m hm (by omega)),
      finrank_periodSpace m hm hm2, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    change Module.finrank ℂ (cuspSpace m) + (Module.finrank ℂ (cuspSpace m) + 1) =
      2 * Module.finrank ℂ (cuspSpace m) + 1
    omega

/-- **TF1.** The linear isomorphism onto the period space. -/
def bigEquiv (hm : Even m) (hm2 : 2 ≤ m) :
    (cuspSpace m × cuspSpace m × ℂ) ≃ₗ[ℂ] periodSpace m :=
  (LinearEquiv.ofInjective (bigPeriod m) (bigPeriod_injective m hm (by omega))).trans
    (LinearEquiv.ofEq _ _ (range_bigPeriod m hm hm2))

theorem bigEquiv_coe (hm : Even m) (hm2 : 2 ≤ m) (x : cuspSpace m × cuspSpace m × ℂ) :
    ((bigEquiv m hm hm2 x : periodSpace m) : Fin (m + 1) → ℂ) = bigPeriod m x := rfl

/-- The operator on the source: `T_p` twice, and the scalar `1 + p^(m+1)`. -/
def bigHecke (p : ℕ) [Fact p.Prime] :
    (cuspSpace m × cuspSpace m × ℂ) →ₗ[ℂ] (cuspSpace m × cuspSpace m × ℂ) :=
  (heckeCusp m p).prodMap ((heckeCusp m p).prodMap ((1 + (p : ℂ) ^ (m + 1)) • LinearMap.id))

/-- The map carries the operator of the source to `pzTtilde p`. -/
theorem bigPeriod_bigHecke (hm : Even m) (p : ℕ) [hp : Fact p.Prime]
    (x : cuspSpace m × cuspSpace m × ℂ) :
    bigPeriod m (bigHecke m p x) = matRpC m (pzTtilde p) *ᵥ bigPeriod m x := by
  obtain ⟨f, g, c⟩ := x
  have hL : bigPeriod m (bigHecke m p (f, g, c)) =
      periodVec (heckeMF p ((m + 2 : ℕ) : ℤ) (f : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))) +
        (conjVec (periodVec (conjMF _
          (heckeMF p ((m + 2 : ℕ) : ℤ) (g : ModularForm 𝒮ℒ ((m + 2 : ℕ) : ℤ))))) +
          ((1 + (p : ℂ) ^ (m + 1)) * c) • e0C m) := rfl
  rw [hL, bigPeriod_apply, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    pzTtilde_mulVec_e0C m hm hp.out, matRpC_mulVec_conjVec, ← periodVec_heckeMF hm p _ f.2,
    ← periodVec_heckeMF hm p _ ((isCuspForm_conjMF _).mpr g.2), heckeMF_conjMF, smul_smul,
    mul_comm c]

/-- The trace of the operator of the source. -/
theorem trace_bigHecke (p : ℕ) [Fact p.Prime] :
    LinearMap.trace ℂ (cuspSpace m × cuspSpace m × ℂ) (bigHecke m p) =
      2 * LinearMap.trace ℂ (cuspSpace m) (heckeCusp m p) + (1 + (p : ℂ) ^ (m + 1)) := by
  unfold bigHecke
  rw [LinearMap.trace_prodMap', LinearMap.trace_prodMap', map_smul, LinearMap.trace_id,
    Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  ring

/-- The trace of `pzTtilde p` on the period space, read on the cusp forms. -/
theorem trace_periodSpace_eq (hm : Even m) (hm2 : 2 ≤ m) (p : ℕ) [hp : Fact p.Prime] :
    LinearMap.trace ℂ (periodSpace m)
      ((Matrix.toLin' (matRpC m (pzTtilde p))).restrict
        (pzTtilde_mapsTo_periodSpace m hm hp.out.pos)) =
      2 * LinearMap.trace ℂ (cuspSpace m) (heckeCusp m p) + (1 + (p : ℂ) ^ (m + 1)) := by
  have hconj : (Matrix.toLin' (matRpC m (pzTtilde p))).restrict
      (pzTtilde_mapsTo_periodSpace m hm hp.out.pos) =
      (bigEquiv m hm hm2).conj (bigHecke m p) := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    rw [LinearEquiv.conj_apply]
    change matRpC m (pzTtilde p) *ᵥ (w : Fin (m + 1) → ℂ) =
      bigPeriod m (bigHecke m p ((bigEquiv m hm hm2).symm w))
    rw [bigPeriod_bigHecke m hm p]
    congr 1
    exact (congrArg Subtype.val ((bigEquiv m hm hm2).apply_symm_apply w)).symm
  rw [hconj, LinearMap.trace_conj', trace_bigHecke]

end BigPeriod

/-! ### D. TF: the trace formula -/

/-- The right side of the trace formula at the prime `p` and the weight `m + 2`. At `m = 10` it is the right
side of `TraceFormulaTwelve p`. -/
def traceFormulaRHS (p m : ℕ) : ℚ :=
  -1 - (1 / 2) *
    ∑ t ∈ (Finset.Icc (-(2 * p : ℤ)) (2 * p)).filter (fun t : ℤ => t ^ 2 < 4 * (p : ℤ)),
      (heckeSeq t (p : ℤ) m : ℚ) * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2))

/-- The cast of the integer Hecke sequence is the rational Hecke sequence of the casts. -/
theorem heckeSeq_intCast (t : ℤ) (p m : ℕ) :
    ((heckeSeq t (p : ℤ) m : ℤ) : ℚ) = heckeSeq (t : ℚ) (((p : ℤ)) : ℚ) m := by
  have h := heckeSeq_map (Int.castRingHom ℚ) t (p : ℤ) m
  rw [eq_intCast, eq_intCast, eq_intCast] at h
  exact h

/-- **TF, the trace formula of Eichler and Selberg at level one.** For `m` even, `m ≥ 2`, and `p` prime, the
trace of the Hecke operator `T_p` on the cusp forms of weight `m + 2` is
`-1 - (1/2) Σ_{t² < 4p} heckeSeq t p m * hurwitzH (4p - t²)`. -/
theorem traceFormula_levelOne (m : ℕ) (hm : Even m) (hm2 : 2 ≤ m) (p : ℕ) [hp : Fact p.Prime] :
    LinearMap.trace ℂ (cuspSpace m) (heckeCusp m p) = ((traceFormulaRHS p m : ℚ) : ℂ) := by
  have h1 := trace_periodSpace_eq m hm hm2 p
  rw [trace_pzTtilde_periodSpace m hm (by omega) hp.out.pos] at h1
  have h2 : Matrix.trace (matRpC m (pzTtilde p)) =
      ((Matrix.trace (matRp m (pzTtilde p)) : ℚ) : ℂ) := by
    unfold matRpC
    rw [trace_map_ringHom, eq_ratCast]
  rw [h2, pzTtilde_trace m hm hp.out] at h1
  have h3 : traceFormulaRHS p m = -1 - (1 / 2) *
      ∑ t ∈ (Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ))).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)),
        heckeSeq (t : ℚ) (p : ℚ) m * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) := by
    unfold traceFormulaRHS
    congr 2
  rw [h3]
  push_cast at h1 ⊢
  linear_combination (-1 / 2 : ℂ) * h1

/-! ### E. TF12: the weight twelve, again -/

theorem deltaMF_ne_zero : deltaMF ≠ 0 := by
  intro h
  have h0 := coeffSeq_smul (0 : ℂ) deltaMF 1
  rw [zero_smul, zero_mul, ← h] at h0
  have h1 : coeffSeq deltaMF 1 = 1 := tau_one
  rw [h0] at h1
  exact zero_ne_one h1

/-- On a space of dimension one, an operator has the trace of its eigenvalue. -/
theorem trace_of_finrank_one {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (h1 : Module.finrank ℂ V = 1) (T : V →ₗ[ℂ] V) (v : V) (hv : v ≠ 0) (c : ℂ)
    (hT : T v = c • v) : LinearMap.trace ℂ V T = c := by
  have hT' : T = c • LinearMap.id := by
    apply LinearMap.ext
    intro w
    obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp h1 w
    rw [map_smul, hT, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  rw [hT', map_smul, LinearMap.trace_id, h1, Nat.cast_one, smul_eq_mul, mul_one]

theorem finrank_cuspSpace_ten : Module.finrank ℂ (cuspSpace 10) = 1 := by
  have h1 := finrank_modularForm_eq (10 + 2) (by norm_num) (by decide)
  have h2 := (finrank_modularForm_levelOne (10 + 2) (by decide)).2 (by decide)
  have h3 : (10 + 2) / 12 + 1 = 2 := by norm_num
  rw [h3] at h2
  change Module.finrank ℂ (cuspFormSubmodule 𝒮ℒ ((10 + 2 : ℕ) : ℤ)) = 1
  omega

/-- The trace of `T_p` on the cusp forms of weight twelve is `τ(p)`. -/
theorem trace_heckeCusp_ten (p : ℕ) [Fact p.Prime] :
    LinearMap.trace ℂ (cuspSpace 10) (heckeCusp 10 p) = tau p := by
  have hδ : (⟨deltaMF, deltaMF_isCuspForm⟩ : cuspSpace 10) ≠ 0 := by
    intro h
    exact deltaMF_ne_zero (congrArg Subtype.val h)
  exact trace_of_finrank_one finrank_cuspSpace_ten (heckeCusp 10 p)
    ⟨deltaMF, deltaMF_isCuspForm⟩ hδ (tau p) (Subtype.ext (heckeMF_delta p))

/-- **TF12.** The trace formula at the weight twelve, from (TF): `TraceFormulaTwelve p` at every prime. -/
theorem traceFormulaTwelve_of_levelOne (p : ℕ) [Fact p.Prime] : TraceFormulaTwelve p := by
  have h := traceFormula_levelOne 10 (by decide) (by norm_num) p
  rw [trace_heckeCusp_ten, ← tauZ_cast] at h
  have h' : ((tauZ p : ℚ) : ℂ) = ((traceFormulaRHS p 10 : ℚ) : ℂ) := by
    rw [← h]
    norm_cast
  exact Rat.cast_injective h'

/-! ### F. LW: the law at every even weight -/

/-- **LW, the law at every even weight (Birch).** For `m` even, `m ≥ 2`, and a prime `p ≥ 5`, the sum over the
curves `y² = x³ + a x + b` over `ℤ/p` of the `m`-th Hecke sequence of the trace of Frobenius is
`-(p - 1) (1 + Tr(T_p | S_{m+2}))`. -/
theorem law_levelOne (m : ℕ) (hm : Even m) (hm2 : 2 ≤ m) (p : ℕ) [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) :
    ((galoisSum p m : ℤ) : ℂ) =
      -((p : ℂ) - 1) * (1 + LinearMap.trace ℂ (cuspSpace m) (heckeCusp m p)) := by
  have hp1 : 1 ≤ p := hp.out.pos
  have hH : HasseAt p := Aperanton.HasseBound.hasseAt_of_prime p hp5
  have hD : ∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) → DeuringCount p t :=
    (Aperanton.DeuringLiftAtEveryTrace.lawAt_of_prime_ge_five p hp5).1
  have hmaps : ∀ ab ∈ Finset.univ.filter
      (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0),
      frobTrace p ab.1 ab.2 ∈ hasseSupport p :=
    fun ab hab ↦ (mem_hasseSupport_iff hp1 _).mpr (hH ab (Finset.mem_filter.mp hab).2)
  have hgal : (galoisSum p m : ℚ) =
      ∑ t ∈ hasseSupport p, (pairsWithTrace p t : ℚ) * ((heckeSeq t (p : ℤ) m : ℤ) : ℚ) := by
    unfold galoisSum
    push_cast
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfib : (∑ ab ∈ (Finset.univ.filter
        (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0)).filter
          (fun ab ↦ frobTrace p ab.1 ab.2 = t),
        ((heckeSeq (frobTrace p ab.1 ab.2) (p : ℤ) m : ℤ) : ℚ)) =
        ∑ _ab ∈ (Finset.univ.filter
          (fun ab : ZMod p × ZMod p ↦ 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0)).filter
            (fun ab ↦ frobTrace p ab.1 ab.2 = t), ((heckeSeq t (p : ℤ) m : ℤ) : ℚ) :=
      Finset.sum_congr rfl fun ab hab ↦ by rw [(Finset.mem_filter.mp hab).2]
    rw [hfib, Finset.sum_const, nsmul_eq_mul]
    congr 2
    unfold pairsWithTrace
    congr 1
    ext ab
    simp
  have hterm : ∀ t ∈ hasseSupport p,
      (pairsWithTrace p t : ℚ) * ((heckeSeq t (p : ℤ) m : ℤ) : ℚ) =
        (((p : ℚ) - 1) / 2) *
          (heckeSeq (t : ℚ) (((p : ℤ)) : ℚ) m * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2))) := by
    intro t ht
    rw [hD t ((mem_hasseSupport_iff hp1 t).mp ht), heckeSeq_intCast]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hgal
  have hgalQ : (galoisSum p m : ℚ) = -((p : ℚ) - 1) * (1 + traceFormulaRHS p m) := by
    rw [hgal]
    unfold traceFormulaRHS hasseSupport
    ring
  have hC : ((galoisSum p m : ℤ) : ℂ) = (((galoisSum p m : ℤ) : ℚ) : ℂ) := by norm_cast
  rw [hC, hgalQ, traceFormula_levelOne m hm hm2 p]
  push_cast
  ring

end

end Aperanton.TraceFormulaLevelOne
