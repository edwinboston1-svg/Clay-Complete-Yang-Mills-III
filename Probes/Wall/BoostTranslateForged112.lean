/- G112: C3 with the second generator admissible at the rotation of the angle `σ`, where the
   angle `−σ` is asked.  It must fail to elaborate by a type mismatch at the forged argument `hQ`. -/
import Aperanton.OffDiagBoostTranslate4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagBoostCurves
open Aperanton.ContinuumO4Restoration4D (rot01Angle)

theorem g112 {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {P Q : PChain} {ρ σ : ℝ} (hρc : 0 ≤ ρ * Real.cos σ) (hρ : 0 ≤ ρ)
    (hP : P.O4Adm (rot01Angle σ)) (hQ : Q.O4Adm (rot01Angle σ)) :
    kern S P ((Q.shift (ρ * Real.cos σ) hρc).strans (sinVec (ρ * Real.sin σ))) =
      kern S (P.o4 (rot01Angle σ)) ((Q.o4 (rot01Angle (-σ))).shift ρ hρ) :=
  kern_rot_translate ho4 hρc hρ hP hQ
