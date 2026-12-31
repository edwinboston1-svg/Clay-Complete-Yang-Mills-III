"""Rebuild only the import subset in an isolated empty directory.
Run with a local checkout at the reviewed commit as argv[1].
Do not place this extracted module in the actual repository.
"""
from pathlib import Path
import hashlib,sys
repo=Path(sys.argv[1]).resolve()/'LEAN/aperanton/Aperanton'
files={'t1': 'LatticeGaugeModel4D.lean', 's0': 'RescaledOffDiagShellBound4D.lean', 's1': 'LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D.lean', 's3': 'CovariantSoftBlockStep4D.lean', 't3': 'UVCurvedFibreAndCoarseCumulant4D.lean', 't4': 'RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D.lean', 'kernel.lean': 'KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D.lean', 'f8': 'RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D.lean'}
hashes={'t1': '773f44def2a15c4341fad6fb7d7a68db92b2be844b96ac0d19239901273f1d32', 's0': '129d4fe034149a9e0d0c4a3650ce42a33e1712b4fde6ba19ec1a5f00dd95b922', 's1': 'f7757d9f104ba64f88ffe8b721d4b8f5b6a6a8698dd53b36c556659c4a6a821f', 's3': '1ee7c8f3bf5f62bf45495e845e1efe6d58283c18409bf14ba7c182a4f5ae4555', 't3': 'ada9210b763b95bfac85563f3855f91be8feae38325d29007c62629a103b5132', 't4': '3bd43fb182bef8cc2e2a304a55b41069cf0dd16ac73c65a4955f42cf609e4e8f', 'kernel.lean': '40ebe82f8ad0cff95f327b6123af055dcf77bd13222463a7a8c60d00c86772f9', 'f8': '214b6e0e60c8b1e97d0e6a801467c955b75fdb671a6d287addb056c5caf0fbd1'}
def source(name):
 data=(repo/files[name]).read_bytes()
 assert hashlib.sha256(data).hexdigest()==hashes[name], 'different revision: '+files[name]
 return data.decode()

def part(name,*indices):
 a=source(name).splitlines()
 return '\n'.join('\n'.join(a[l-1:r]) for l,r in zip(indices[::2],indices[1::2]))+'\n'
K='Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D'
R='Aperanton.RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D'
D='Aperanton.UVCurvedFibreAndCoarseCumulant4D'
L='Aperanton.LatticeGaugeModel4D'
S='Aperanton.RescaledOffDiagShellBound4D'
C='Aperanton.CovariantSoftBlockStep4D'
def ns(n,t):return 'namespace '+n+'\n'+t+'\nend '+n+'\n'
s='import Mathlib.MeasureTheory.Integral.Bochner.Basic\nimport Mathlib.MeasureTheory.Constructions.Pi\nimport Mathlib.Tactic.Ring\nimport Mathlib.Tactic.Linarith\nimport Mathlib.Data.ZMod.Basic\n'+'''
set_option autoImplicit false
noncomputable section
'''+ns(L,part('t1',496,503,556,557,566,571))+'open '+L+'\n'+ns(C,part('s3',136,137))+ns(S,part('s0',278,279)+'''
lemma torusCoordDist_self (M : ℕ) (x : ZMod M) : torusCoordDist M x x = 0 := by
  simp [torusCoordDist]
lemma torusCoordDist_symm (M : ℕ) (x y : ZMod M) : torusCoordDist M x y = torusCoordDist M y x := min_comm .. 
lemma torusCoordDist_triangle {M : ℕ} [NeZero M] (x y z : ZMod M) :
    torusCoordDist M x z ≤ torusCoordDist M x y + torusCoordDist M y z := by
  have add (a b : ZMod M) : (a+b).val ≤ a.val+b.val := by rw [ZMod.val_add]; exact Nat.mod_le .. 
  have pos (a b : ZMod M) (h : a.val ≤ b.val) : (b-a).val = b.val-a.val := by
    rw [ZMod.val_sub h]
  unfold torusCoordDist
  have e1 := add (x-y) (y-z)
  have e2 := add (z-y) (y-x)
  rw [sub_add_sub_cancel] at e1 e2
  have h (a b : ZMod M) : min (a-b).val (b-a).val ≤ a.val+b.val := by
    rcases le_total a.val b.val with h|h
    · have := pos a b h
      omega
    · have := pos b a h
      omega
  have e3 := h (x-y) (z-y)
  have e4 := h (y-z) (y-x)
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at e3
  rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left] at e4
  omega
''')+'open '+S+'\n'+ns(D,part('t3',123,124,130,172))+ns(R,part('s1',59,64)+part('t4',159,161)+'''
section
variable {G : Type*} [Group G] {L t a b c : ℕ}
'''+part('t4',245,250,289,291,372,377,574,584)+'end\n'+part('t4',759,771,797,855,1404,1467))+ns(K,'open '+R+'\n'+part('kernel.lean',407,410)+'''
section
variable {G : Type*} [Group G] {N : Fin 4 → ℕ}
'''+part('kernel.lean',510,512,531,554,575,590)+'end\n'+part('kernel.lean',620,624))+'end\n'+part('f8',107,369)+'end Repairs\n'+part('f8',415,422)+'end After\n'+part('f8',546,569,584,588)+'end\nend Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D\n'
Path('Aperanton').mkdir(exist_ok=True)
with Path('Aperanton', files['f8']).open('x') as out:
 out.write(s)
