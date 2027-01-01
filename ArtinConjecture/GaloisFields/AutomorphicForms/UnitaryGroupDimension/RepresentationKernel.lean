import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.RightTranslation
import Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
open scoped Classical Matrix
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent
open UnitaryBaseChange.InertHeckeOperators (IsLocalProductDecomposition)

section abs
variable {G : Type} [Group G]

instance fd_matrixRepOnFin {d : ℕ} (r : G →* WeilDeligneTheory.Mat d ℂ) : FiniteDimensional ℂ (UnitaryBaseChange.matrixRepOnFin r).Y := by
  unfold UnitaryBaseChange.matrixRepOnFin; infer_instance

def vectorStabilizer₃ (σ : Rp G) (y : σ.Y) : Subgroup G where
  carrier := {g | σ.π g y = y}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at *; rw [hb, ha]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end abs

end ArtinGaloisProofs.UnitaryFormDimension
