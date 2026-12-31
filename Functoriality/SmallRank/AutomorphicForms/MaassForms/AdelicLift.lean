import Functoriality.SmallRank.AutomorphicForms.MaassForms.IntermediateStatements
import Functoriality.SmallRank.AutomorphicForms.MaassForms.LaplacianInvariance
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SplitCentre02
import Functoriality.SmallRank.AutomorphicForms.MaassForms.LaplacianCalculus
import Functoriality.SmallRank.AutomorphicForms.MaassForms.HeckeEigenvalueBound
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology
open scoped MatrixGroups
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
section nn
variable {A B : Type} [CommRing A] [CommRing B]
theorem nn_add (x y : A) : nn (x + y) = nn x * nn y := Units.ext (by simp [nn, add_comm])
theorem nn_map (f : A →+* B) (x : A) : GeneralLinearGroup.map f (nn x) = nn (f x) :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [nn])
theorem nn_det (x : A) : (nn x).val.det = 1 := by simp [nn]
def wt0 : Fin 2 → ℤ := fun a => if a ≤ 0 then 1 else 0
theorem rad_nn {g : GL (Fin 2) A} (h : Rad wt0 g.val) : g = nn (g.val 0 1) := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j
  · exact h 0 0 le_rfl
  · rfl
  · exact h 1 0 (by simp [wt0])
  · exact h 1 1 le_rfl)
end nn
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {w : InfinitePlace F} {T : Set (Fin 2)} {N : ℕ}
variable {Γ : Subgroup SL(2, ℤ)} {lam : ℂ} {f : ℍ → ℂ}
end MaassForm
end
end
