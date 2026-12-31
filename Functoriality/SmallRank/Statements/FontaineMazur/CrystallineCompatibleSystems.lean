import Functoriality.SmallRank.Statements.FontaineMazur.ParallelEvenWeight
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace TotallyRealModularity.G.FontaineMazurStatements
def ext {l : ℕ} [Fact l.Prime] (r : AbsGaloisRat → GL (Fin 2) ℤ_[l]) : Rep l 2 := fun g =>
  Matrix.GeneralLinearGroup.map ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom) (r g)
end TotallyRealModularity.G.FontaineMazurStatements
