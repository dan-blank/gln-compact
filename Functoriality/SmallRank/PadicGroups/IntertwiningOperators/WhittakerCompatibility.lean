import Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalStatements
import Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.GeneralLinearBounds
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.IntertwiningOperatorMajorants
open AdelicSymplecticBasics
open LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v}
variable {T T' : Finset (Sym2 (Fin n))}
instance SLC (l l' : 𝔣.Ch) : LocallyCompactSpace (𝔣.S l l') :=
  locallyCompactSpace_closed_subgroup ((unipotentRadicalSp_closed _).inter (unipotentRadicalSp_closed _))
end SymplecticTransfer.IntertwiningOperatorMajorants
end
end
