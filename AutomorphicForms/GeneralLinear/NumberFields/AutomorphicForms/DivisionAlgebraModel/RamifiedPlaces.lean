import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps
import GaussianModel.SteinbergForms.TrueCovers.Statement.Covers
import GaussianModel.SteinbergForms.ArithmeticGroups.SimpleAlgebra
import GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.CyclicPresentation
import GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.AbelianFields
import GaussianModel.SteinbergForms.ArithmeticGroups.AlgebraGroups
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Lemmas
import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.NormaliserComponents
import GaussianModel.SteinbergForms.ArithmeticGroups.LocalCommutators

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open SteinbergForms (Base Cyclic F n ℓ Alg Mat reducedNorm₂ reducedCharpoly baseReducedCharpoly baseReducedNorm unitReducedNorm Ramified)
namespace Iso
variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Pl F)} (A : Away n S B)

def th : Alg B (Ad F) →ₗ[Ad F] Mat (Ad F) := A.θ
def IsAwayPartOrdersMap (r : (Alg B (Ad F))ˣ →* AwayPartTimesOrders n S) : Prop := ∀ x, (r x).1.1.val = 1 + th A (x.val - 1) ∧ (r x).2 = ordersOn₂ S (unitReducedNorm x)

end Iso
end GeneralLinearForms.JacquetLanglandsSteinberg
