import GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.LocalNorms
import GaussianModel.SteinbergForms.ArithmeticGroups.AdelesAwayFromPrimes
import GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling.HasseNormTheorem
import GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.InertPrimes
import GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.CyclicAlgebras
import GaussianModel.SteinbergForms.ArithmeticGroups.ReducedNorm

noncomputable section
namespace SteinbergForms
open NumberField TensorProduct Function Module Hasse
open GaussianFoundations.Ideles hiding ord
open Cyclic (param param_ne_zero)
set_option linter.unusedSectionVars false

variable [Base] {B B' R K : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [DivisionRing B'] [Algebra F B'] [Cyclic B'] [CommRing R] [Algebra F R] [Field K] [Algebra F K]

namespace Hasse

scoped instance (priority := low) algebraAlg : Algebra F (Alg B R) := inferInstanceAs (Algebra F (R ⊗[F] B))
scoped instance towerAlg : IsScalarTower F R (Alg B R) := inferInstanceAs (IsScalarTower F R (R ⊗[F] B))

end Hasse

variable [NumberField K] (B)

end SteinbergForms
