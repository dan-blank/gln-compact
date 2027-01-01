import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import GaussianModel.Foundations.ArtinReciprocity.FrobeniusArtinMap
import GaussianModel.Foundations.Ideles.FiniteCompletions
import Mathlib.NumberTheory.RamificationInertia.Galois
import GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalNorms
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.FieldTheory.Finite.GaloisField
import GaussianModel.SteinbergForms.ArithmeticGroups.AdelesAwayFromPrimes
import GaussianModel.Foundations.ArtinReciprocity.HerbrandQuotient
import GaussianModel.Foundations.ArtinReciprocity.Main
import GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.InertPrimes
import GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.CyclicAlgebras
import GaussianModel.SteinbergForms.ArithmeticGroups.ReducedNorm

noncomputable section
namespace SteinbergForms
open NumberField TensorProduct Function Module Hasse
open GaussianFoundations.Ideles hiding ord
open Cyclic (param param_ne_zero)

variable [Base] {B B' R K : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [DivisionRing B'] [Algebra F B'] [Cyclic B'] [CommRing R] [Algebra F R] [Field K] [Algebra F K]

namespace Hasse

scoped instance (priority := low) algebraAlg : Algebra F (Alg B R) := inferInstanceAs (Algebra F (R ⊗[F] B))
scoped instance towerAlg : IsScalarTower F R (Alg B R) := inferInstanceAs (IsScalarTower F R (R ⊗[F] B))

end Hasse

variable [NumberField K] (B)

end SteinbergForms
