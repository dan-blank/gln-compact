import GaussianModel.RankTwo.Foundations.ValuedFields.Defs
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import GaussianModel.RankTwo.Foundations.ValuedFields.Basic
import GaussianModel.RankTwo.Foundations.ValuedFields.Fibre
import GaussianModel.RankTwo.Foundations.ValuedFields.Support
import GaussianModel.MaassForms.Reduction.Valuation.ResidueField
import GaussianModel.MaassForms.Reduction.ValuationRanks.PoleRanks
import GaussianModel.RankTwo.Lattices.RayClasses
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.FieldTheory.Finite.Basic
import GaussianModel.MaassForms.Variety.Systems

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass Filter Topology TensorProduct Function ValuedField Finset
open Module (finrank End)

instance finite_pi {R α : Type} [CommRing R] [Finite α] {T : α → Type} [∀ k, CommRing (T k)] [∀ k, Algebra R (T k)] [∀ k, Module.Finite R (T k)] :
    @Module.Finite R (∀ k, T k) _ (Pi.commRing (f := T)).toCommSemiring.toSemiring.toAddCommMonoid (Pi.algebra α T).toModule := Module.Finite.pi

variable {n e Q Q' : ℕ} {p : RayPrime}

variable {K : Lin} [Tensor K] [ValuedField K] {S S' : Set Site} {M : ℕ} 

end RankTwoForms.Points.Grid
