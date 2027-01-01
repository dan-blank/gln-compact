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
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain Ideal
open GaussianFoundations.Ideles hiding ord
open scoped Pointwise

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {p n : ℕ} [prime : Fact p.Prime] {σ : Gal(K/F)} {v : Place F}

def IsFrobenius (p : ℕ) (σ : K → K) : Prop := ∀ x, IsIntegral ℤ x → IsIntegral ℤ ((σ x - x ^ p) / p)

end SteinbergForms.Hasse
