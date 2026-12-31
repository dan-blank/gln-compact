import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
section
open Filter Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterLimitHom₂
open CyclicBaseChange (tn)
variable {n : ℕ}

def mc (S : Multiset ℂ) : MonoidAlgebra ℤ ℂ := (S.map fun z => MonoidAlgebra.single z (1 : ℤ)).sum

@[simp] theorem mc_cons (a : ℂ) (S : Multiset ℂ) : mc (a ::ₘ S) = MonoidAlgebra.single a 1 + mc S := by
  simp [mc]

end UltrafilterLimitHom₂
end SchurFunctorLifts
end
end
