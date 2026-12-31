import Functoriality.SmallRank.Statements.SatoTate.Defs
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
section
open Filter Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
structure Pre {R B : Type} [CommRing R] (D : Dat R B) (n : ℕ) where
  k : R →+* IntLaurentPolynomialRing n
  v : W n → B
  sh : D.Sh k
  star : ∀ x, k (D.θ x) = bar (k x)
  mul : ∀ x, ∀ᶠ M in deep n, x * D.b (v M) = (k x).coeff.sum fun w c => c • D.b (v (M + w))
  lead : ∀ᶠ M in deep n, Lead (k (D.b (v M))) M
def Kills {A : Type} [CommRing A] (P : Polynomial A) (a : ℕ → A) : Prop := ∀ j, P.sum (fun l c => c * a (j + l)) = 0
end SchurFunctorLifts
end
end
