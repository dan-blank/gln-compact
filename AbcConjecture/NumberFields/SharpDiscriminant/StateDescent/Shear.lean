module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.IntegralClosure
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.PolynomialSize

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas.Descent
open MvPolynomial

def shear {s : ℕ} (e : Fin s → ℕ) (P : IntMvPolynomial (s + 1)) : Polynomial (IntMvPolynomial s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → IntMvPolynomial (s + 1)) P)

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas.Descent
