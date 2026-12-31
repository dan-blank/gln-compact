import Mathlib

namespace PadicSections
namespace G
namespace LambdaSeriesRank

open PowerSeries

noncomputable section

variable {Mg : Type} [CommMonoid Mg]

def oneAddU (a : Mg) : (PowerSeries (MonoidAlgebra ℤ Mg))ˣ :=
  have h : IsUnit (1 + C (MonoidAlgebra.of ℤ Mg a) * X : PowerSeries (MonoidAlgebra ℤ Mg)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  h.unit

def lambdaSeries (s : MonoidAlgebra ℤ Mg) : (PowerSeries (MonoidAlgebra ℤ Mg))ˣ :=
  Finsupp.prod s.coeff (fun a m => (oneAddU a) ^ m)

def lam (k : ℕ) (s : MonoidAlgebra ℤ Mg) : MonoidAlgebra ℤ Mg := coeff k (lambdaSeries s : PowerSeries _)

def Eff (s : MonoidAlgebra ℤ Mg) : Prop := ∀ a, 0 ≤ s.coeff a

def rank (s : MonoidAlgebra ℤ Mg) : ℤ := Finsupp.sum s.coeff (fun _ m => m)

end

end LambdaSeriesRank
end G
end PadicSections
