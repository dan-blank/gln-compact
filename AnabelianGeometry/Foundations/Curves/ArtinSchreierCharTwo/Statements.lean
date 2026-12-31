import Mathlib
import AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes
import AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldDescent.GaloisSubextension
import AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius
import AnabelianGeometry.Foundations.FundamentalGroups.FiniteFibres.PowerIntegrality
import AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Reduction
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.EllAdicPower

noncomputable section

namespace PadicSections
namespace G

def IsOrderTwentyOneChar {F : Type} [Field F] (χ : F → AlgebraicClosure ℚ) : Prop :=
  χ 0 = 0 ∧ χ 1 = 1 ∧ (∀ a b, χ (a * b) = χ a * χ b) ∧ ∀ a, a ≠ 0 → (χ a = 1 ↔ a ^ 3 = 1)

def TwistedKloostermanSum {F : Type} [Field F] [Fintype F] (ψ χ : F → AlgebraicClosure ℚ) (t : F) :
    AlgebraicClosure ℚ :=
  ∑ x : F, ψ (x + t * x⁻¹) * χ x

end G
end PadicSections
