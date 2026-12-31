import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.PadicLogarithm
import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.NumberFieldStatements
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.NoInertia
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.DecompositionSurjective

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂
open PadicInt Polynomial Finset NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]
def IsCompatibleRootCharacterSystem (Z : ℕ → AddChar ℤ_[p] Ω) : Prop := ∀ N, (∀ a, Z N a = 1 ↔ (p : ℤ_[p]) ^ N ∣ a) ∧ (∀ a, Z (N + 1) (p * a) = Z N a) ∧ ∀ ξ, ξ ^ p ^ N = 1 → ∃ a, Z N a = ξ
variable {Y : ℕ → AddChar ℤ_[p] Ω} (y : IsCompatibleRootCharacterSystem Y)
include y
variable [CharZero Ω] [IsAlgClosure ℚ Ω]
end ProPGrothendieck.KummerCharacters₂
