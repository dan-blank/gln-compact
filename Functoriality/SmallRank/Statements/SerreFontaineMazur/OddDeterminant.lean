import Functoriality.SmallRank.Statements.SerreFontaineMazur.SerreFiniteFlat
open NumberField IsDedekindDomain Filter
open NumberField.InfinitePlace.Completion
open scoped Pointwise
noncomputable section
namespace TotallyRealModularity
variable {F : Type} [Field F] [NumberField F]
def IsWeightTwoCuspFormWithCharacter (φ : GT.G F → ℂ) : Prop := GT.IsCusp φ ∧
  (∀ w hw, IsLowestWeightTwoAt φ w hw ∧ ∀ (t : ℝˣ) g, φ (g * GT.jInf w (ringEquivRealOfIsReal hw) (GT.diag t t)) = φ g) ∧
  ∀ v, IsOpen {k | ∀ g, φ (g * GT.jFin v k) = φ g}
end TotallyRealModularity
