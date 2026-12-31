import GaussianModel.RationalPoints.TestFunctions.IdealsAndIdempotents

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Points Tests ComplexConjugate
open Complex (I)
open scoped Matrix
variable {Z : Flow} {S : Spectrum Z} {σ : URep Z} {t : ℝ}

namespace URep

@[simp] theorem twist_zero (z) : σ.twist 0 z = σ.hom z := by simp [twist_apply]

end URep

end GaussianFoundations.Zeros
