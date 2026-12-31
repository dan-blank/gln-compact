import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Statement
import AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Tower

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw

abbrev BaseSubfield₂ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {I}
def e₀ : TensorCoordinates₂ 1 1 ℤ := fun s => if s 0 = s 1 then 1 else 0
end MumfordTateTateForms.LG
