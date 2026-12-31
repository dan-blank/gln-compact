import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreTheta.FamilyAnalytic
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.Fibre
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport

open Complex Matrix Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
abbrev Φ₃ : Raw BaseSubfield₂ 1 1 := thFam.raw 3
abbrev Pt := Fin 1 → ℂ
instance instFactPrimeOfNatNat_abelianVarieties : Fact (Nat.Prime 7) := ⟨by norm_num⟩
end MumfordTateTateForms.LG.Sd
