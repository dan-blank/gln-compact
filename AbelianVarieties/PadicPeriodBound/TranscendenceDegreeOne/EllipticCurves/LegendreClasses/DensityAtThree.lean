import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreClasses.DensityAtSeven

open Matrix
noncomputable section
namespace MumfordTateTateForms.LG.Sd
def nGq (a b c d e f g h : ZMod 3) : Prop := a + d ≠ 0 ∧ e + h ≠ 0 ∧ -(b * g - c * f) ^ 2 - (b * (h - e) + f * (a - d)) * (c * (e - h) + g * (d - a)) ≠ 0
instance (a b c d e f g h) : Decidable (nGq a b c d e f g h) := by unfold nGq; infer_instance
variable {k : ℕ}
end MumfordTateTateForms.LG.Sd
