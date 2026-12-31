import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Matrix
noncomputable section
namespace MumfordTateTateForms.LG.Sd
macro "nmem" : tactic => `(tactic| repeat' first | assumption | exact ofNat_mem _ _ | exact one_mem _ | exact intCast_mem _ _ | apply add_mem | apply sub_mem | apply neg_mem | apply pow_mem | apply mul_mem)
end MumfordTateTateForms.LG.Sd
