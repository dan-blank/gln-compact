import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.Defs

noncomputable section
namespace MumfordTateTateForms.N

def O : Prop := Fat {p | ¬ (p : ℤ) ∣ tau p}
end MumfordTateTateForms.N
