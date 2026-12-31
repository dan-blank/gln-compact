import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.Defs

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
abbrev CanonicalBasisIndex (g n : ℕ) : Type := (Fin (3 * g + 2) × Fin (3 * g + 2) × Fin (6 * g + 3)) ⊕ (Fin (3 * g + 2) × Fin n)
end
end LabelledCurveModuli
end G
end PadicSections
