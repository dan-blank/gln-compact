import AnabelianGeometry.Foundations.Adeles.LevelNorm.FiniteSeparable

namespace PadicSections
namespace G

open Classical

section
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

noncomputable def residueOrZero₂ {F : Type} [Field F] (O : ValuationSubring F) (x : F) :
    IsLocalRing.ResidueField O :=
  if h : x ∈ O then IsLocalRing.residue O ⟨x, h⟩ else 0

end

end G
end PadicSections
