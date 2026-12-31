import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.HomologyForm

namespace PadicSections
namespace G

open Classical

variable {k Ga XX : Type} [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
  [MulAction Ga XX]

def PadicAlgClEmbedsComplex : Prop := ∀ (l : ℕ) (_ : Fact l.Prime), Nonempty (PadicAlgCl l →+* ℂ)

end G
end PadicSections
