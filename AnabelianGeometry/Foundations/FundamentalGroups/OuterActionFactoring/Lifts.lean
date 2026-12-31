import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Conjugation
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

section Grp
variable (k L A F AA l S)
abbrev ExtendedTower : Type := twT A F AA l (ConstantAndGenericPlaces k L A F S)
variable {k L A F AA l S}

end Grp

end G
end PadicSections
