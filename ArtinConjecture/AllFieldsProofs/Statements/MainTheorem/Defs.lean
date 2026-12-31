import Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
import Functoriality.Statements.Statements.AutomorphicRepresentations.Defs

set_option autoImplicit false

open scoped NumberField Polynomial Matrix
open NumberField IsDedekindDomain DworkFamily.St Matrix
open LocalCorrespondence (lf)

noncomputable section
namespace ArtinAllFieldsProofs.Top

variable {p : ℕ} [Fact p.Prime]

def Splits (p : ℕ) (E : Fld) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → DecompositionGroupAt P ≤ Gal E

end ArtinAllFieldsProofs.Top
