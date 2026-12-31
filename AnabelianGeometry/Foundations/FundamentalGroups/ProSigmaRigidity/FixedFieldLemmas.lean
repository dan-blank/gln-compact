import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaRigidity.FixedFieldDescent
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaTower.Compactness

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR IntermediateField

instance isGalois_sigmaTower (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (Si : Set ℕ) (S : Set (HPlace k L)) : IsGalois L (sgT k L A Si S) := isGalois_sgT k L A Si S

end ProSigmaTower
end G
end PadicSections
