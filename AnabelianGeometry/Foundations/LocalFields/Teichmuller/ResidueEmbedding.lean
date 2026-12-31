import Mathlib
import AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField

noncomputable section

namespace PadicSections
namespace G
namespace OmExR

variable (p : ℕ) [Fact p.Prime]

local notation "res" => IsLocalRing.residue (OO p)

end OmExR
end G
end PadicSections
