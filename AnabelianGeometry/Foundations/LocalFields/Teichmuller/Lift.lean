import Mathlib
import AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField
import AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueEmbedding
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace OmExR

variable (p : ℕ) [Fact p.Prime]

local notation "res" => IsLocalRing.residue (OO p)

open Classical in
def T (y : TeichmullerResidueField p) : OO p :=
  if h : ∃ a : OO p, ∃ N : ℕ, (N : TeichmullerResidueField p) ≠ 0 ∧ a ^ N = 1 ∧ res a = y then h.choose else 0

variable (k : Type) [Field k] [Finite k] [CharP k p]

end OmExR

end G
end PadicSections
