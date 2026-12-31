import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs

noncomputable section

namespace PadicSections
namespace G

open Filter Topology

def DenseFrobeniusPowers.D1 {K : Type} [Field K] (S : Set (ValuationSubring K)) : Set (HE.GK K × ℕ) :=
  {d | d.2.Prime ∧ ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u ∉ S ∧ HE.Fr d.2 d.1 u 1}

end G
end PadicSections
