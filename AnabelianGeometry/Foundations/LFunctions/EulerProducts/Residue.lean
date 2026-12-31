import AnabelianGeometry.Foundations.LFunctions.EulerProducts.Defs

namespace PadicSections
namespace G
namespace EulerProductIntegrality

open PowerSeries PadicSections.G.EulerProductSignedSet

noncomputable section

def res {F : Type} [Field F] (O : ValuationSubring F) (a : F) : IsLocalRing.ResidueField O :=
  open Classical in if h : a ∈ O then IsLocalRing.residue O ⟨a, h⟩ else 0

end

end EulerProductIntegrality
end G
end PadicSections
