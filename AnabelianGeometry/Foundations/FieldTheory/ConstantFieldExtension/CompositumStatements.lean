import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open HE

def CompositumWithConstants {K : Type} [Field K] (p : ℕ) (E : IntermediateField K (Cl K)) : Subfield (Cl K) :=
  Subfield.closure ((E : Set (Cl K)) ∪ kSet (K := K) p)

end G
end PadicSections

end
