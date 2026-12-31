import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

namespace PadicSections
namespace G
namespace CurveSequenceGaloisGroups
open HE Filter Topology
noncomputable section
variable {K : Type} [Field K] (p l : ℕ) (D : Datum K)
abbrev K1 : Type := Cl (D.Omm 0)
abbrev G0 : Subgroup (GK K) := (D.Km 0).fixingSubgroup
abbrev Pt : Type := ValuationSubring (Cl K) × GK K × ℕ × (K1 D → Cl K)
end
end CurveSequenceGaloisGroups
end G
end PadicSections
