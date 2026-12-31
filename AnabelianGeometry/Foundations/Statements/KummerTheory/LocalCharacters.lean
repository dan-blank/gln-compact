import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
abbrev ConstantFieldCompositum₄ (X : Cv K) : Subfield (HE.Cl K) := Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)
end AffineCurveCorrespondences
end G
end PadicSections
