import AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import AnabelianGeometry.Foundations.Statements.KummerTheory.DegreeZeroDivisors

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
abbrev StabilizerSubcorrespondence (C : Subgroup (HE.GK K × HE.GK K)) (s : HE.Cl K) : Subgroup (HE.GK K × HE.GK K) := C ⊓ (MulAction.stabilizer (HE.GK K) s).comap (MonoidHom.snd _ _)
end AffineCurveCorrespondences
end G
end PadicSections

end
