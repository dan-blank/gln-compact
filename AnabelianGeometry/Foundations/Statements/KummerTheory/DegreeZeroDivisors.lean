import AnabelianGeometry.Foundations.Statements.KummerTheory.OrderAtPlace
import AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import AnabelianGeometry.Foundations.LFunctions.CharacterSums.ExactRoots

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def KummerOrderProportional (w v : ValuationSubring (HE.Cl K)) (α : ℤ_[l]) : Prop := ∀ f n κ, IsGeometricUnitOnCurve p Y f → Og p Y v f n → (HasKummerOrderAt p l X C w f κ ↔ κ = α * n)
end AffineCurveCorrespondences
end G
end PadicSections
