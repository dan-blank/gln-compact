import AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import AnabelianGeometry.Foundations.Statements.Places.Basic

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def FrobeniusDegreesAtPlace : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)), FiniteDimensional K F → w ≠ ⊤ → ∃ N : ℕ, 1 ≤ N ∧
  Nat.card (IsLocalRing.ResidueField (w.comap (algebraMap F (HE.Cl K)))) = p ^ N ∧ ∀ n, 1 ≤ n → ((∃ g ∈ F.fixingSubgroup, HE.Fr p g w n) ↔ N ∣ n)
end AffineCurveCorrespondences
end G
end PadicSections
