import AnabelianGeometry.Foundations.Statements.MarkedLines.DivisionLevel
import AnabelianGeometry.Foundations.Heights.FunctionFields.Defs
import AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import AnabelianGeometry.Foundations.Curves.PicardPTorsion.AbelianizedLayer
import AnabelianGeometry.Foundations.GaloisCohomology.ContinuousCocycles.Defs
import AnabelianGeometry.Foundations.Statements.Places.Basic

namespace PadicSections
namespace G
namespace Sa

open B HR AffineCurveCorrespondences PuncturedLineSections Classical

noncomputable section

def W2 : Prop := ForallMarkedLine fun p _ K _ _ A L => ∀ (i i' : Fin L.n) (la γ δ : HE.Cl K) (m : ℕ), 3 ≤ i.1 → 3 ≤ i'.1 → i ≠ i' → L.a i = some la → L.a i' = some γ → δ ^ 2 = γ * (γ - 1) * (γ - la) → 2 ≤ m → m ∣ L.o i' →
  ∃ r ∈ L.M, ∃ M ≤ L.M, r ^ 2 = L.y * (L.y - 1) * (L.y - A.c la) ∧ ∀ (k : ℕ) (ξ Γ : Pt (A.c la)), 1 ≤ k → HasAffineCoordinates ξ L.y r → HasAffineCoordinates Γ (A.c γ) (A.c δ) → (∃ η, 2 ^ k • η = ξ - Γ) ∧
    ∀ η, 2 ^ k • η = ξ - Γ → ∃ L' : MarkedLine₂ A, L'.B ∧ L'.M = M ∧ L.IsFoldAtLevel L' la γ δ r m k η ∧ (L.IsAdmissibleLine p → L'.IsAdmissibleLine p ∧ L.Sub L')
end

end Sa
end G
end PadicSections
