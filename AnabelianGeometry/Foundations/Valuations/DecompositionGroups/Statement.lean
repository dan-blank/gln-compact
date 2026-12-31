import AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

def DecompositionGroupBasics : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ (M : IntermediateField K (HE.Cl K)) w', (∀ z ∈ M, z ∈ w ↔ z ∈ w') →
    ∃ τ ∈ M.fixingSubgroup, HE.act τ w' = w) ∧ (∀ g : HE.GK K, HE.InertAt g w ↔ HE.act g w = w ∧ ∀ c ∈ HE.kSet (K := K) p, g c = c) ∧
  (∀ x ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1) ∧ IsClosed {g : HE.GK K | HE.act g w = w} ∧ ∀ F : IntermediateField K (HE.Cl K), FiniteDimensional K F →
    (∃ u, IsUniformiserOfSubfield F.toSubfield w u) ∧ ∀ u, IsUniformiserOfSubfield F.toSubfield w u → IsUniformiserOfSubfield (Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) w u
end AffineCurveCorrespondences
end G
end PadicSections
