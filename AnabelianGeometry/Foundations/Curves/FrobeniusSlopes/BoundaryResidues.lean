import AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.Newton
import AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.DivisorFunction

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open Polynomial

section
variable {O k R E W Z : Type} [CommRing O] [Field k] [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] [CommRing W] [Algebra O W] [Algebra R W] (Λ : LineExpansionData O k R E) (c : Cu O k R E W Z)
def rs (T : Finset Z) (v : W) : O := ∑ b ∈ c.β, Λ.co (-1) (Λ.lb (some b) (Algebra.trace R W v)) - Λ.co 1 (Λ.lb none (Algebra.trace R W v)) + ∑ z ∈ T, Λ.co (-1) (c.l z v)
end
def M1 : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ S : Finset (PadicSections.B.HPlace ka K), ∃ (S' : Finset (PadicSections.B.HPlace ka K)) (t u : K) (f : ka[X][X]) (g : ka[X]), S ⊆ S' ∧ Transcendental ka t ∧ g ≠ 0 ∧ f.Monic ∧
  Irreducible (f.map (mapRingHom (algebraMap ka k))) ∧ (f.map (aeval t).toRingHom).IsRoot u ∧ IntermediateField.adjoin ka {t, u} = ⊤ ∧ (∀ b : k, aeval b g ≠ 0 → (f.map (aeval b).toRingHom).Separable) ∧
  ∀ x, c.bl x ∉ S' ↔ algebraMap K L t ∈ x.1 ∧ aeval (FunctionFieldLFunctionRoots₂.vl x (algebraMap K L t)) g ≠ 0
end FrobeniusSlopes
end G
end PadicSections
