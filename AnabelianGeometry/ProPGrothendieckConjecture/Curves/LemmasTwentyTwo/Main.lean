import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F) (L : IntermediateField (Qb p) F) (W : ValuationSubring F) (s : F)
variable (p) in
def IsUnramifiedSubfield (N : Subfield F) : Prop := ∀ a ∈ N, a ≠ 0 → ∃ z : ℤ, v a = (p : ℝ) ^ z
end
end ProPGrothendieck.CurveTowers.V
