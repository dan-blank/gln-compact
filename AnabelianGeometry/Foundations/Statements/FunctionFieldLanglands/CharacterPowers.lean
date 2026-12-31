import AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.VirtualRepresentations
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HR
def CharpolyFactorPow : Prop := ∀ (R : Type) [CommRing R] (m m' j : ℕ) (U₁ : Matrix (Fin (m + m')) (Fin (m + m')) R) (U₂ : Matrix (Fin m') (Fin m') R) (A : Multiset R), A.card = m →
  U₁.charpoly = (A.map fun a => Polynomial.X - Polynomial.C a).prod * U₂.charpoly → (U₁ ^ j).charpoly = (A.map fun a => Polynomial.X - Polynomial.C (a ^ j)).prod * (U₂ ^ j).charpoly
end PadicSections.G.FunctionFieldLanglands
