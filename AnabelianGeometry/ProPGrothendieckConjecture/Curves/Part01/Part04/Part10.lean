import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S Finset
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {t a b z : X.E} {o : ValuationSubring X.E → X.E → ℤ} {W W' O : ValuationSubring X.E} {γ : X.F}
def carriesValuationSubring (V : Subgroup X.F) (β : X.E → X.E) (W W' : ValuationSubring X.E) : Prop := IsPlaceTrivialOnConstants X.k W ∧ IsPlaceTrivialOnConstants X.k W' ∧ ∀ a, X.IsFixedBySubgroup₆ V a → (β a ∈ W' ↔ a ∈ W)
end ProPGrothendieck.CurveTowers.A.H
