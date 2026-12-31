import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {V : Subgroup X.F} {W W' : ValuationSubring X.E} {a b s s' t : X.E} {γ : X.F} {I : Type} {S : I → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
def carriesPlaceOnLevel (V : Subgroup X.F) (β : X.E → X.E) (W W' : ValuationSubring X.E) : Prop := ∀ a ∈ levelSubfield X V, β a ∈ W' ↔ a ∈ W
end ProPGrothendieck.CurveTowers.A.H
