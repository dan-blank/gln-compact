import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open IntermediateField ProPGrothendieck.CurveTowers.S Filter
open scoped Pointwise Classical
variable {p : ℕ} {X : S.CharPTower p} {W : ValuationSubring X.E}
theorem l2_cs {I : Type} (S : I → ValuationSubring X.E) (w : IsPlaceTrivialOnConstants X.k W) : PlaceCondition X ⊤ S W ∨ ∃ i, ∃ γ : X.F, γ • S i = W :=
  (em _).symm.imp_left fun n => ⟨w, fun i γ _ e => n ⟨i, γ, e⟩⟩
end ProPGrothendieck.CurveTowers.A.H
