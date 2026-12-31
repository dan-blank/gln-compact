import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A MulAction
open ValuationSubring hiding one_mem zero_mem mul_mem add_mem neg_mem
open scoped Pointwise
variable {k E G : Type} [Field k] [Field E] [Algebra k E] {W W' : ValuationSubring E} {y a a' t : E} {c : k} [Group G] [MulSemiringAction G E] {N : Subgroup G}
variable [IsAlgClosed k] [SMulCommClass G k E]
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Algebra.IsAlgebraic k⟮y⟯ E] (p : ℕ) [Fact p.Prime] [CharP k p]
variable (k G y) in
def groupActionHypothesis : Prop := Transcendental k y ∧ (∀ a : E, IsOpen {γ : G | γ • a = a}) ∧ (∀ γ : G, γ • y = y) ∧ ∀ (W : ValuationSubring E) (γ : G), IsPlaceTrivialOnConstants k W → γ • W = W → γ = 1
variable (H : groupActionHypothesis k G y)
include H
include p
end ProPGrothendieck.CurveTowers.S
