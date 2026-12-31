import AnabelianGeometry.Foundations.Statements.MarkedLines.DivisionLevel

namespace PadicSections
namespace G
namespace MarkedLineValuations

open B HR AffineCurveCorrespondences PuncturedLineSections Sa Classical

noncomputable section

def _root_.PadicSections.G.Sa.AmbientTower₂.IsAdmissibleWithoutPlace {K : Type} [Field K] (A : AmbientTower₂ K) : Prop := FiniteDimensional K A.X.F ∧ (∀ g x, A.s g (A.c x) = A.c (g.1 x)) ∧ ∀ f, IsOpen {g : A.X.G | A.s g f = f}
def ForallMarkedLineWithoutPlace (R : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (A : AmbientTower₂ K) (_ : MarkedLine₂ A), Prop) : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => l = 2 → ∀ (A : AmbientTower₂ K) (L : MarkedLine₂ A), A.IsAdmissibleWithoutPlace → L.B → R p K A L
end

end MarkedLineValuations
end G
end PadicSections
