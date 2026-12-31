import AnabelianGeometry.Foundations.FundamentalGroups.TowerActions.ContinuousActionStatements

namespace PadicSections
namespace G
namespace Sa

open B HR AffineCurveCorrespondences PuncturedLineSections Classical

noncomputable section

section
variable {K : Type} [Field K] (p : ℕ)
def IsTwoPowerDegreeConstant (v : HE.Cl K) : Prop := ∃ e : ℕ, v ^ p ^ 2 ^ e = v
def VanishesLessThanConstants {T : Type} [Field T] (c : HE.Cl K →+* T) (m : ValuationSubring T) (f : T) : Prop := m.valuation f < 1 ∧ ∀ (x : HE.Cl K) (j : ℕ), m.valuation (c x) < 1 → m.valuation (c x) < m.valuation f ^ j
end
end

end Sa
end G
end PadicSections
