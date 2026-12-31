import AnabelianGeometry.Foundations.TraceFormula.Regulators.TraceFormulaStatement

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open Classical

def Ind : Prop := ∀ (G F : Type) [Group G] [Field F] (Z : Subgroup G) (n m : ℕ) (c : Fin n → G) (W : Z →* Matrix (Fin m) (Fin m) F),
  (∀ g, ∃! i, (c i)⁻¹ * g ∈ Z) → ∃ V : G →* Matrix (Fin n × Fin m) (Fin n × Fin m) F,
    ∀ g i j s t, V g (i, s) (j, t) = if h : (c i)⁻¹ * g * c j ∈ Z then W ⟨_, h⟩ s t else 0

end TowerRegulators
end G
end PadicSections
