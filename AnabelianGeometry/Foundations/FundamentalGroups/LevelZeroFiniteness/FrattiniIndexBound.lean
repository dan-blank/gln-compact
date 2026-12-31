import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AbstractFrattiniIndex

def afr (G : Type) [Group G] (l : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | j + 1 => Subgroup.normalClosure ({x | ∃ y ∈ afr G l j, x = y ^ l} ∪
      {x | ∃ a ∈ afr G l j, ∃ c ∈ afr G l j, x = a * c * a⁻¹ * c⁻¹})

instance frattini_series_term_normal (G : Type) [Group G] (l : ℕ) : ∀ j, (afr G l j).Normal
  | 0 => by rw [afr]; infer_instance
  | _ + 1 => by rw [afr]; infer_instance

end AbstractFrattiniIndex
end G
end PadicSections
