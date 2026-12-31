import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AbstractGroupFrattiniSeries

def frattiniSeriesOfAbstractGroup (G : Type) [Group G] (l : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | j + 1 => Subgroup.normalClosure ({x | ∃ y ∈ frattiniSeriesOfAbstractGroup G l j, x = y ^ l} ∪
      {x | ∃ a ∈ frattiniSeriesOfAbstractGroup G l j, ∃ c ∈ frattiniSeriesOfAbstractGroup G l j, x = a * c * a⁻¹ * c⁻¹})

instance frattiniSeriesOfAbstractGroup_normal (G : Type) [Group G] (l : ℕ) : ∀ j, (frattiniSeriesOfAbstractGroup G l j).Normal
  | 0 => by rw [frattiniSeriesOfAbstractGroup]; infer_instance
  | _ + 1 => by rw [frattiniSeriesOfAbstractGroup]; infer_instance

end AbstractGroupFrattiniSeries
end G
end PadicSections
