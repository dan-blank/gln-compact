import GaussianModel.Foundations.Categories.Completion.MapsOfConstants
import GaussianModel.Foundations.Limit.SubquotientEmbeddings
import GaussianModel.Foundations.RiemannRoch.Tower

noncomputable section
namespace GaussianFoundations.Cat.Completion
open CategoryTheory Limits MonoidalCategory Function Statement Bridge Lin.Sub
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]
  (K : Completion C L) {ι : Type} [Finite ι] {l : List (Letter C)} {E : L.Sub Unit} {S : Set Site}

theorem exists_extension {α β : Type} [MetricSpace α] [MetricSpace β] [CompleteSpace β] {ρ : α → β → Prop} (d : Dense {x | ∃ y, ρ x y}) (c : ℝ)
    (h : ∀ {x y x' y'}, ρ x y → ρ x' y' → dist y y' ≤ c * dist x x') : ∃ f : α → β, Continuous f ∧ ∀ {x y}, ρ x y → f x = y := by
  choose f r using fun x : {x | ∃ y, ρ x y} => x.2
  have u := (LipschitzWith.of_dist_le' (f := f) fun x y => h (r x) (r y)).uniformContinuous
  exact ⟨_, (d.uniformContinuous_extend u).continuous, fun {x y} k => (d.extend_of_ind u ⟨x, y, k⟩).trans (by simpa using h (r ⟨x, y, k⟩) k)⟩

def thin (S : Set Site) (t : List (Letter C)) : Class L := K.uses {a | a.1 ∈ S → a ∈ t}

end GaussianFoundations.Cat.Completion
