import GaussianModel.Foundations.Existence.TracialUltrapower.ClosedSpan

noncomputable section
namespace GaussianFoundations.Existence.Model
open Filter Topology Submodule Function ComplexConjugate Set
open scoped InnerProductSpace ComplexOrder
variable {A H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : A → H}

def form (K : A → A → ℂ) (s : Finset A) (c : A → ℂ) : ℂ := ∑ a ∈ s, ∑ b ∈ s, conj (c a) * K a b * c b

end GaussianFoundations.Existence.Model
