import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Defs
namespace PadicSections.G.Kal
open B MultiplicityOne₂ FrattiniFrame Matrix Polynomial
variable {l g : ℕ} [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F]
def K0 {G : Type} [Group G] (α : G →* MulAut F) (ab : F → T0 l g) : Prop :=
  ∀ γ, (∀ f, ab (α γ f) = ab f) → ∀ t, t ≠ 1 → IsCocycleDeterminant ab t (α γ) 1
end PadicSections.G.Kal
