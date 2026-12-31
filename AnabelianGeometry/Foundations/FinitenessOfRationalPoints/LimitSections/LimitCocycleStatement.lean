import AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs

universe v' w'

namespace PadicSections
namespace B

def IsConjugatedByCocycle {F : Type v'} [Group F] {Γ : Type w'} [Group Γ] (α α' : Γ →* MulAut F)
    (c₀ : Γ → F) : Prop :=
  ∀ g f, α' g f = c₀ g * α g f * (c₀ g)⁻¹

def rel {F : Type v'} [Group F] {Γ : Type w'} (c c₀ : Γ → F) (g : Γ) : F := c g * (c₀ g)⁻¹

end B
end PadicSections
