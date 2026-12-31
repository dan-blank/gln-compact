import GaussianModel.Foundations.Laurent.GaloisGroup.Basic

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label
variable {R : Type} [OpField R] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Y : Cover R G} {N : Subgroup G} {π : H →ₜ* G}
set_option linter.unusedSectionVars false

@[simp] theorem range_subHom : (subHom N : N →* G).range = N := N.range_subtype

namespace Cover

variable [c : IsClosed (N : Set G)] {Z Z' : Cover R N}

variable [N.Normal]

variable (N) in
def _root_.GaussianFoundations.Laurent.normalHom (g : G) : N →ₜ* N :=
  ⟨(MulAut.conjNormal g).toMonoidHom, ((IsTopologicalGroup.continuous_conj g).comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem _root_.GaussianFoundations.Laurent.normalHom_apply (g : G) (x) : (normalHom N g x : G) = g * x * g⁻¹ := rfl

end Cover
end GaussianFoundations.Laurent
