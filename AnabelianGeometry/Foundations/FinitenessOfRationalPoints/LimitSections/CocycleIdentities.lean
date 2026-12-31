import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

namespace PadicSections
namespace B

section Grp
variable {F : Type} [Group F] {Γ : Type} [Group Γ]

theorem cocycle_apply_one (α : Γ →* MulAut F) (c : Γ → F) (hc : IsCocycle α c) : c 1 = 1 := by
  have h := hc 1 1
  rw [mul_one, map_one, MulAut.one_apply] at h
  exact mul_eq_left.mp h.symm

end Grp
end B
end PadicSections
