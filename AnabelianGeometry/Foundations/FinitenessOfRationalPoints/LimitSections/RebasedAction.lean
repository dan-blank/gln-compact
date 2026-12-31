import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.CocycleIdentities

namespace PadicSections
namespace B

section Grp
variable {F : Type} [Group F] {Γ : Type} [Group Γ]

def RebasedAction (α : Γ →* MulAut F) (c₀ : Γ → F) (h₀ : IsCocycle α c₀) : Γ →* MulAut F where
  toFun g := MulAut.conj (c₀ g) * α g
  map_one' := by
    ext f
    simp [cocycle_apply_one α c₀ h₀]
  map_mul' g h := by
    ext f
    show (MulAut.conj (c₀ (g * h)) * α (g * h)) f =
      (MulAut.conj (c₀ g) * α g * (MulAut.conj (c₀ h) * α h)) f
    simp only [MulAut.mul_apply, MulAut.conj_apply, h₀ g h, map_mul, map_inv]

end Grp
end B
end PadicSections
