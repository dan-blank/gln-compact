import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions.MM
open AbsoluteGrothendieck.SecondMomentDistributions Polynomial
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem e_hom_T {V : Subgroup F} (Φ : MulAut F) (hΦ : Continuous Φ) (hK : Keeps Φ V)
    {g : F → ℤ_[p]} (hg : IsHom p V g) :
    IsHom p V (LinearMap.funLeft ℤ_[p] ℤ_[p] Φ g) := by
  show IsHom p V (g ∘ Φ)
  refine ⟨hg.1.comp hΦ.continuousOn (fun x hx => (hK x).mpr hx), fun x hx y hy => ?_⟩
  simp only [Function.comp_apply, map_mul]
  exact hg.2 _ ((hK x).mpr hx) _ ((hK y).mpr hy)

end Group

end
end AbsoluteGrothendieck.SecondMomentDistributions.MM
