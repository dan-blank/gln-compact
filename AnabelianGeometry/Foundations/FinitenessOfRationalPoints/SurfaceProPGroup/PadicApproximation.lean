import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.DeviationSymbols

set_option linter.unusedSectionVars false

open Matrix

namespace PadicSections
namespace B
namespace DeviationSymbols

section Surf
variable {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
  (Φ : WordSymbolFiltration Λ r F) {ι : Type} [Fintype ι] [DecidableEq ι] (κ : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] (Λ.E → ℤ_[p]))
  (ab : F → (ι → ℤ_[p])) (gen : Λ.E → F)

theorem ab_one (hab : ∀ a b, ab (a * b) = ab a + ab b) : ab 1 = 0 := by
  have := hab 1 1
  rw [mul_one] at this
  calc ab 1 = ab 1 + ab 1 - ab 1 := by abel
    _ = ab 1 - ab 1 := by rw [← this]
    _ = 0 := sub_self _

end Surf

end DeviationSymbols
end B
end PadicSections
