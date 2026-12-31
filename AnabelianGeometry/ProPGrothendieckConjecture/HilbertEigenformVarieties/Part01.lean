import AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.PolarisedTori

noncomputable section
open scoped Classical NumberField
open Matrix
namespace HilbertEigenformVarieties
structure To (F : IntermediateField ℚ Qb) (g : ℕ) where
  Λ : AddSubgroup (TorusAmbientSpace g)
  α : ComplexAutomorphismsOver F →* AddMonoid.End (TorusAmbientSpace g ⧸ Λ)
  pol : Pol Λ
variable {F : IntermediateField ℚ Qb} {p : ℕ} [Fact p.Prime] (e : Qb →+* ℂ_[p])
def IsInDecompositionGroup (σ : ComplexAutomorphismsOver F) : Prop := ∀ x y : Qb, (y : ℂ) = σ x → ‖e y‖ = ‖e x‖
def AutomorphismCondition₂ (σ : ComplexAutomorphismsOver F) : Prop := ∀ x y : Qb, (y : ℂ) = σ x → ‖e x‖ ≤ 1 → ‖e y - e x‖ < 1
def InertiaFixesTwoPowerTorsion {g : ℕ} (A : To F g) : Prop :=
  ∃ S, ∀ σ : ComplexAutomorphismsOver F, AutomorphismCondition₂ e σ → Fix S σ.toRingEquiv → ∀ (k : ℕ) x, 2 ^ k • x = 0 → A.α σ x = x
end HilbertEigenformVarieties
