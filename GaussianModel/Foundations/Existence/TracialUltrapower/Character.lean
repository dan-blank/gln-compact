import GaussianModel.Foundations.Existence.TracialUltrapower.TraceAlgebra

noncomputable section
namespace GaussianFoundations.Existence.Model
open Function ComplexConjugate Set
open scoped ComplexOrder
variable {A Γ G ι : Type} [Group Γ] [Group G] {φ : Γ → ℂ}

structure IsCharacter (φ : Γ → ℂ) : Prop where
  one : φ 1 = 1
  comm (a b) : φ (a * b) = φ (b * a)
  pos : (Matrix.of fun a b => φ (a⁻¹ * b)).PosSemidef

end GaussianFoundations.Existence.Model
