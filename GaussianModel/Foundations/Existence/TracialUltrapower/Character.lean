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

theorem IsCharacter.exists_tracial (c : IsCharacter φ) :
    ∃ (N : Type) (_ : TracialVonNeumannAlgebra N) (u : Γ →* N), (∀ a, star (u a) = u a⁻¹) ∧ (∀ a, τ (u a) = φ a) ∧ ∀ x, Spans (range u) x := by
  let _ : StarMul Γ := { star := Inv.inv, star_involutive := inv_inv, star_mul := mul_inv_rev }
  have e (a : Γ) : star a = a⁻¹ := rfl
  obtain ⟨N, T, u, s, h⟩ := exists_hull φ c.comm c.pos fun x => ⟨1, by simp [e, mul_assoc]⟩
  exact ⟨N, T, u, fun a => (s a).symm, h⟩

variable (ι Γ) in
def finitary : Subgroup (ι → Γ) where
  carrier := {h | (mulSupport h).Finite}
  one_mem' := by simp
  mul_mem' h k := (h.union k).subset (mulSupport_mul _ _)
  inv_mem' := by simp

end GaussianFoundations.Existence.Model
