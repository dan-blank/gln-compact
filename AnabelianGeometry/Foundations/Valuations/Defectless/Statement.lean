import Mathlib
import AnabelianGeometry.Foundations.Statements.Models.OrdersOnModels
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

def MemPoleMultipleSpace (M : GaussModel b F) (m : ℕ) (f : F) : Prop :=
  (∀ Q : HPlace Ω F, M.t ∈ Q.1 → f ∈ Q.1) ∧ ∀ Q : HPlace Ω F, M.t ∉ Q.1 → f / M.t ^ m ∈ Q.1

def IsOrthonormalInPoleSpace (M : GaussModel b F) (m r : ℕ) (lam : Fin r → F) : Prop :=
  (∀ k, MemPoleMultipleSpace M m (lam k)) ∧ (∀ k i, lam k ∈ M.V i) ∧
  ∀ c : Fin r → Ω, (∀ k, ‖b.j (c k)‖ ≤ 1) → (∃ k, ‖b.j (c k)‖ = 1) →
    ∃ i, (M.V i).valuation (∑ k, algebraMap Ω F (c k) * lam k) = 1

end

def PoleSpaceResidueDimensionBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∃ g : ℕ, ∀ (m : ℕ)
  (lam : Fin (Module.finrank Ω (Submodule.span Ω {f : F | MemPoleMultipleSpace M m f})) → F), IsOrthonormalInPoleSpace M m _ lam →
    ((m * Module.finrank Ω⟮M.t⟯ F + 1 : ℕ) : ℤ) ≤
      g + m * ∑ i, Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) + Module.finrank Ω⟮M.t⟯ F

def ResidueDegreeSumInequality : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), ∑ i, Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) ≤ Module.finrank Ω⟮M.t⟯ F

end PadicSections.G.LocalCurveModels
