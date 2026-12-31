import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.TriangularDeRhamStatements
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies

def DeRhamCriterionTriangular : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], 7 ≤ q → ∀ f, 0 < f → ∀ (C : Type) [NormedField C] [NormedAlgebra (Qp q) C]
    (B : Boundary q C) (H : Subgroup (Γ q)) (σ : Type) [Fintype σ] (π : Γ q → σ → ℤ_[q]) (ℓ : σ → ℚ_[q])
    (U : Type) [AddCommGroup U] [Module (Qp q) U] [Module.Finite (Qp q) U] (ρ : Γ q → Module.End (Qp q) U)
    (r n : ℕ) (η : Fin n → Γ q → (Qp q)ˣ),
    IsExt f H → IsHom H π → (∀ g ∈ H, ∑ i, ℓ i * π g i = logEps g) → IsRep H ρ → Tri H ρ η →
    f * r = H.index * Module.finrank (Qp q) U →
    ∃ h : (Chars q σ → Γ q → U) → ZMod f → Fin r → MvPowerSeries σ B.F, (∀ c ν i, Bdd (h c ν i)) ∧
      ∀ χ, ∃ (g : ZMod f → GL (Fin r) B.F) (κ : ℕ → (Γ q → U) →ₗ[Qp q] ZMod f → Fin r → Qp q),
        (∀ᶠ n in atTop, IsGraded H (twist ρ (along π (B.θ ℓ n * χ))) n (κ n)) ∧
        ∀ c, IsFamily H π ρ c → ∀ ν i, B.Takes atTop (∑ j, g ν i j * ev (h c ν j) χ) fun n =>
          algebraMap _ C (κ n (c (B.θ ℓ n * χ)) ν i)

end
end ArtinGalois.TriangularDeRhamStatements
