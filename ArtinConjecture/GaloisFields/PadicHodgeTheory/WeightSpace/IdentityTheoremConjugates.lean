import ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.IdentityTheorem
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.PadicLogIdentityTheorem
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent

def IdentityTheoremCosetConjugates : Prop :=
  ∀ (f : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C]
    (σ : Type) [Fintype σ] (L : Layer p f σ) (J : Set (ZMod f)) (χ₀ : Chars p σ) (y : Chars p σ → C),
    0 < f → J ≠ .univ → HolOn (L.coset J χ₀) y →
    ∀ (E : IntermediateField ℚ_[p] (Qp p)), FiniteDimensional ℚ_[p] E → (∀ (w : L.W) (x : Qp p), (∀ g ∈ L.G w, g x = x) → ∀ s : Γ p, s x ∈ E) → ∀ χ₁ ∈ L.coset J χ₀, InE E χ₁ →
      (∃ ε : ℝ, 0 < ε ∧ ∀ χ ∈ L.coset J χ₀, InE E χ → (∀ i, ‖coord χ i - coord χ₁ i‖ < ε) → y χ = 0) →
        ∀ χ ∈ L.coset J χ₀, y χ = 0

end
end ArtinGalois.PadicLogIdentityTheorem
