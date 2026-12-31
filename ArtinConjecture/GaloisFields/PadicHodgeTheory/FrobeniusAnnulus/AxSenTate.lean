import ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.FixedFields
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle
namespace ArtinGalois.CyclotomicTiltDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def Eps178 : Prop := ∀ G' : Subgroup (Γ p), G'.Normal → IsOpen (G' : Set (Γ p)) → ∀ m₀ : ℕ,
  ∃ (m : ℕ) (γ : Γ p), m₀ ≤ m ∧ 2 ≤ m ∧ γ ∈ G' ∧ EpsNear m γ ∧ ¬ EpsNear (m + 1) γ

def Theta178 : Prop := ∀ (γ : Γ p) (m c : ℕ), 2 ≤ m → m < c → EpsNear m γ → ¬ EpsNear (m + 1) γ →
  (∀ k : ℕ, 1 ≤ k → ¬ p ^ m ∣ k → ((((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c).choose k : ℕ) : ZMod p) = 0) ∧
    ((((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c).choose (p ^ m) : ℕ) : ZMod p) ≠ 0

end
end ArtinGalois.CyclotomicTiltDescent
namespace ArtinGalois.PadicHodgeTateDualityStatements
def Eps178C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.Eps178 q _
def Theta178C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.Theta178 q _
end ArtinGalois.PadicHodgeTateDualityStatements
