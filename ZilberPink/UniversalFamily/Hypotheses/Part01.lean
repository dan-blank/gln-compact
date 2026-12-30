import ZilberPink.UniversalFamily.Hypotheses.Part02
import ZilberPink.Siegel.ModularFormStatements

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1
open Matrix Complex SiegelZilberPink Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def thR (τ : Pt g) (y : SymplecticIndex g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def lt (τ : Pt g) (x y : SymplecticIndex g → ℝ) : ℂ := ex (-((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) / 2) * thR τ (x + y)
def fib (M : ℕ) (τ : Pt g) (y : SymplecticIndex g → ℝ) (c : LevelCharacteristic g M) : ℂ := lt τ (fun i => ((c i : ℕ) : ℝ) / M) y
def fld {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : Subfield ℂ := K ⊔ Subfield.closure {t | ∃ c₀ c, t = x c / x c₀}
structure Sec (g r M : ℕ) (𝔲 : Sub r) where
  β : Fin (Module.finrank ℚ 𝔲) → Kx g r M →₀ ℕ
  β' : Fin (Module.finrank ℚ 𝔲) → Kx g r M →₀ ℕ
  deg : ∀ i, (β i).degree = (β' i).degree
  ind : ∀ S ∈ 𝔲, (∀ i, Like (Submodule.span ℚ {S}) (β i) (β' i)) → S = 0
def Sec.Z {M : ℕ} {𝔲 : Sub r} (Z : Sec g r M 𝔲) : Set (Pt (g + r)) :=
  {T ∈ mixed g r | mon Z.β (co M T) = mon Z.β' (co M T)}

end HypothesesPart1
