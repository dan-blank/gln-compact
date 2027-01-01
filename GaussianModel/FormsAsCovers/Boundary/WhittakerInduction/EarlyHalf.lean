import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.SmallBump
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.FourierExpansion

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Grand.Test Grand.𝔸 Filter Topology Set Support
open Matrix hiding vec map
open GaussianFoundations.Ideles (Adele)
variable {P : Type} {n j : ℕ} [HasField n] [Divisors P] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E]
  {l l' : Multiset (P → ℝ)} {K : Set (Frame n (j + 1))} {w : Frame n (j + 1) → ℂ} {φ b : Test (Fin n) ℝ} {μ : Test (Fin n) ℂ}

def selected (φ b : Test (Fin n) ℝ) (Λ : Frame n j) := rePart (along (toComplex φ) (toComplex b) (resMat n (square Λ)))

@[simp] theorem selected_apply (Λ : Frame n j) (y) : selected φ b Λ y = φ y * b (resMat n (square Λ) *ᵥ y) := by simp [selected]

end FormsAsCovers.Boundary
