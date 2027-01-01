import GaussianModel.MaassForms.Automorphic.LSeries.CuspDecay

noncomputable section
namespace Maass.Automorphic.Lift
open Statement Series UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
variable {N : ℕ} {f : ℍ → ℂ} {μ : ℂ}

abbrev ofRat : GL (Fin 2) ℚ →* GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)

def Cuspidal (f : ℍ → ℂ) : Prop := ∀ γ (z : ℍ), ∃ C, ∀ T : ℝ, ‖∫ x in 0..T, f (ofRat γ • (x +ᵥ z))‖ ≤ C

end Maass.Automorphic.Lift
