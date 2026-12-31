import AbelianVarieties.ThetaFunctions.Assembly.Homomorphisms
import AbelianVarieties.ThetaFunctions.ThetaModels.LinearCoordinates

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {A B C : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A}

def GaloisIntertwines (π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A) (σ : Gal K) (u u' : End ℚ (RationalVectorPair (Fin g))) (N : ℕ) : Prop :=
  ∀ a a', σ • π a = π a' → σ • π (N • u a) = π (N • u' a')

section
variable {σ τ : Gal K} {u u' u'' v v' : End ℚ (RationalVectorPair (Fin g))} {N N' : ℕ}

theorem GaloisIntertwines.left (h : GaloisIntertwines π σ u u' N) (n : ℕ) : GaloisIntertwines π σ u u' (N * n) := fun a a' e => by
  rw [mul_nsmul, mul_nsmul, map_nsmul, map_nsmul π n, smul_comm, h a a' e]

end

end ThetaUniformization.UniformizationLemmas

end
