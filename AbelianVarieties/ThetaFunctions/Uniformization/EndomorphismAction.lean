import AbelianVarieties.ThetaFunctions.Assembly.Homomorphisms
import AbelianVarieties.ThetaFunctions.ThetaModels.ComplexLinear
import AbelianVarieties.ThetaFunctions.ThetaModels.LinearCoordinates
import AbelianVarieties.ThetaFunctions.GeometricPoints.MorphismStabilizer
import AbelianVarieties.ThetaFunctions.Uniformization.AlgebraicHomomorphism
import AbelianVarieties.ThetaFunctions.Uniformization.ExistencePart03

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

theorem GaloisIntertwines.right (h : GaloisIntertwines π σ u u' N) (n : ℕ) : GaloisIntertwines π σ u u' (n * N) := mul_comm N n ▸ h.left n

theorem GaloisIntertwines.add (h : GaloisIntertwines π σ u u' N) (k : GaloisIntertwines π σ v v' N) : GaloisIntertwines π σ (u + v) (u' + v') N := fun a a' e => by
  simp only [LinearMap.add_apply, map_add, smul_add, h a a' e, k a a' e]

theorem GaloisIntertwines.mul (h : GaloisIntertwines π σ u u' N) (k : GaloisIntertwines π σ v v' N') : GaloisIntertwines π σ (u * v) (u' * v') (N' * N) :=
  fun a a' e => by simpa only [End.mul_apply, mul_nsmul, map_nsmul u, map_nsmul u'] using h _ _ (k a a' e)

end

end ThetaUniformization.UniformizationLemmas

end
