import ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.FourierInversion
import ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
import ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.JointIntegrability
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PointwiseOrbitStep
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

section
variable {G : Glob F k} (Q : QL G)

def Iin (n r j : ℕ) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (M : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  ∫ p : (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))),
    Ψ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2 * M)) *
      conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2))
    ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
      ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))

end

end ArtinGaloisProofs.PointwiseOrbitStep
