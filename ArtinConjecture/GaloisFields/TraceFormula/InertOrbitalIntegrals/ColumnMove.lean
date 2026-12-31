import ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitIntegrability
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QL
variable {G : Glob F k} (Q : QL G)
def zc (r l : ℕ) (c : Fin l → Q.y.K) : Fin r → Q.x.K := fun i => if h : i.val < l then Q.e.f (c ⟨i.val, h⟩) else 0
def Iin (n r j : ℕ) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (M : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  ∫ p : Q.SectionCoordinates n r j, Ψ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.uP n r j p * M)) * conj (Q.inertSuperdiagonalCharacter (Q.uP n r j p)) ∂Q.muJ n r j
def avR (n r j : ℕ) (η : (Fin r → Q.x.K) → ℂ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  fun s => ∫ x, η x * Φ (Q.act s (Q.nRow n r j x)) ∂Measure.pi fun _ => Q.Dx.dx
def avC (n r j : ℕ) (η : (Fin r → Q.x.K) → ℂ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  fun s => ∫ z, (∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
    Φ (Q.act s (Q.nCol n r j z)) ∂Measure.pi fun _ => Q.Dx.dx
end QL

end ArtinGalois.EllipticWhittakerLocal
