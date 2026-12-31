import ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Section
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QS
variable {G : Glob F k} (Q : QS G)
def SplitOrbitalIntegrand (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (p : (QL.TA n r → Q.x.K) × (((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) × ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)))) : ℂ :=
  Φ ((Q.splitUnipotentSection n r p.1 p.2.1.1 p.2.1.2 * upperLeftBlockEmbed n a₁)⁻¹ * Q.sX n r (Q.eRS n r) * (Q.splitUnipotentSection n r 0 p.2.2.1 p.2.2.2 * upperLeftBlockEmbed n a₂)) *
    conj (Q.splitOrbitalSuperdiagonalCharacter (Q.splitUnipotentSection n r p.1 p.2.1.1 p.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.splitUnipotentSection n r 0 p.2.2.1 p.2.2.2)
def SplitOrbitalMeasure (n r : ℕ) : Measure ((QL.TA n r → Q.x.K) × (((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) × ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)))) :=
  (Measure.pi fun _ => Q.splitQuotientMeasure).prod
    (((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)).prod
      ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)))
end QS

end ArtinGalois.EllipticWhittakerLocal
