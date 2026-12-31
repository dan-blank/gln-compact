import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.LocalWeights
import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovWitnesses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity
open ArtinGalois.EllipticWhittakerLocal

def splitCentreMaximalCompactIndicator {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
    {n : ℕ} (t : Q.x.G n) (s : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  if ∃ z : Q.x.Kˣ, (∀ i j, ‖((z : Q.x.K)⁻¹ • ((t⁻¹ : Q.x.G n).val * s * t.val)) i j‖ ≤ 1) ∧
      ‖((z : Q.x.K)⁻¹ • ((t⁻¹ : Q.x.G n).val * s * t.val)).det‖ = 1 then 1 else 0

end ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity
