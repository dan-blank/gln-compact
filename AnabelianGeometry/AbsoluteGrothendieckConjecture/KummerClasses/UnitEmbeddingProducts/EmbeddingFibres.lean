import AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.UnitEmbeddingProducts.NormalClosure

namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
open NumberField ComplexEmbedding
open scoped ComplexConjugate

variable {k : Type} [Field k] [NumberField k] (F : IntermediateField ℚ k)

instance instNumberFieldEmbeddingBase : NumberField F := {}

def embeddingsOver (ψ : F →+* ℂ) : Type :=
  letI := ψ.toAlgebra
  k →ₐ[F] ℂ

noncomputable instance instFintypeEmbeddingsOver (ψ : F →+* ℂ) : Fintype (embeddingsOver F ψ) := by
  letI := ψ.toAlgebra
  exact (inferInstance : Fintype (k →ₐ[F] ℂ))

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
