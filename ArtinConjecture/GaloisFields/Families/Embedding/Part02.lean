import ArtinConjecture.GaloisFields.Families.HidaControl.QuotientFibres
import ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.LimitIsomorphism
import ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.Main
import ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.GluingPart02
import ArtinConjecture.GaloisFields.Families.LimitComparison.Gluing
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EmbeddingPart02
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem finite_P {B : Base} (D : Datum B) : Finite {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} := by
  have := ArtinGaloisProofs.RationalComparisonGluing.finite_iota D 0
  exact Finite.of_injective (Sum.inl : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → InvertibleOperatorIndex D 0) Sum.inl_injective

end ArtinGaloisProofs.EmbeddingPart02
