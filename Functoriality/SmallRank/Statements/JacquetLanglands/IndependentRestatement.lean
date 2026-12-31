import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex GT TensorProduct NumberField.InfinitePlace.Completion
noncomputable section
namespace QuaternionJacquetLanglands.IndependentRestatement
abbrev FiniteAdeles₅ (F : Type) [Field F] [NumberField F] := FiniteAdeleRing (𝓞 F) F
variable {F : Type} [Field F] [NumberField F]
variable {D : Type} [DivisionRing D] [Algebra F D] (ι : FiniteAdeles₅ F ⊗[F] D ≃ₐ[FiniteAdeles₅ F] Matrix (Fin 2) (Fin 2) (FiniteAdeles₅ F))
end QuaternionJacquetLanglands.IndependentRestatement
