import Mathlib
import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped TensorProduct Quaternion
noncomputable section
namespace QuaternionJacquetLanglands.M
variable (F : Type) [Field F] [NumberField F]
abbrev FiniteAdeles := FiniteAdeleRing (𝓞 F) F
abbrev FiniteAdelicGLTwo := GL (Fin 2) (FiniteAdeles F)
variable {F}
def Smooth {H : Type} [Group H] (i : FiniteAdelicGLTwo F →* H) (f : H → ℂ) : Prop := IsOpen {k | ∀ g, f (g * i k) = f g}
variable {D : Type} [DivisionRing D] [Algebra F D] (e : FiniteAdeles F ⊗[F] D ≃ₐ[FiniteAdeles F] Matrix (Fin 2) (Fin 2) (FiniteAdeles F))
end QuaternionJacquetLanglands.M
