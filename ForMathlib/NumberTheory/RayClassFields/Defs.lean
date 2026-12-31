import ForMathlib.NumberTheory.ClassFieldTheory.Frobenius.Defs
import ForMathlib.NumberTheory.ClassFieldTheory.RayGroups

noncomputable section

open NumberField ClassFieldTheory AlgebraicNumberTheory

namespace Science.RayClassFields

variable {K : Type} [Field K] [NumberField K]

structure IsRayClassField (m : Ideal (𝓞 K)) (H : Type) [Field H] [NumberField H] [Algebra K H]
    [IsAbelianGalois K H] : Prop where
  unramified : UnramifiedOutside H m
  ker : (artinMap H).ker ⊓ coprimeIdeals m = rayIdeals m

def artinSymbol (H : Type) [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]
    (I : Ideal (𝓞 K)) : Gal(H/K) :=
  artinMap H (ofIdeal I)

variable {H : Type} [Field H] [NumberField H] [Algebra K H] [IsAbelianGalois K H]

theorem artinSymbol_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    artinSymbol H (I * J) = artinSymbol H I * artinSymbol H J := by
  rw [artinSymbol, ofIdeal_mul hI hJ, map_mul]
  rfl

end Science.RayClassFields
