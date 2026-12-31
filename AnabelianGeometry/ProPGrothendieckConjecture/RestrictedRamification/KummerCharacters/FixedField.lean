import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.Part01
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise nonZeroDivisors
section
variable {K M N : Type} [Field K] [Field M] [Field N] [Algebra K M] [Algebra M N] [Algebra K N] [IsScalarTower K M N] [IsGalois K M]
variable {V : Subgroup (M ≃ₐ[K] M)} {E : IntermediateField K N} (ρ : (N ≃ₐ[E] N) →* V)
def clF : Prop := E.fixingSubgroup = V.comap (AlgEquiv.restrictNormalHom M) ∧ ∀ s, AlgEquiv.restrictNormalHom M (rs E s) = ρ s
variable {ρ} (h : clF ρ)
include h
variable [IsGalois K N]
end
end ProPGrothendieck.RestrictedRamification
