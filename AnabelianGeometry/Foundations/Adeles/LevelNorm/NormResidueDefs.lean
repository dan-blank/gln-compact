import AnabelianGeometry.Foundations.Adeles.LevelNorm.FiniteSeparable

namespace PadicSections
namespace G

open Classical

section
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

noncomputable def residueOrZero₂ {F : Type} [Field F] (O : ValuationSubring F) (x : F) :
    IsLocalRing.ResidueField O :=
  if h : x ∈ O then IsLocalRing.residue O ⟨x, h⟩ else 0

def isUnramifiedDVRSetting (O : ValuationSubring K) (t : K) (S : Finset (ValuationSubring K')) :
    Prop :=
  FiniteDimensional K K' ∧ Algebra.IsSeparable K K' ∧ IsDiscreteValuationRing O ∧
  Finite (IsLocalRing.ResidueField O) ∧ O.valuation t < 1 ∧
  (∀ a : K, O.valuation a < 1 → O.valuation a ≤ O.valuation t) ∧
  ∀ O' ∈ S, IsDiscreteValuationRing O' ∧ O'.valuation (algebraMap K K' t) < 1 ∧
    ∀ a : K', O'.valuation a < 1 → O'.valuation a ≤ O'.valuation (algebraMap K K' t)

end

end G
end PadicSections
