import Mathlib
import AnabelianGeometry.Foundations.Valuations.ResidueNorm.FrobeniusPowerFixed

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace NormResidueCongruence₂

open ResidueFrobeniusPowers

variable {K : Type} [Field K]

def tau (H : Subgroup (HE.GK K)) (F : HE.GK K) (i : ℕ) : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H →ₐ[K] HE.Cl K :=
  ((F ^ i : HE.GK K) : HE.Cl K →ₐ[K] HE.Cl K).comp (IsScalarTower.toAlgHom K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (HE.Cl K))

end NormResidueCongruence₂
end G
end PadicSections
