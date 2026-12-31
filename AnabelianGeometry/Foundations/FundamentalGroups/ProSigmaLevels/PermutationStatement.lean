import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.Coefficients

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace TowerLiftExistence

open B HR

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]

def IsCompatibleTowerAutomorphism {n : ℕ} (l : ℕ) (π : E →* HE.GK K) (F : Subgroup E) (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (e : E)
    (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)) : Prop :=
  (∀ x : L, ∃ y : L, th (algebraMap L _ x) = algebraMap L _ y) ∧
  (∀ x : L, ∃ y : L, th.symm (algebraMap L _ x) = algebraMap L _ y) ∧
  (∀ x : HE.Cl K, th (algebraMap L _ (algebraMap _ L x)) = algebraMap L _ (algebraMap _ L ((π e) x))) ∧
  MarkingIntertwinesConj F l S th al e

end TowerLiftExistence
end G
end PadicSections
