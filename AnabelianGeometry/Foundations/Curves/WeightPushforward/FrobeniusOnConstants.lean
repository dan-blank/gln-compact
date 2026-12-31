import Mathlib
import AnabelianGeometry.Foundations.Curves.WeightPushforward.WeilNumbers
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Constants
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyConditions
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightL

open B HR

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  {π : E0 →* HE.GK K} {C : CurveFamilyAnyGenus p l n K π}

variable [Fact p.Prime] [CharP (HE.Cl K) p] {PL : Set (ValuationSubring (HE.Cl K))}

instance charP_kF : CharP (kF (K := K) p) p :=
  ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff (HE.Cl K) p x, ← map_natCast (algebraMap (kF (K := K) p) (HE.Cl K)) x,
      map_eq_zero_iff _ (algebraMap (kF (K := K) p) (HE.Cl K)).injective]⟩

end CcGEightL
end G
end PadicSections

end
