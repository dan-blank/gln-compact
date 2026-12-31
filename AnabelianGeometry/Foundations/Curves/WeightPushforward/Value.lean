import Mathlib
import AnabelianGeometry.Foundations.Curves.WeightPushforward.Reduction
import AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.AdamsOperations

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightE

open B HR

def primePowerUnit (p d : ℕ) (hp : p ≠ 0) : Qbˣ := Units.mk0 ((p : Qb) ^ d) (pow_ne_zero _ (Nat.cast_ne_zero.2 hp))

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}

variable (T : VcTowG p l n K E0 π c0 S PL C (Gla 1 1)) [Fact l.Prime]
  (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb)

end CcGEightE
end G
end PadicSections

end
