import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Defs
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section CcGrpS

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gp : Subgroup (HE.GK K)}

open Classical in
def ccEv {H : Type} [Group H] {Dat : Set H} {Hs : Subgroup H} (f : VirtualEigenvalueFunctions₂.SubgroupData Dat Hs → UnitsGroupRing₂) (h : H) : UnitsGroupRing₂ :=
  if hh : h ∈ Hs ∧ h ∈ Dat then f ⟨⟨h, hh.1⟩, hh.2⟩ else 0

def ccFix {r : ℕ} (x : PlaceTuplePoints C r) (th : C.L x.1 ≃+* C.L x.1) : Set (HPlace (kF (K := K) p) (C.L x.1)) :=
  {y | (∀ i, C.S x.1 i ≠ y) ∧ (∀ j, x.2.2 j ≠ y) ∧ isFixedPlace₂ C x.1 th y}

variable (T : VcTowG p l n K E0 π c0 S PL C Gp) [Fact l.Prime] (io : Qb →+* PadicAlgCl l)
  (PP : ValuationSubring Qb)

end CcGrpS

end HR
end G
end PadicSections
