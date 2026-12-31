import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Defs

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gp : Subgroup (HE.GK K)}
  {Gla : ℕ → ℕ → Subgroup (HE.GK K)} {m b : ℕ}

def ccDat (T : VcTowG p l n K E0 π c0 S PL C Gp) (r : ℕ) : Set (T.E r) :=
  {h | ∃ x : PlaceTuplePoints C r, hasAdmittedFamilyWitness T r x h}

end HR
end G
end PadicSections
