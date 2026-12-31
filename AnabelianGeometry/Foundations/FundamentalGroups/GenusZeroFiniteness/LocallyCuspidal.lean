import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CoordinateChange
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Gluing
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.CosetActionStatements

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation MoebiusChainField SpecialisationDatum NrLE Fin0St Fin0

attribute [local instance] HR.isTopologicalGroup_towerAutPairGroup

namespace Fin0

variable {K : Type} [Field K]

def IsAtCusp (l : ℕ) (i : Fin 3) (V : ValuationSubring (TM K l)) : Prop :=
  ![V.valuation (tM l (GenusZeroFrobeniusCriterion.a3 K)) < 1, V.valuation (tM l (GenusZeroFrobeniusCriterion.a3 K) - 1) < 1, tM l (GenusZeroFrobeniusCriterion.a3 K) ∉ V] i

def CuP (l : ℕ) (i : Fin 3) (V : ValuationSubring (TM K l)) : Prop :=
  (∀ c : HE.Cl K, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ V) ∧ IsAtCusp l i V

end Fin0

end G
end PadicSections
