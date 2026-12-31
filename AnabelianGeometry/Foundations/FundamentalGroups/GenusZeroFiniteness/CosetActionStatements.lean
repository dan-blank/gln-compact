import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement

noncomputable section
namespace PadicSections
namespace G
namespace Fin0
open B HR GenusZeroSpecialisation
variable {K : Type} [Field K]

def PtQ (l : ℕ) (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring (TM K l)) : Prop :=
  (∃ w, IsGaussExtensionOver l u w ∧ V ≤ w ∧ V ≠ w) ∧ ∀ c ∈ u, cM l (GenusZeroFrobeniusCriterion.a3 K) c ∈ V

end Fin0
open NrLE

end G
end PadicSections
