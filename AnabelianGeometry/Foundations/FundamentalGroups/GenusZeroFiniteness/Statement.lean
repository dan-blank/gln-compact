import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.IfStatement
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.PermutationStatement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Fin0

open B HR GenusZeroSpecialisation

variable {K : Type} [Field K]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def FrAt (l : ℕ) {n : ℕ} (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) :
    Prop :=
  ∃ b : Fin n → Option (ClosureResidueField u), PtNorm b ∧ (∀ i, Option.map (fun x => x ^ GenusZeroNumberField.nrm u) (b i) = b i) ∧
    ∃ al : MarkedLineGaloisGroup l b ≃ₜ* π.ker, Mark π.ker c l b al ∧ ∃ g : HE.GK K, HE.FrobAt g u ∧ ∃ e : E, π e = g ∧
      ∃ ph : MarkedLineTower l b ≃+* MarkedLineTower l b, FixesLineCoordinate l b ph ∧ ActsAsPowOnConstants l b (GenusZeroNumberField.nrm u) ph ∧ Rel π.ker l b ph al e

end Fin0

end G
end PadicSections
