import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusZeroFrobeniusCriterion

open B HR GenusZeroSpecialisation

variable {K : Type} [Field K]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def FrO (l : ℕ) {n : ℕ} (hn : 3 ≤ n) (π : E →* HE.GK K) (c : Fin n → π.ker) (ze : ℕ → HE.Cl K)
    (u : ValuationSubring (HE.Cl K)) (b : Fin n → Option (ClosureResidueField u)) : Prop :=
  PtNorm b ∧ (∀ i, Option.map (fun x => x ^ GenusZeroNumberField.nrm u) (b i) = b i) ∧
  ∃ al : MarkedLineGaloisGroup l b ≃ₜ* π.ker, Mark π.ker c l b al ∧
    (∃ Wb : towerPlace (ClosureResidueField u) (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) l (ptS b),
      Over l b (b ⟨0, by omega⟩) Wb ∧ ∀ m, FrattiniFrame.IsCanonicalGeneratorAtLevel l m (resOr u (ze m)) Wb (al.symm (c ⟨0, by omega⟩))) ∧
    ∃ g : HE.GK K, HE.FrobAt g u ∧ ∃ e : E, π e = g ∧
      ∃ ph : MarkedLineTower l b ≃+* MarkedLineTower l b, FixesLineCoordinate l b ph ∧ ActsAsPowOnConstants l b (GenusZeroNumberField.nrm u) ph ∧ Rel π.ker l b ph al e

end GenusZeroFrobeniusCriterion

end G
end PadicSections
