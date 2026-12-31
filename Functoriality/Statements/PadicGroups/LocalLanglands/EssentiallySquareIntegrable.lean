import Functoriality.Statements.Statements.LocalLanglands.Consistency
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Functoriality.Statements.Statements.LocalLanglands.Tempered
import Functoriality.Statements.Statements.LocalLanglands.FactorsOfPairs
import Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Functoriality.SmallRank.PadicGroups.Steinberg.ExistenceAndTwists
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace EssSquareIntegrableRec
variable {x : LF} {n : ℕ}
theorem ess_pos {U : WD x n} {t : ℝ} (h : U.IsEssentiallyDiscreteParameter t) : 0 < n := by
  obtain ⟨⟨m, k, V, hV, e, -⟩, -⟩ := h
  have := hV.1
  rw [e]
  positivity
end EssSquareIntegrableRec
open EssSquareIntegrableRec
end LocalCorrespondence
end
