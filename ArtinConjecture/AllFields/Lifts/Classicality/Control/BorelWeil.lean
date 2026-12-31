import ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import ArtinConjecture.AllFields.Lifts.Classicality.Control.BorelWeil.RegularFunctions
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl

theorem exists_highestWeight_rep {n : ℕ} {a : Fin (n + 1) → ℤ} (h : Antitone a) : ∃ (d : ℕ) (ξ : GL (Fin (n + 1)) ℂ →* WeilDeligneTheory.Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep a ξ := DefiniteUnitaryGroup.tHW _ a h

open Matrix BorelWeil₃

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
