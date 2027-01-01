import GaussianModel.Ramanujan.AutomorphicInduction.Characters
import Reciprocity.AllWeights.AutomorphicForms.Transfers.InductionBaseChangeTensor
import ArtinConjecture.AllFields.EveryField.Main

/-! The Ramanujan bound in every rank. Rank two follows from higher rank by automorphic induction (Arthur-Clozel) along a quadratic extension. -/
namespace RamanujanBound.Main
open RamanujanBound.Statement

theorem ramanujan (n : ℕ) : Ramanujan n :=
  RankTwoByInduction.ramanujan_of_transfers (fun F E _ _ _ _ _ => ReciprocityAllWeights.induction_baseChange_of_head ArtinAllFields.EF.heads.2 F E) n

end RamanujanBound.Main
