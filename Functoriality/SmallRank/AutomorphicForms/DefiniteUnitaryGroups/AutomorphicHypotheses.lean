import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Functoriality.SmallRank.AutomorphicForms.Definitions.AttachedGaloisRepresentations
import Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
section

open scoped NumberField Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions

namespace DefiniteUnitaryGroup

theorem ex_above (E : Type) [Field E] [NumberField E] [Algebra E Qb] (w : Pl E) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ P.under _ = w.asIdeal := by
  have := w.isMaximal
  obtain ⟨P, h, h'⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) w.asIdeal
  exact ⟨P, h, h'.over.symm⟩

end DefiniteUnitaryGroup
end
