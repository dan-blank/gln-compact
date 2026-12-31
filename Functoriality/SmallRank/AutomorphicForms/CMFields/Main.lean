import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory NumberField SymmetricPowerDeduction.AutomorphicData
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ}
def nf (k : Fld) [NumberField k] [h : IsTotallyReal k] : SymmetricPowerDeduction.TotallyRealSubfield := ⟨k, inferInstance, h⟩
lemma Tg_finset_sum {I : Type} (s : Finset I) (φ : I → Fam k) (t Q g) : TransportedLocalInvariant (∑ i ∈ s, φ i) t Q g = ∑ i ∈ s, TransportedLocalInvariant (φ i) t Q g := by
  induction s using Finset.induction_on with
  | empty => unfold TransportedLocalInvariant; split_ifs <;> simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Tg_add_fam, ih]
end AutomorphicRepresentationsGL.CM
