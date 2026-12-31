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
def IsUnitaryIsobaricRestriction (h : k ≤ k') (S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k) (S' : TotallyRealAndCMFunctoriality.FormalIsobaricSum k') : Prop := TotallyRealAndCMFunctoriality.Unitary S' ∧
  (∀ t (Q : Ideal Zb), Q.IsMaximal → ∀ g ∈ Gal k', TransportedLocalInvariant (TotallyRealAndCMFunctoriality.isobaricLocalParameters S').fin t Q g = TransportedLocalInvariant (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).fin t Q g) ∧
  ∀ (v : RP k) (w : CP k'), w.1.comap (incl h) = v.1 → (TotallyRealAndCMFunctoriality.isobaricLocalParameters S').co w = restrictRealParameterToComplex ((TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re v)
lemma IsUnitaryIsobaricRestriction.add {h : k ≤ k'} {A B A' B'} (a : IsUnitaryIsobaricRestriction h A A') (b : IsUnitaryIsobaricRestriction h B B') : IsUnitaryIsobaricRestriction h (A + B) (A' + B') := by
  refine ⟨fun p hp => (Multiset.mem_add.1 hp).elim (a.1 p) (b.1 p), fun t Q hQ g hg => ?_, fun v w o => ?_⟩
  · have e : ∀ {k : Fld} [NumberField k] (A B : TotallyRealAndCMFunctoriality.FormalIsobaricSum k),
        (TotallyRealAndCMFunctoriality.isobaricLocalParameters (A + B)).fin = (TotallyRealAndCMFunctoriality.isobaricLocalParameters A).fin + (TotallyRealAndCMFunctoriality.isobaricLocalParameters B).fin := fun A B => funext fun _ => Multiset.add_bind ..
    rw [e, e, Tg_add_fam, Tg_add_fam, a.2.1 t Q hQ g hg, b.2.1 t Q hQ g hg]
  · refine (Multiset.add_bind ..).trans ((congrArg₂ (· + ·) (a.2.2 v w o) (b.2.2 v w o)).trans ?_)
    exact (Multiset.add_bind ..).symm.trans (congrArg restrictRealParameterToComplex (Multiset.add_bind ..).symm)
lemma Tg_finset_sum {I : Type} (s : Finset I) (φ : I → Fam k) (t Q g) : TransportedLocalInvariant (∑ i ∈ s, φ i) t Q g = ∑ i ∈ s, TransportedLocalInvariant (φ i) t Q g := by
  induction s using Finset.induction_on with
  | empty => unfold TransportedLocalInvariant; split_ifs <;> simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Tg_add_fam, ih]
end AutomorphicRepresentationsGL.CM
