import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.IsobaricEigenvalues
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Main
import Functoriality.SmallRank.AutomorphicForms.InductionCuspidality.TensorReducibility
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb isobaricInfinitesimalCharacter ipI)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.hv hiding tI tw_stab hasFrobenius_of_weakBaseChange isobaricInner_tower_eq_relIndex_mul frobeniusEigenvalues_isobaric_sum dec frobeniusEigenvalues_isobaric_singleton hasFrobenius_of_isAttachedIntegerExponent frobeniusEigenvalues_eq_sum_of_eq_map attached_of_twist harrisField_normal_over_quadratic rel_c tr_W isUnitaryConjSelfDual_of_twist_conjHecke comm_cc regularAlgebraic_of_infChar_int_nodup
open HalfExponentBaseChange (sq tF sq_ne sq_add sq_two sq_pow isAttachedHalfExponent_iff)
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n : ℕ} {L M : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w : Fin c → ℤ} {Φ : Set (Ideal Zb)}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {B : Cusp L (Fin (n * c))} {ρ : Rep n (Ol l)}

theorem regularAlgebraic_of_inf_eq_map_nodup {K : Fld} [NumberField K] (π : Cusp K (Fin n)) (hc : ∀ τ, Multiset.card (π.inf τ) = n)
    (h : ∀ τ, ∃ T : Multiset ℤ, T.Nodup ∧ π.inf τ = T.map fun z : ℤ => (z : ℂ) - ((n : ℂ) - 1) / 2) : π.IsRegularAlgebraic := by
  choose T nd eT using h
  have cT : ∀ τ, (T τ).card = n := fun τ => by rw [← hc τ, eT, Multiset.card_map]
  let l := fun τ => (T τ).sort (· ≤ ·)
  have ll : ∀ τ, (l τ).length = n := fun τ => by simp [l, cT]
  let z : (K →+* ℂ) → Fin n → ℤ := fun τ i => (l τ).get (Fin.cast (ll τ).symm i)
  have sm : ∀ τ, StrictMono (z τ) := fun τ => by
    have : (l τ).Pairwise (· < ·) := by
      have p := Multiset.pairwise_sort (T τ) (· ≤ ·)
      have d : (l τ).Nodup := by
        have := Multiset.coe_nodup.1 (by rw [Multiset.sort_eq]; exact nd τ : ((l τ : List ℤ) : Multiset ℤ).Nodup)
        exact this
      exact (p.and d).imp fun ⟨a, b⟩ => lt_of_le_of_ne a b
    intro a b hab
    exact (List.pairwise_iff_get.1 this) _ _ (by simpa using hab)
  refine ⟨fun τ i => -z τ i + i, fun τ => ⟨?_, ?_⟩⟩
  · intro i j hij
    have := UnitaryTraceFormula.TwistInfinitesimalCharacter.strict_gap (z τ) (sm τ) ((j : ℕ) - i) i j (by have : (i : ℕ) ≤ j := hij; omega)
    have h2 : (i : ℕ) ≤ j := hij
    simp only
    push_cast [h2] at this
    linarith
  · have : T τ = Finset.univ.val.map (z τ) := by
      rw [Fin.univ_val_map]
      conv_lhs => rw [← Multiset.sort_eq (T τ) (· ≤ ·)]
      congr 1
      refine List.ext_get ?_ fun i h1 h2 => ?_
      · simpa [l] using cT τ
      · simp only [z, l, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
    rw [eT, this, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [AutomorphicRepresentationsGL.rhoB, Function.comp_def]
    push_cast
    ring

end AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
end
end
