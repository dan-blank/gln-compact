import ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.GeneralLinearCountLemmas
import Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CuspidalSpaceEquality

theorem cuspEq {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (hn : 0 < n) (P Q : AutomorphicRepresentationsGL.Cusp k (Fin n)) (uP : P.Unitary)
    (uQ : Q.Unitary) (T : Finset (AutomorphicTensorProduct.Pl k)) (h : ∀ w ∉ T, AutomorphicTensorProduct.sat (P.loc w) = AutomorphicTensorProduct.sat (Q.loc w)) : P = Q := by
  have e : ({AutomorphicTensorProduct.cf P hn} : AutomorphicTensorProduct.Isob k) = {AutomorphicTensorProduct.cf Q hn} := by
    refine BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k _ _ ?_ ?_ ?_
    · intro a m
      rw [Multiset.mem_singleton.1 m]; exact uP
    · intro a m
      rw [Multiset.mem_singleton.1 m]; exact uQ
    · refine Filter.eventually_cofinite.2 (T.finite_toSet.subset fun w hw => ?_)
      by_contra hT
      apply hw
      simpa [AutomorphicTensorProduct.satI] using h w hT
  have e2 : AutomorphicTensorProduct.cf P hn = AutomorphicTensorProduct.cf Q hn := Multiset.singleton_inj.1 e
  unfold AutomorphicTensorProduct.cf at e2
  simpa using congrArg Subtype.val e2

end ArtinGaloisProofs.CuspidalSpaceEquality
