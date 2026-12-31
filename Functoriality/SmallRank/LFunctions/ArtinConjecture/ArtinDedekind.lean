import Functoriality.SmallRank.LFunctions.ArtinConjecture.FiniteGroupAveraging
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
import Functoriality.SmallRank.LFunctions.ArtinConjecture.EulerProductHolomorphy
import Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
import Functoriality.SmallRank.LFunctions.ArtinConjecture.PermutationDeterminant
import Functoriality.SmallRank.LFunctions.ArtinConjecture.EmbeddingsAndPrimes
import Functoriality.SmallRank.LFunctions.ArtinConjecture.PermutationLFunction
import Functoriality.SmallRank.LFunctions.ArtinConjecture.GodementJacquet
import Functoriality.SmallRank.LFunctions.ArtinConjecture.TrivialityCriterion
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory
theorem frobeniusContragredientCompat₂ : FrobeniusContragredientCompat := by
  intro k _ N ρ hfin v V hN hV
  have hW := WeilDeligneTheory.weil
  have hphi := hW.phi (ptV k v)
  have hle := hW.le (ptV k v)
  have hq : GaloisComparison.qq k (ptV k v).P = Ideal.absNorm v.asIdeal := hphi.2.2.2
  have hm : (Phi k (ptV k v).P)⁻¹ ∈ WW k (ptV k v).P := inv_mem hphi.1
  have h0 : deg k (ptV k v).P 1 = 0 := ((hW.ker (ptV k v) 1 (one_mem _)).1).2 (one_mem _)
  have hmul := hW.mul (ptV k v) _ hphi.1 _ hm
  have hd : deg k (ptV k v).P (Phi k (ptV k v).P)⁻¹ = 1 := by
    have e : deg k (ptV k v).P (Phi k (ptV k v).P * (Phi k (ptV k v).P)⁻¹) = 0 := by
      rw [mul_inv_cancel]; exact h0
    have e' : deg k (ptV k v).P (Phi k (ptV k v).P) = -1 := hphi.2.1
    have hmul' : deg k (ptV k v).P (Phi k (ptV k v).P * (Phi k (ptV k v).P)⁻¹) =
      deg k (ptV k v).P (Phi k (ptV k v).P) + deg k (ptV k v).P (Phi k (ptV k v).P)⁻¹ := hmul
    omega
  have hfrob : IsFrob k (ptV k v).P (Phi k (ptV k v).P)⁻¹ := ((hW.ker (ptV k v) _ hm).2).1 hd
  have hD : Phi k (ptV k v).P ∈ Dec (ptV k v).P ⊓ CharactersWithLocalConditions.Gal k := hle.2 hphi.1
  obtain ⟨hD1, hD2⟩ := Subgroup.mem_inf.1 hD
  let φ' : CharactersWithLocalConditions.Gal k := ⟨Phi k (ptV k v).P, hD2⟩
  have hst : IntermediateField.fixingSubgroupEquiv k (φ'⁻¹ : CharactersWithLocalConditions.Gal k) ∈
      MulAction.stabilizer Gal(Qb/k) (ptV k v).P := by
    rw [MulAction.mem_stabilizer_iff, FiniteGroupAveraging.smI]
    exact inv_mem hD1
  let Φ : FrobAt Qb v :=
    { P := (ptV k v).P
      prime := (ptV k v).max.isPrime
      lies := ⟨(ptV k v).ov.symm⟩
      σ := ⟨_, hst⟩
      frob := fun z => by
        show IntermediateField.fixingSubgroupEquiv k (φ'⁻¹ : CharactersWithLocalConditions.Gal k) • z - _ ∈ _
        rw [FiniteGroupAveraging.sm, ← hq]
        exact hfrob.2 z }
  refine ⟨Φ, fun s => ?_⟩
  have := FiniteGroupAveraging.aux2 ρ hfin v Φ V hN hV hle.1 ⟨_, hphi.1⟩ φ' rfl rfl rfl
    ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
  unfold WeilDeligneRep₂.InverseLFactor₂
  rw [hq]
  exact this
end ArtinSatoTate
end
end
