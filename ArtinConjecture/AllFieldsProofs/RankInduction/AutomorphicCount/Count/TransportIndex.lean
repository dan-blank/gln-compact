import ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TransportDefs
import ArtinConjecture.AllFieldsProofs.AdelicLevels.CongruenceIndex.PrimePowerIndex
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem congruenceIndexIsPrimePower_holds : CongruenceIndexIsPrimePower := by
  intro k _ w N p _ hp m' hm'
  exact ArtinAllFieldsProofs.CongruenceLevelIndex.congruenceSubgroup_relIndex_eq_prime_pow hp (by omega) hm'

end ArtinAllFieldsProofs.EligibleFormCount.Count
