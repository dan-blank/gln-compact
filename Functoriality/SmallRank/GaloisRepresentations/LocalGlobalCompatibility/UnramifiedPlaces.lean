import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TotallyRealStatement
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArtinLocalParameters
import Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.RankTwoParameters
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField Polynomial
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
namespace UnramifiedLocalGlobal
theorem satake_eq_satake_parameter {K : Fld} [NumberField K] {m : ℕ} (hm : 0 < m) (τ : AutomorphicRepresentationsGL.Cusp K (Fin m)) (P : Ideal Zb)
    (hP : P.IsMaximal) (hs : (τ.loc (ptP K inferInstance P hP).v).Sph) :
    AutomorphicTensorProduct.sat (τ.loc (ptP K inferInstance P hP).v) = SymmetricPowerDeduction.Loc.sat (AutomorphicRepresentationsGL.Cusp.par (ptP K inferInstance P hP) τ) := by
  have I := AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of LocalLanglandsCorrespondence.Top.coh
  obtain ⟨_, _, _, _, _, _, _, _, _, sp, _⟩ := I.glob K m τ (ptP K inferInstance P hP).v hm
  obtain ⟨⟨α, a, -⟩, -⟩ := sp hs
  rw [AutomorphicTensorProduct.sat_of_hecke a]
  exact ((LocalCoefficients.hecke_recUnramifiedFrobenius_of_supercuspidal LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal (ptP K inferInstance P hP) _ _ α
    (LocalCoefficients.locF_holds _ _ τ (ptP K inferInstance P hP).v).1.1 a).2.1).symm
theorem polyOf_roots (M : Multiset ℂ) : (AutomorphicRepresentationsGL.polyOf M).roots = M := by
  unfold AutomorphicRepresentationsGL.polyOf
  exact roots_multiset_prod_X_sub_C M
theorem hp_polyOf {K : Fld} [NumberField K] {m : ℕ} (τ : AutomorphicRepresentationsGL.Cusp K (Fin m)) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphyLifting.E.hp τ e P hP = AutomorphicRepresentationsGL.polyOf ((AutomorphicTensorProduct.sat (τ.loc (PolarisedDeformation.pt K P hP).v)).map
      fun α => (GaloisComparison.qq K P : ℂ) ^ ((e : ℂ) / 2) * α) := by
  unfold AutomorphyLifting.E.hp AutomorphicRepresentationsGL.polyOf
  rw [Multiset.map_map]
  rfl
end UnramifiedLocalGlobal
end AutomorphyLifting.TrivialMonodromyCompatibility
end
end
