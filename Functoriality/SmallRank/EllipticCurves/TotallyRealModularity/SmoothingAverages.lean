import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.IntegrationByParts
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Computation
import Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
import Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Functoriality.SmallRank.RealGroups.JacquetIntegrals.WeightedSeminorms
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CasimirOperator
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.CuspFormTransport
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.ClassicalMaassForms
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Functoriality.SmallRank.NumberFields.Towers.CMFields
section
open scoped Classical
open CharactersWithLocalConditions NumberField Filter
open AutomorphicRepresentationsGL (Cusp UC pz antiholomorphicExponents)
noncomputable section
namespace TotallyRealModularity.WeierstrassTwists

theorem inf_A {k : Fld} [NumberField k] [IsCMField k] (A : AutomorphicTensorProduct.Isob k) (hC : ∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)})
    (τ : k →+* ℂ) : (A.bind fun c => c.f.inf τ) = {1 / 2, -1 / 2} := by
  have hc : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  have hr : ¬ (InfinitePlace.mk τ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hc
  have h := hC ⟨_, hc⟩
  rw [TotallyRealFunctoriality.coI] at h
  by_cases he : τ = (InfinitePlace.mk τ).embedding
  · have e : ∀ c : AutomorphicTensorProduct.CF k, c.f.inf τ = pz (c.f.parC ⟨_, hc⟩) := fun c => by
      rw [Cusp.inf, dif_neg hr, if_pos he]
    simp only [e, pz]
    rw [← Multiset.map_bind, h]
    norm_num
  · have e : ∀ c : AutomorphicTensorProduct.CF k, c.f.inf τ = antiholomorphicExponents (c.f.parC ⟨_, hc⟩) := fun c => by
      rw [Cusp.inf, dif_neg hr, if_neg he]
    simp only [e, antiholomorphicExponents]
    rw [← Multiset.map_bind, h]
    norm_num
    exact Multiset.pair_comm _ _

end TotallyRealModularity.WeierstrassTwists
end
end
