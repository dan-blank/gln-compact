import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke incl)
open AutomorphicTensorProduct (twI)
open CMBaseChange (IsTemperedAlmostEverywhere₃ Tp)
noncomputable section
namespace TotallyRealModularity.WeierstrassTwists

theorem fix_gal {y : Qb} {g : G} (h : g y = y) : g ∈ Gal (IntermediateField.adjoin ℚ {y}) := by
  have hs : g ∈ MulAction.stabilizer G y := h
  have : Subgroup.zpowers g ≤ Gal (IntermediateField.adjoin ℚ {y}) := by
    rw [Gal, ← IntermediateField.le_iff_le, IntermediateField.adjoin_simple_le_iff,
      IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
    exact (Subgroup.zpow_mem _ hs k : g ^ k ∈ MulAction.stabilizer G y)
  exact this (Subgroup.mem_zpowers g)

end TotallyRealModularity.WeierstrassTwists
