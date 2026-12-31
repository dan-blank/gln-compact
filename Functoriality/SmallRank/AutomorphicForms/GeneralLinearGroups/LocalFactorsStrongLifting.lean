import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.RankinSelberg
import Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory SymmetricPowerDeduction.Loc Lc CharactersWithLocalConditions AutomorphyLiftingStatement
open Red (th good_dual₂)
theorem gk' (W : WeilGroupTheorems) (H : LocalLanglandsExistsPerField) : GK := fun x n ρ ρ' h e => by
  obtain ⟨r, R⟩ := H x
  obtain ⟨σ, g, d⟩ := Red.exists_dual h
  exact Red.dual_iso (Red.dual_iso d (R.inj _ (th ρ) _ (good_reidx _ (good_dual₂ h)) g
    ((Ld.r_th R W h).trans (R.dual _ _ _ h g d).symm))) e
end AutomorphicRepresentationsGL
