import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Conjugates
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.DescentStepTower
open PolarisedDeformation
set_option linter.unusedSectionVars false
variable {n : ℕ}

theorem regularAlgebraic_of_baseChange₃ (hUp : PolarisedDeformation.K.Up) {K K' : Fld} [NumberField K] [NumberField K'] (fa : Fd K) (tw : FieldTower₃ K K')
    {π' : Cusp K' (Fin n)} {a : Cusp K (Fin n)} (ua : a.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf a π') (ra : π'.IsRegularAlgebraic) :
    a.IsRegularAlgebraic := by
  have U := hUp n K K' a π' fa tw ua u' bc
  obtain ⟨wt', hw'⟩ := ra
  refine ⟨fun τ => wt' (rsC K' (Classical.choose (AutomorphicRepresentationsGL.exists_ext K τ))), fun τ => ⟨(hw' _).1, ?_⟩⟩
  have hφ := Classical.choose_spec (AutomorphicRepresentationsGL.exists_ext K τ)
  exact (congrArg a.inf hφ.symm).trans ((U.2.2.1 _).symm.trans (hw' _).2)

theorem wt_of (hUp : PolarisedDeformation.K.Up) {K K' : Fld} [NumberField K] [NumberField K'] (fa : Fd K) (tw : FieldTower₃ K K')
    {π' : Cusp K' (Fin n)} {a : Cusp K (Fin n)} (ua : a.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf a π') :
    π'.Wt 0 → a.Wt 0 := fun w0 => by
  have U := hUp n K K' a π' fa tw ua u' bc
  exact (PolarisedDeformation.kb.weight_zero_iff_arith_progression_one a).2 ((U.2.2.2.2.2.1 1).2 ((PolarisedDeformation.kb.weight_zero_iff_arith_progression_one π').1 w0))

end AutomorphyLifting.DescentStepTower
