import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
import ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.ConjugatePlaces

open scoped Classical Topology
open NumberField IsDedekindDomain LocalCorrespondence ArtinGalois.AutZ
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
variable {K : Type} [Field K] [NumberField K]

theorem adeleSingle_eq_update (w : RamanujanSelberg.Pl K) (y : (lf w).K) : adeleSingle₂ w y = ((0 : InfiniteAdeles₂ K), AutomorphicRepresentationsGL.upd w 0 y) := by
  refine Prod.ext rfl (AutomorphicRepresentationsGL.ext_ev fun u => ?_)
  by_cases h : u = w
  · subst h
    rw [AutomorphicRepresentationsGL.ev_update_self]
    exact RestrictedProduct.single_eq_same (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) _ _
  · rw [AutomorphicRepresentationsGL.ev_update_ne h, map_zero]
    exact RestrictedProduct.single_eq_of_ne (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) _ h

end ArtinGaloisProofs.SplitTateLocalConstantDuality
