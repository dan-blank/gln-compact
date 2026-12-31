import Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicExtensionCharacter
import Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem isSplitCompletionIso_unique {f : k →+* k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e e' : (ptV k v).K ≃+* (ptV k' w).K}
    (he : IsSplitCompletionIso f v w e) (he' : IsSplitCompletionIso f v w e') : e = e' :=
  RingEquiv.ext fun x => RingHom.congr_fun (WeilDeligneTheory.F.Ex.uniq he he') x
theorem isSplitCompletionIso_comp {f : k →+* k'} {g : k' →+* k''} {u : AutomorphicTensorProduct.Pl k} {v : AutomorphicTensorProduct.Pl k'} {w : AutomorphicTensorProduct.Pl k''}
    {e : (ptV k u).K ≃+* (ptV k' v).K} {e' : (ptV k' v).K ≃+* (ptV k'' w).K} (he : IsSplitCompletionIso f u v e) (he' : IsSplitCompletionIso g v w e') :
    IsSplitCompletionIso (g.comp f) u w (e.trans e') := WeilDeligneTheory.F.Ex.comp he' he
variable {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
end BaseChangeAndInduction
