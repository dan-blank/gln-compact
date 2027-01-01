import Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.ExistenceStatement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.ParameterAndWeight
import AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import AutomorphicForms.GeneralLinear.NumberFields.Parts.Glue
import GaussianModel.FiniteCovers.Assembly.Purity.WeilNumbers
import GaussianModel.FiniteCovers.Assembly.Purity.Companions
import GaussianModel.FiniteCovers.Assembly.Reciprocity
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.RationalAutomorphy

open Filter RamanujanSelberg
namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

theorem weak (h : AdelicTransferComparison.AllThreeTransfers) : (∀ (K : Type) [Field K] [NumberField K] (S : Finset (Pl K)), ProductsExactOff S) ∧ AllWeakTransfers := by
  refine ⟨fun K _ _ S f g a b ha hb => ((h K).1 f g).imp fun _ hY v hv => hY v _ _ (ha v hv) (hb v hv), fun k K _ _ _ _ _ => ⟨fun f S b hb => ?_, fun f _ => ?_⟩⟩
  · refine (((h k).2 K).1 f).imp fun Y hY => ?_
    filter_upwards [hY, (S.finite_toSet.image fun w : Pl K => w.under (NumberField.RingOfIntegers k)).compl_mem_cofinite] with v p hv
    exact p b fun w hw => hb w fun q => hv ⟨w, q, hw⟩
  · exact (((h k).2 K).2 f).imp fun _ => Eventually.of_forall

end GeneralLinearForms.UnderRamanujan
