import Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
import Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.AllPlaces
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison
import Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.CasimirPositivity
section
namespace AutomorphicTensorProduct
theorem maassBC' (h : BaseChangeAndInduction.MaassBC) : MaassBC' := fun π e u₁ u₂ Q a b c => by
  obtain ⟨k, _, _, π', h1, h2, h3, h4, h5⟩ := h π e u₁ u₂ Q a b c
  refine ⟨k, inferInstance, inferInstance, π', h1, h2, h3, h4, fun v m => ?_⟩
  obtain ⟨w, e⟩ := exists_placeUnder_eq (k := MaassForm.RatAsTotallyRealField.K) (k' := k) bot_le v
  have s := (h5 v m).2 w e
  have e' : und (k := MaassForm.RatAsTotallyRealField.K) bot_le (cv w) = v := by
    rw [← e]
    refine (below_comp _ _ _).symm.trans (below_ext (RingHom.ext fun x => ?_) w)
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 x.2
    have : x = (q : MaassForm.RatAsTotallyRealField.K) := Subtype.ext (by rw [← hq]; simp)
    rw [this]; simp
  exact ⟨w, s.1, s.2.1, fun α h => ⟨s.2.2 α h, ((h5 v m).2 _ e').2.2 α h⟩⟩
variable (C : Core) (O : TensorProductIngredients)
include C O
theorem w2' : W2 := w2 C.gl C.tt O.te O.hilbertNinetyTame₂ O.cs O.tens O.g2 O.rk (sameType_of C.gl) (archimedean_jpss_data_exists_arch_factor_unique C.gl)
theorem hilbertNinetyBaseFields_holds : HilbertNinetyBaseFields := hilbertNinetyBaseFields_of_principalSeries C.gl O.bct O.term O.keep O.dw (wildClassAuxiliaryPair_holds C.gl O.gb O.te (w2' C O) O.tens O.ct O.b7u
  (TensorLocalData.exactOf C.gl segment_irreducible_product_holds (segment_global_statement_of_inputs C.gl)) (sameType_of C.gl) (archimedean_jpss_data_exists_arch_factor_unique C.gl)) O.hilbertNinetyPrincipalSeries₂
theorem tensorMaassType_holds : TensorMaassType := tensorMaassType_of_inputs C.gl (w2' C O) (hilbertNinetyBaseFields_holds C O) O.tens O.b7 O.b70 (TensorLocalData.exactOf C.gl segment_irreducible_product_holds (segment_global_statement_of_inputs C.gl))
  (TensorLocalData.sphOf C.gl segment_first_statement_holds segment_pole_count_holds segment_irreducible_product_holds (segment_global_statement_of_inputs C.gl)) (archb C.gl)
theorem head' : Head :=
  have p := pow (tensorMaassType_holds C O) (tempered_places C.gl O.fl) C.gl O.fl
  have r := ramanujan_over_base_field p C.gl
  e8 (maass_ramanujan_selberg (maassBC' C.mb) r (O.sel (w2' C O) (hilbertNinetyBaseFields_holds C O) p r))
end AutomorphicTensorProduct
end
