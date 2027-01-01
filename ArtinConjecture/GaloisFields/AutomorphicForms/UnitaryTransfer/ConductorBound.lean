import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryTransfer.Stabiliser
import Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.CuspidalIsomorphismTransfer

theorem satake_conj_place_eq_map_inv {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} (hn : 0 < n) {Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)}
    (hu : Pi.Unitary) (hc : UnitaryBaseChange.IsConjugateSelfDual₂ Pi) (v : AutomorphicTensorProduct.Pl k) (hs : (Pi.loc v).Sph) (hs' : (Pi.loc (AutomorphicTensorProduct.cv v)).Sph) :
    AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.cv v)) = (AutomorphicTensorProduct.sat (Pi.loc v)).map (·⁻¹) := by
  have h1 := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds Pi hn hu (IsCMField.complexConj k).toRingEquiv v hs).2
  have h2 := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds Pi hn hu (AutomorphicTensorProduct.cv v) hs').2
  have hc' : Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual := hc
  rw [hc'] at h1
  have h3 : AutomorphicTensorProduct.sat (Pi.dual.loc (AutomorphicTensorProduct.cv v)) = AutomorphicTensorProduct.sat (Pi.loc v) := h1
  rw [h3] at h2
  rw [h2, Multiset.map_map]
  simp

theorem eventually_satake_conj_place_inv {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} (hn : 0 < n) {Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)}
    (hu : Pi.Unitary) (hc : UnitaryBaseChange.IsConjugateSelfDual₂ Pi) {φ : RamanujanSelberg.G k n → ℂ}
    (hsat : ∀ v : RamanujanSelberg.Pl k, (Pi.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (Pi.loc v))) (Bad : Finset (RamanujanSelberg.Pl k))
    (hgood : ∀ v ∉ Bad, (Pi.loc v).Sph) :
    ∀ᶠ v in Filter.cofinite, ∃ a, RamanujanSelberg.Sat v φ a ∧ ∀ v', UnitaryTraceFormula.IsConjugatePlace v v' → RamanujanSelberg.Sat v' φ (a.map (·⁻¹)) := by
  have hfin : {v : RamanujanSelberg.Pl k | ¬ (v ∉ Bad ∧ AutomorphyLiftingStatement.conjPlace k v ∉ Bad)}.Finite := by
    refine (Bad ∪ Bad.image (AutomorphyLiftingStatement.conjPlace k)).finite_toSet.subset fun v hv => ?_
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hv
    rcases hv with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, AutomorphyLiftingStatement.cPl_cPl v⟩)
  filter_upwards [Filter.eventually_cofinite.2 hfin] with v hv
  refine ⟨AutomorphicTensorProduct.sat (Pi.loc v), hsat v (hgood v hv.1), fun v' hv' => ?_⟩
  have e : v' = AutomorphicTensorProduct.cv v := ArtinGaloisProofs.g1true.conjPl_eq hv'
  have hs' : (Pi.loc (AutomorphicTensorProduct.cv v)).Sph := by rw [← UnitarySimilitudeShimura.HeckePolynomialTransfer.cPl_eq]; exact hgood _ hv.2
  rw [e, ← satake_conj_place_eq_map_inv hn hu hc v (hgood v hv.1) hs']
  exact hsat _ hs'
end ArtinGaloisProofs.CuspidalIsomorphismTransfer
