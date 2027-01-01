import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedQuotientStatement
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ResidueFieldAction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints

noncomputable section
namespace ProPGrothendieck.DiscVertices
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveFamilyReduction
open scoped Pointwise
section
open Polynomial IsLocalRing
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
theorem residue_eq_zero_iff_valuation_lt_one₅ (z : V) : residue V z = 0 ↔ V.valuation z < 1 := by rw [residue_eq_zero_iff, V.valuation_lt_one_iff]
theorem isAlgClosed_residueField_valuationSubring₂ [IsAlgClosed Ω] : IsAlgClosed (ResidueField V) := IsAlgClosed.of_exists_root _ fun q m i => by
  obtain ⟨P, e, d, mo⟩ := lifts_and_degree_eq_and_monic (f := residue V) (map_surjective _ residue_surjective q) m
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective Ω (R := V) Subtype.val_injective P (d ▸ (degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := Ω)).1 ⟨P, mo, hx⟩
  rw [aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective V Ω)] at hx
  exact ⟨residue V y, by rw [← e, eval_map, eval₂_at_apply]; exact (congrArg _ hx).trans (map_zero _)⟩
end
end ProPGrothendieck.DiscVertices
