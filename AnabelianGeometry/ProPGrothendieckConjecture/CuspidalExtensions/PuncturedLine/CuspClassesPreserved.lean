import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.CurveOverClosedSubgroup

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
theorem mc_normal (F k : Type) [Field F] [Field k] [Algebra F k] [Normal F k] : Normal F⟮(RatFunc.X : RatFunc k)⟯ (RatFunc k) := by
  let L := F⟮(RatFunc.X : RatFunc k)⟯
  have h : ∀ x ∈ Set.range (algebraMap k (RatFunc k)), IsIntegral L x ∧ ((minpoly L x).map (algebraMap L (RatFunc k))).Splits := by
    rintro _ ⟨c, rfl⟩
    have hc := (Normal.isIntegral (F := F) inferInstance c).algebraMap (B := RatFunc k)
    refine ⟨hc.tower_top, hc.minpoly_splits_tower_top ?_⟩
    rw [minpoly.algebraMap_eq (algebraMap k _).injective, IsScalarTower.algebraMap_eq F k (RatFunc k), ← Polynomial.map_map]
    exact (Normal.splits inferInstance c).map _
  have t := mc_gen (IntermediateField.adjoin L (Set.range (algebraMap k (RatFunc k)))).toSubfield
    (IntermediateField.algebraMap_mem _ (⟨_, IntermediateField.mem_adjoin_simple_self F _⟩ : L)) fun c => IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
  refine normal_iff.2 fun z => ⟨?_, IntermediateField.splits_of_mem_adjoin _ _ h (t z)⟩
  have := IntermediateField.isAlgebraic_adjoin fun x hx => (h x hx).1
  exact IntermediateField.isIntegral_iff.1 (Algebra.IsIntegral.isIntegral (⟨z, t z⟩ : IntermediateField.adjoin L _))
end ProPGrothendieck.CuspidalExtension
