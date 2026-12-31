import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCover
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.TowerOfQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.CurveToSolutionSubfield

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem finiteDimensional_adjoin_range_algHom {F K B C : Type} [Field F] [Field K] [Field B] [Field C] [Algebra F K] [FiniteDimensional F K] [Algebra F B]
    [Algebra F C] [Algebra B C] [IsScalarTower F B C] (f : K →ₐ[F] C) : FiniteDimensional B (adjoin B (Set.range f)) := by
  let v := Module.finBasis F K
  have h : adjoin B (Set.range f) = adjoin B (Set.range fun i => f (v i)) := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
    rintro _ ⟨x, rfl⟩
    rw [← v.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply F B C]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩)
  rw [h]
  refine finiteDimensional_adjoin ?_
  rintro _ ⟨i, rfl⟩
  exact ((Algebra.IsIntegral.isIntegral (R := F) (v i)).map f).tower_top

end ProPGrothendieck
