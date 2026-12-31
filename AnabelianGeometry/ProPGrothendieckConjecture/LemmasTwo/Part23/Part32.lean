import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ArchimedeanValuation
import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Layers.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.RescaledMark
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime]
section
variable {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F) (hy : 2 < 2 * g + n)
include S hy
theorem eq_one_of_isOfFinOrder_torsionFree (d : F) (o : IsOfFinOrder d) : d = 1 := by
  by_contra k
  obtain ⟨x, xi, xc, -⟩ := CuspidalExtension.finiteOrderExponent_CZ_holds p g n F S d hy k
  obtain ⟨t, rfl⟩ := (xc d).1 (Commute.refl d)
  obtain ⟨m, m0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  rw [← map_pow] at e
  have a : m • toAdd t = 0 := congrArg toAdd (xi (e.trans (map_one x).symm))
  rw [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at a
  exact k ((congrArg x (show t = 1 from a.resolve_left m0.ne')).trans (map_one x))
end
def closedSurfaceGroupNoCusps (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : CuspidalExtension.ProPSurfaceGroup p Y.g 0 Y.Q := ⟨Y.a, Y.b, Fin.elim0, Y.pro, by simpa [CuspidalExtension.rel, rel] using Y.sf.2.1, fun D _ _ o x y z r => by
  simpa [funext_iff] using Y.sf.2.2 D o x y (by simpa [CuspidalExtension.rel, rel] using r)⟩
end ProPGrothendieck.MotivicMarkedExtensions.W
