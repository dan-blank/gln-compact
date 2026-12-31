import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part22
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.Normaliser
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Conclusion
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteSetOrbit
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ContinuousAutomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.DifferenceQuotients
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.MovedCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ActionNearIdentity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.PowersTendToIdentity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.OpenNormalSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MotivicMarkedExtensions.W
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem exists_not_isOfFinOrder_cyclotomicCharacter (kb : ∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → ∀ {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsAlgClosed Ω] [IsGalois F Ω], ProPGrothendieck.IsSubPadic p F → ∃ s : Ω ≃ₐ[F] Ω, ¬ IsOfFinOrder (cyclotomicCharacter Ω p s.toRingEquiv))
    (sp : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K], ProPGrothendieck.IsSubPadic p K) (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (o : p ≠ 2) : ∃ s, ¬ IsOfFinOrder (cy p K Ω s) :=
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  kb o (sp p K)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
