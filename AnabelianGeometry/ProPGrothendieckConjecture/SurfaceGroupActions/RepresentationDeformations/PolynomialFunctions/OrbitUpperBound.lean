import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.CompositionDegree
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.PGroupDifferences

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace B
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem iteratedDifference_comp_monoidHom {Q F A : Type} [Group Q] [Group F] [AddCommGroup A] (π : Q →* F) (l : List Q) (f : F → A) : IteratedDifference₂ l (f ∘ π) = IteratedDifference₂ (l.map π) f ∘ π := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp [IteratedDifference₂, ih]
end ProPGrothendieck.SurfaceGroupOuterActions.C
