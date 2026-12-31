import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.VertexCochainGluing
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.UniversalProperty

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.SO.M ProPGrothendieck.SO.C Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Classical
section
variable {F X A : Type} [Group F] [MulAction F X] [Group A]
def ovT : CentralCocycle F X A := ⟨1, by simp, by simp, by simp, by simp⟩
def ovZ (D : Subgroup F) (u : F → X → A) : Prop := ∀ g ∈ D, ∀ h ∈ D, ∀ x, u (g * h) x = u g x * u h (g⁻¹ • x)
theorem isCochainWithBoundary_ovT_iff_ovZ {D : Subgroup F} {u : F → X → A} : isCochainWithBoundary ovT D u ↔ ovZ D u := by simp [isCochainWithBoundary, ovZ, ovT]
variable {W D : Subgroup F} [W.Normal]
theorem smul_quotient_eq_mul (g : F) (x : F ⧸ W) : g • x = g * x := x.inductionOn' fun _ => rfl
variable [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace A] (o : IsOpen (W : Set F))
include o
end
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} {W : Subgroup Y.Q} [W.Normal] {y g} (gd : G.Good p y g) (o : IsOpen (W : Set Y.Q))
include gd o
end ProPGrothendieck.SO.FiniteOrbits₃
