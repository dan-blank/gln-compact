import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GraphOfGroups
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.RightTranslationExtension

noncomputable section
namespace ProPGrothendieck.SO.W
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SO.U ProPGrothendieck.SO.M
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {B O : Type} [Group B] [Group O] [TopologicalSpace O] (ι : O →* B)
def locallyConstantAlongOrbits {X Z : Type} [MulAction B X] (φ : X → Z) : Prop := ∀ x, IsLocallyConstant fun u => φ (ι u • x)
variable (p) in
def wT {V X : Type} [MulAction B V] [MulAction B X] (o t : X →[B] V) : Prop := Nonempty V ∧ (∃ s : Set V, s.Finite ∧ ∀ x, ∃ u, ∃ y ∈ s, x = ι u • y) ∧ (∃ s : Set X, s.Finite ∧ ∀ x, ∃ u, ∃ y ∈ s, x = ι u • y) ∧
  (∀ f : V → ZMod p, locallyConstantAlongOrbits ι f → f ∘ t = f ∘ o → ∀ v w, f v = f w) ∧ ∀ h : X → ZMod p, locallyConstantAlongOrbits ι h → ∃ f : V → ZMod p, locallyConstantAlongOrbits ι f ∧ f ∘ t - f ∘ o = h
variable {ι} {V X U : Type} [MulAction B V] [MulAction B X] {o t : X →[B] V} (T : wT p ι o t) [Group U] [TopologicalSpace U] [IsTopologicalGroup U] {i : O →* U} {j : U →* B} (e : ∀ u, j (i u) = ι u) (oi : IsOpenMap i)
  (nm : ∀ w, ∃ c : O → O, Continuous c ∧ ∀ u, w * i u = i (c u) * w)
include T e oi nm
end ProPGrothendieck.SO.W
