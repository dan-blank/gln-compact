import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.InducedAction
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
namespace ProPGrothendieck.IR
open Matrix PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {F : Type} [Field F] {h : ℕ}
theorem y1_as {R : Type} [CommRing R] (y z : Fin h ⊕ Fin h → R) : mu y z = -mu z y := by
  simp only [mu, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable (o : Fin h) (ξ x : Fin h ⊕ Fin h → F) (E : Module.End F (Fin h ⊕ Fin h → F)) {N : Type} (J : N → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F)
  (D : N → (Fin h ⊕ Fin h → F) →ₗ[F] Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F) (J₂ J₃ : N → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F⟦X⟧) (Y : Fin h ⊕ Fin h → F⟦X⟧)
variable {o ξ x E J D J₂ J₃ Y}
end ProPGrothendieck.IR
