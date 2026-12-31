import ArtinConjecture.GaloisFields.TraceFormula.ColumnMove.InverseMap
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMove
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF QS

theorem colMove {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] :
    ColMoveSt (F := F) (k := k) := by
  intro G Q n r j h1 h2 h3 h4 h5 Φ a₁ a₂ h U c f
  have hmp := mpS Q (n := n) (r := r) (j := j) c
  have hemb : MeasurableEmbedding (ColumnMoveMap Q n r j _ c) := (ColumnMoveEquiv Q n r j _ c).measurableEmbedding
  rw [← hmp.integral_comp hemb (fun q => MixedIntegrand Q n r j Φ a₁ a₂ (extendByZeroColumn Q h U) q *
      (Q.D.ψ (-(∑ i, lastRow Q q.1 i * cHat Q r c i)) : ℂ) *
        f (cMat Q r c *ᵥ (firstColumn Q q.2.2.1.2 - cHat Q r c)) (firstColumn Q q.2.2.2.2 - cHat Q r c))]
  congr 1
  funext q
  beta_reduce
  exact (pointwise Q h1 h2 h3 h4 h5 Φ a₁ a₂ h U c f q).symm

end ArtinGaloisProofs.ColumnMove

theorem ArtinGalois.EllipticWhittakerLocal.xColMove_holds : ArtinGalois.EllipticWhittakerLocal.XColMove := by
  unfold ArtinGalois.EllipticWhittakerLocal.XColMove
  intro F k _ _ _ _ _
  exact ArtinGaloisProofs.ColumnMove.colMove
