import ArtinConjecture.GaloisFields.TraceFormula.NonsplitJointConvergence.IntegrableOfProper
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertOrbitalJointIntegrability
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

variable {n r j : ℕ}

theorem ul_entry_upper_left (P : Matrix (Fin r) (Fin r) Q.x.K) (b c : Fin n) (hb : b.val < r) (hc : c.val < r) :
    Q.ul n P b c = P ⟨b.val, hb⟩ ⟨c.val, hc⟩ := by
  simp only [QL.ul, Matrix.of_apply]; rw [dif_pos ⟨hb, hc⟩]

end ArtinGaloisProofs.InertOrbitalJointIntegrability
