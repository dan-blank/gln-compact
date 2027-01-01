import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.DeRhamHypotheses
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.SatakeParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SatakeAutomorphismTransport
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {w w' : RamanujanSelberg.Pl F}

def lT (e : w.adicCompletion F ≃+* w'.adicCompletion F) :
    GL (Fin n) (w.adicCompletion F) →* GL (Fin n) (w'.adicCompletion F) :=
  GeneralLinearGroup.map e.toRingHom

theorem localGLMap_apply_symm (e : w.adicCompletion F ≃+* w'.adicCompletion F) (g : GL (Fin n) (w'.adicCompletion F)) :
    lT e (lT e.symm g) = g :=
  Units.ext (Matrix.ext fun _ _ => e.apply_symm_apply _)

theorem localGLMap_symm_apply (e : w.adicCompletion F ≃+* w'.adicCompletion F) (g : GL (Fin n) (w.adicCompletion F)) :
    lT e.symm (lT e g) = g :=
  Units.ext (Matrix.ext fun _ _ => e.symm_apply_apply _)

theorem localGLMap_mem_KO {e : w.adicCompletion F ≃+* w'.adicCompletion F} (he : ∀ x, Valued.v (e x) = Valued.v x)
    {g : GL (Fin n) (w.adicCompletion F)} (h : g ∈ RamanujanSelberg.KO w n) : lT e g ∈ RamanujanSelberg.KO w' n := by
  obtain ⟨k, rfl⟩ := h
  let f : w.adicCompletionIntegers F →+* w'.adicCompletionIntegers F :=
    (e.toRingHom.comp (w.adicCompletionIntegers F).subtype).codRestrict
      (w'.adicCompletionIntegers F) fun x => (he _).le.trans x.2
  exact ⟨GeneralLinearGroup.map f k, rfl⟩

variable {e : w.adicCompletion F ≃+* w'.adicCompletion F}

end ArtinGaloisProofs.SatakeAutomorphismTransport

end
