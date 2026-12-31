import ArtinConjecture.GaloisFields.AutomorphicForms.SystemExistence.ProductOverPlaces
import ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.LocalComponent
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k]

theorem cpt_jFin_ne {N : ℕ} {w w' : RamanujanSelberg.Pl k} (h : w' ≠ w) (x : GL (Fin N) (w.adicCompletion k)) :
    cpt w' (RamanujanSelberg.finitePlaceEmbedding w x) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show ((RamanujanSelberg.finitePlaceEmbedding w x).val i j).2 w' = (1 : Matrix (Fin N) (Fin N) (w'.adicCompletion k)) i j
  rw [ArtinGaloisProofs.GenericLocalComponent.jFin_val]
  have : (ArtinGalois.F3G.localToAdeleAddHom w (x.val i j - (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) i j)).2 w' = 0 := by
    change (RestrictedProduct.single (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w _) w' = 0
    exact RestrictedProduct.single_eq_of_ne _ _ h
  have e : ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j +
      ArtinGalois.F3G.localToAdeleAddHom w (x.val i j - (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) i j)).2 w' =
      ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 w' +
        (ArtinGalois.F3G.localToAdeleAddHom w (x.val i j - (1 : Matrix (Fin N) (Fin N) (w.adicCompletion k)) i j)).2 w' := rfl
  rw [e, this, add_zero]
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; rfl
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]; rfl

end ArtinGaloisProofs.TestSystemExistence
