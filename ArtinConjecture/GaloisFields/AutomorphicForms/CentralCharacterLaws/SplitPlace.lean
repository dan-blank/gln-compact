import ArtinConjecture.GaloisFields.Statements.ThetaSystems.CentralCharacterLocalLaws
import ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PeriodMatrixCoefficient
import ArtinConjecture.GaloisFields.AutomorphicForms.EllipticConjugatePlace.RightTranslates
import ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.LocalComponentVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitCentralCharacter
theorem finiteUnitIdele_val {k : DworkFamily.St.Fld} [NumberField k] (w : RamanujanSelberg.Pl k) (x : (w.adicCompletion k)ˣ) :
    @HAdd.hAdd (RamanujanSelberg.Ad k) (RamanujanSelberg.Ad k) (RamanujanSelberg.Ad k) _ 1 ((0 : InfiniteAdeleRing k),
      (RestrictedProduct.single (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w ((x : w.adicCompletion k) - 1) :
        FiniteAdeleRing (𝓞 k) k)) =
    (((1 : InfiniteAdeleRing k), (RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w
      (x : w.adicCompletion k) : FiniteAdeleRing (𝓞 k) k)) : RamanujanSelberg.Ad k) := by
  refine Prod.ext ?_ ?_
  · show (1 : InfiniteAdeleRing k) + 0 = 1
    exact add_zero _
  · apply RestrictedProduct.ext
    intro v
    show (1 : v.adicCompletion k) + RestrictedProduct.single (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w
      ((x : w.adicCompletion k) - 1) v = RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w
      (x : w.adicCompletion k) v
    by_cases hv : v = w
    · subst hv
      simp
    · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hv, RestrictedProduct.single_eq_of_ne _ _ hv]

theorem jFin_scalar₂ {k : DworkFamily.St.Fld} [NumberField k] (w : RamanujanSelberg.Pl k) (n : ℕ) (x : (w.adicCompletion k)ˣ) :
    RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal n x : GL (Fin n) (w.adicCompletion k)) = (RamanujanSelberg.blockScalarDiagonal n (ArtinGalois.AutomorphicHeckeAnalysis.Cen2.finitePlaceIdele w x) : RamanujanSelberg.G k n) := by
  apply Units.ext
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp only [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, ArtinGalois.AutomorphicHeckeAnalysis.Cen2.finitePlaceIdele, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.map_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq]
    simp only [i.2, if_true]
    exact finiteUnitIdele_val w x
  · simp [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem scalarGL_comm₂ {A : Type} [CommRing A] (n : ℕ) (z : Aˣ) (g : GL (Fin n) A) :
    (RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) A) * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  have hd : (RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) A).val = Matrix.diagonal fun _ => (z : A) := by
    show Matrix.diagonal _ = _
    congr 1
    funext a
    rw [if_pos a.2]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hd]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

end ArtinGaloisProofs.SplitCentralCharacter
