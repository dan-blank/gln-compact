import ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.UnramifiedFactorization
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.EulerFactorizationComponents
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.TensorProductFactorisation

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem jFin_fst (w : RamanujanSelberg.Pl k) (v : InfinitePlace k) (y : GL (Fin N) (w.adicCompletion k)) (i j : Fin N) :
    ((RamanujanSelberg.finitePlaceEmbedding w y).val i j).1 v = ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 v + 0 := rfl

theorem one_fst (v : InfinitePlace k) (i j : Fin N) :
    ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 v = (1 : Matrix (Fin N) (Fin N) v.Completion) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl

theorem infiniteComponent_localInclusion (v : InfinitePlace k) (w : RamanujanSelberg.Pl k) (y : GL (Fin N) (w.adicCompletion k)) : cI v (RamanujanSelberg.finitePlaceEmbedding w y) = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [cI, Matrix.map_apply]
  rw [jFin_fst, one_fst, add_zero]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

end ArtinGaloisProofs.EulerFactorizationComponents
