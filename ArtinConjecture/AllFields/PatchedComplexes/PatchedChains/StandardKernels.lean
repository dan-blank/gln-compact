import ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.SelmerDeterminant
import ArtinConjecture.AllFields.Complexes.ZetaOperator.KatzMeasure.Hypotheses
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa Filter ArtinAllFields.CyclicPatchedModules Fld.Lev
open ArtinAllFields.Cx (IsClassFn part princ unif IsSUnit)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {W Γ Δ : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (κ : KroneckerClassFamily E W)

theorem real_katz_zeta (s : κ.Std) (h : S.Ample) : Associated ((real κ).katz S) (mapCoeff S.LevelClassGroup (padicIntHom p (OO W)) S.zeta) :=
  Zeta.ZetaKatzMeasure.katz_zeta S Zeta.ZetaKatzMeasure.inputs s

end ArtinAllFields.Pat
