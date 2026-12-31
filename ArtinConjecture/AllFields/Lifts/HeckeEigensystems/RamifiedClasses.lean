import ArtinConjecture.AllFields.Lifts.WordAlgebra.Defs
import ArtinConjecture.AllFields.Lifts.WordAlgebra.Algebra
import ArtinConjecture.AllFields.Assembly.AnnihilationWithParameters
import ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
import ArtinConjecture.AllFields.Lifts.Patterns.LiftDefs
import ArtinConjecture.AllFields.Lifts.Deformations.Defs
import ArtinConjecture.AllFields.EisensteinDivisor.Statement
import ArtinConjecture.AllFields.BaseChange.Towers.Euler
import ArtinConjecture.AllFields.Assembly.OrdinaryHomologyTameLevel
import ArtinConjecture.AllFields.Lifts.TwistRings.IwasawaSubstitution
import ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
import ArtinConjecture.AllFields.Lifts.LiftingRing.Restriction.Retractions
import ArtinConjecture.AllFields.Lifts.LiftingRing.TorusMap
import ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Stalk
import ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.GaloisLifts.FlatEigensystems.RamifiedClasses
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules Gal
open LiftingRing (𝒴 pt)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S₁ S : F.Lev} {n : ℕ} {O Γ B D K κ : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] [IsCNL B] [Field K] {Pa : Patched E O} {b : LiftingRing.Base F}
  [CommRing D] [IsCNL D] [Field κ] [CharP κ p] [IsAlgClosed κ]

open BaseChange₃.UnitsAndCharacters EnlargementTwists.Aux in
theorem loc_tors {v : F.Prime} {g} (t : g ∈ Tors v) : IsOfFinOrder (S.loc v.place g) := by
  have : IsOfFinOrder (S.incl v _) := (S.incl v).toMonoidHom.isOfFinOrder (LiftingRing.LiftRestriction.tors_lc t)
  rwa [← Ov.loc_eq] at this

end ArtinAllFields.GaloisLifts.FlatEigensystems.RamifiedClasses
