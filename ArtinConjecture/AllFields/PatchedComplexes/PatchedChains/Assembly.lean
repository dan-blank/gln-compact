import ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.KatzExtension
import ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPoints
import ArtinConjecture.AllFields.SphereSpectrum.Join
import ArtinConjecture.AllFields.BaseChange.Main.Assembly
import ArtinConjecture.AllFields.EisensteinDivisor.Main
import ArtinConjecture.AllFields.EisensteinDivisor.AllTwists
namespace ArtinAllFields.CyclicPatchedModules.Patched.Imports
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {O : Type} [CommRing O] [IsCoef p O] {Pa : Patched E O} (H : Pa.Imports) (tow : SphereSpectrum.HasTowers Pa)
  (tr : p ≠ 2 → ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharP κ p], Tr.TraceCongruence p κ)
include H tow tr

theorem isReal : IsReal Pa Pa.toEnds.theory :=
  have P := Sd.partI H
  ⟨H, P.gives, P.theory, P.theory.partII (tow.congruence H P.gives P P.theory tr)⟩

end ArtinAllFields.CyclicPatchedModules.Patched.Imports
