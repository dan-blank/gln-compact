import ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
import ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.CompactnessAndTorus
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading
open ArtinGalois.AW

instance grpBorelA (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩

theorem haar_exists (n : ℕ) (sp : Prop) : ∃ μ : Measure (grp n sp), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant := by
  haveI : CompactSpace (grp n sp) := ArtinGaloisProofs.A6Grp.cpt n sp
  refine ⟨Measure.haarMeasure ⊤, ⟨?_⟩, inferInstance⟩
  have := Measure.haarMeasure_self (G := grp n sp) (K₀ := ⊤)
  simpa using this

end ArtinGaloisProofs.CompactGroupHaarGrading
