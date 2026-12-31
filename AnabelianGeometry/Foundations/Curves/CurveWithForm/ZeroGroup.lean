import Mathlib
import AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization

noncomputable section

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def ZeroGroupDatum : ThetaVarietyData K Ω where
  M := PUnit
  Λ := ⊤
  ϑ := fun _ => 1
  c := fun _ => 1
  χ := 0
  fl := fun _ => ⊥
  red := fun _ => 0

instance subsingleton_zeroGroupDatum : Subsingleton (ZeroGroupDatum : ThetaVarietyData K Ω).M := inferInstanceAs (Subsingleton PUnit)

end PadicSections.G.ThetaVarieties
