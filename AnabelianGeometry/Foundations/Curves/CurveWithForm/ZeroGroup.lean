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

def TrivialPlace : Sp Ω where
  w := ⊤
  ρ := (⊤ : ValuationSubring Ω).subtype
  loc := ⟨fun a ha => IsUnit.of_mul_eq_one ⟨(a : Ω)⁻¹, ValuationSubring.mem_top _⟩
    (Subtype.ext (by
      change (a : Ω) * (a : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ ha.ne_zero))⟩

theorem trivialPlace_to (a : Ω) : (TrivialPlace : Sp Ω).SpecializesTo₂ a a := ⟨ValuationSubring.mem_top _, rfl⟩

instance subsingleton_zeroGroupDatum : Subsingleton (ZeroGroupDatum : ThetaVarietyData K Ω).M := inferInstanceAs (Subsingleton PUnit)

end PadicSections.G.ThetaVarieties
