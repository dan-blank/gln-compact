import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12
import AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def TrivialSpecialization (Ω : Type) [Field Ω] : Sp Ω where
  w := ⊤
  ρ := (⊤ : ValuationSubring Ω).subtype
  loc := ⟨fun a ha => by
    have h0 : (a : Ω) ≠ 0 := ha.ne_zero
    exact (Units.mk a ⟨(a : Ω)⁻¹, ValuationSubring.mem_top _⟩
      (Subtype.ext (mul_inv_cancel₀ h0)) (Subtype.ext (inv_mul_cancel₀ h0))).isUnit⟩

theorem trivialSpecialization_to {Ω : Type} [Field Ω] (a : Ω) : (TrivialSpecialization Ω).SpecializesTo₂ a a :=
  ⟨ValuationSubring.mem_top _, rfl⟩

theorem trivialSpecialization_ov {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) :
    (TrivialSpecialization Ω).IsSpecializationOver L := fun c _ => trivialSpecialization_to c

end PadicSections.G
