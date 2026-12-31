import Mathlib
import AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.FrameDefs

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusPowerFrame

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistFrame₂

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def FrobeniusPowerField (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (i : ℕ)
    (Z : IntermediateField k 𝒯.T) : IntermediateField k 𝒯.T where
  carrier := {x | ∃ z ∈ Z, z ^ p ^ i = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, Z.mul_mem ha hb, mul_pow a b _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have : CharP 𝒯.T p := charP_of_injective_algebraMap (algebraMap k 𝒯.T).injective p
    exact ⟨a + b, Z.add_mem ha hb, add_pow_char_pow a b p i⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, Z.inv_mem ha, inv_pow a _⟩
  algebraMap_mem' c := by
    refine ⟨algebraMap k 𝒯.T ((iterateFrobeniusEquiv k p i).symm c), Z.algebraMap_mem _, ?_⟩
    rw [← map_pow, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, RingEquiv.apply_symm_apply]

theorem frobeniusPowerField_le (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] (i : ℕ)
    (Z : IntermediateField k 𝒯.T) : FrobeniusPowerField 𝒯 p i Z ≤ Z := by
  rintro _ ⟨a, ha, rfl⟩; exact pow_mem ha _

end PadicSections.G.FrobeniusPowerFrame
