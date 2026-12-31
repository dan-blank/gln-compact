import Mathlib
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.RiemannRochSpaces
import AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusUniformizerDifferential
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierValuations.DecompositionUniqueness

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem formIn_smul_iff {f : F} {Df E : HDiv k F} (hf0 : f ≠ 0) (hf : IsDivOf k F f Df)
    (ω : KaehlerDifferential k F) : FormIn E (f • ω) ↔ FormIn (E + Df) ω := by
  constructor
  · intro h V τ hτ
    obtain ⟨h1, e, hv⟩ := h V τ hτ
    refine ⟨f⁻¹ * h1, ?_, ?_⟩
    · rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ hf0, one_smul]
    · have hne := Voc_unif_ne_zero V hτ
      have e2 : -((E + Df) V) = -(Df V) + -(E V) := by rw [Finsupp.add_apply]; ring
      rw [map_mul, map_inv₀, hf V τ hτ, e2, zpow_add₀ hne, zpow_neg]
      exact mul_le_mul' le_rfl hv
  · intro h V τ hτ
    obtain ⟨h1, e, hv⟩ := h V τ hτ
    refine ⟨f * h1, ?_, ?_⟩
    · rw [e, smul_smul]
    · have hne := Voc_unif_ne_zero V hτ
      rw [map_mul, hf V τ hτ]
      have e2 : -(E V) = Df V + (-((E + Df) V)) := by rw [Finsupp.add_apply]; ring
      rw [e2, zpow_add₀ hne]
      exact mul_le_mul' le_rfl hv

end

end G
end PadicSections
