import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.Algebraic
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.PolynomialSpaceDimension
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.CodimensionOne
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Main
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticConstantFunctions.NoPoles
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.FunctionFieldData
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace H

open PadicSections.K PadicSections.K.RiemannRochSubspace₂ Classical

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem isDivOf_push₂ (s : B.ConstantPreservingAut₃ K F) {f : F} {D : B.HDiv K F} (hD : B.IsDivOf K F f D) :
    B.IsDivOf K F (s.σ f) (B.HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push s V = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (B.IsUnif.of_push s V ht)

end

end H
end PadicSections

end
