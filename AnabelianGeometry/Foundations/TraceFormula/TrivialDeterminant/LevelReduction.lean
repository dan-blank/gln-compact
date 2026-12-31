import Mathlib
import AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelStatements
import AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.Linearity
import AnabelianGeometry.Foundations.Curves.DualCohomology.DimensionStatement
import AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem frobeniusOperatorPreservesLevel_of (hAnti : LevelsAntitone) (hLev : FrobeniusRaisesLevel) :
    FrobeniusOperatorPreservesLevel := by
  intro k F _ _ _ _ p a s C hS S D H hA f hf
  have h0 : riemannRochAddLocalSubmodule k C (-D) = riemannRochAddLocalSubmodule k C (-(D + ((0 : ℕ) : ℤ) • S)) := by simp
  have h1 := hLev k F p a s C hS S D H hA 0 f (h0 ▸ hf)
  simp only [mul_zero, zero_add] at h1
  have h2 := hAnti k F C S D (fun V => by rcases hA.1 V with h | h <;> simp [h]) 0 h1
  rwa [← h0] at h2

end G
end PadicSections
