import Mathlib
import AnabelianGeometry.Foundations.Curves.CartierOperator.Statements
import AnabelianGeometry.Foundations.Curves.LinearEquivalence.RiemannRochSpaces
import AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

theorem formsOneDimensional_holds : FormsOneDimensional := by
  intro p k X _ _ _ _ _ hpr hFF θ hθ ω
  have : CharP X p := charP_of_injective_algebraMap (algebraMap k X).injective p
  have hFA := finiteOverTranscendentalUnconditional_holds.{0} p
  have hF := frobeniusUniformizerPowersSpanImplication_holds.{0} p (frobeniusRankLeImplication_holds.{0} p hFA) (frobeniusNonPowerPowersIndepUnconditional_holds.{0} p)
    (uniformizerNotQthPowerUnconditional_holds.{0} p)
  have hDA := placesDiscreteImplication_holds.{0} p (placeHasTranscendentalUnconditional_holds.{0} p) hFA (valueCosetsBoundUnconditional_holds.{0} p)
    (discreteOfCosetBoundUnconditional_holds.{0} p)
  have hS1 := formsSpannedByDUniformizerImplication_holds.{0} p hF
  obtain ⟨V, t, ht⟩ := OCaInPlaceLOf_pf.{0} p hDA k X hpr hFF
  obtain ⟨h0, e0⟩ := hS1 k X hpr hFF V t ht θ
  obtain ⟨h, e⟩ := hS1 k X hpr hFF V t ht ω
  have hh0 : h0 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [e0, zero_smul])
  refine ⟨h * h0⁻¹, ?_⟩
  rw [e, e0, smul_smul, mul_assoc, inv_mul_cancel₀ hh0, mul_one]

end G
end PadicSections
