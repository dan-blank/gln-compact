import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves
import AnabelianGeometry.Foundations.Curves.OpenSubgroupField.DivisorDegree
import AnabelianGeometry.Foundations.Valuations.KummerRamification.OrderViaUniformizer
import AnabelianGeometry.Foundations.Curves.ConstantField.Main
import AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois

noncomputable section
namespace PadicSections
namespace G
open B

theorem glGeoA6_pow_eq_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {n : ℕ}
    (hn : n ≠ 0) (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with h1 | h1 | h1
  · exfalso
    have := pow_lt_one₀ zero_le h1 hn
    rw [h] at this; exact lt_irrefl _ this
  · exact h1
  · exfalso
    have := one_lt_pow₀ h1 hn
    rw [h] at this; exact lt_irrefl _ this

end G
end PadicSections

end
