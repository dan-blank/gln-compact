import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.ReductionToCurves
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.DiscreteValuationCase
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.PlacesOverRationalPoint
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.CharacterTrivialOnInertia
import AnabelianGeometry.ProPGrothendieckConjecture.LineCharacters.PlacesOfLine
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ElementaryQuotients

noncomputable section
namespace ProPGrothendieck.ProPGroupsOfCurves
open AbsoluteGrothendieck Subgroup ProPGrothendieck.OpenImageReduction
section
variable {R G : Type} [CommRing R] [Group G] (ζ : Multiplicative R →* center G)
def centralElement (u : R) : G := ζ (.ofAdd u)
theorem centralElement_zero : centralElement ζ 0 = 1 := by simp [centralElement]
theorem mul_centralElement_mul_comm (u : R) (g h : G) : g * (centralElement ζ u * h) = centralElement ζ u * (g * h) := by
  rw [← mul_assoc, ← mul_assoc, centralElement, mem_center_iff.1 (ζ _).2]
theorem centralElement_mul_centralElement_mul (u v : R) (g : G) : centralElement ζ u * (centralElement ζ v * g) = centralElement ζ (u + v) * g := by simp [centralElement, mul_assoc]
@[ext] structure centralCocycleTwist (ζ : Multiplicative R →* center G) where
  g : G
  a : R
  b : R
instance centralCocycleTwist_mul : Mul (centralCocycleTwist ζ) := ⟨fun x y => ⟨centralElement ζ (x.a * y.b) * (x.g * y.g), x.a + y.a, x.b + y.b⟩⟩
instance centralTwist_instOne : One (centralCocycleTwist ζ) := ⟨⟨1, 0, 0⟩⟩
instance centralCocycleTwist_inv : Inv (centralCocycleTwist ζ) := ⟨fun x => ⟨centralElement ζ (x.a * x.b) * x.g⁻¹, -x.a, -x.b⟩⟩
theorem centralTwist_mul_def (x y : centralCocycleTwist ζ) : x * y = ⟨centralElement ζ (x.a * y.b) * (x.g * y.g), x.a + y.a, x.b + y.b⟩ := rfl
theorem centralTwist_one_def : (1 : centralCocycleTwist ζ) = ⟨1, 0, 0⟩ := rfl
instance centralCocycleTwist_group : Group (centralCocycleTwist ζ) := Group.ofLeftAxioms
  (fun x y z => centralCocycleTwist.ext (by
    simp only [centralTwist_mul_def]
    rw [mul_centralElement_mul_comm ζ _ x.g, mul_assoc, mul_assoc, centralElement_mul_centralElement_mul, centralElement_mul_centralElement_mul]
    congr 2
    ring) (add_assoc ..) (add_assoc ..))
  (fun x => by ext <;> simp [centralTwist_mul_def, centralTwist_one_def, centralElement_zero])
  (fun x => centralCocycleTwist.ext (show centralElement ζ (-x.a * x.b) * (centralElement ζ (x.a * x.b) * x.g⁻¹ * x.g) = 1 by
    rw [mul_assoc, centralElement_mul_centralElement_mul]; simp [centralElement_zero]) (neg_add_cancel _) (neg_add_cancel _))
end
variable {p : ℕ} [Fact p.Prime]
end ProPGrothendieck.ProPGroupsOfCurves
