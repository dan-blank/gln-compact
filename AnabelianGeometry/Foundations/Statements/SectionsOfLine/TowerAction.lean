import AnabelianGeometry.Foundations.Statements.FreeGroups.NonconstantTripod
import AnabelianGeometry.Foundations.Statements.MarkedExtensions.LowDegreeCoordinates
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences MultiplicityOne₂ FrattiniFrame

noncomputable section

section
variable {K : Type} [Field K] (p l : ℕ)
def N1 (X : MarkedExtension K 1) (F : HE.GK K) (Q : ℕ) : Prop := Continuous X.π ∧ Function.Surjective X.π ∧ (∀ (g : HE.GK K) (x : HE.Cl K), x ^ Q = x → g x = x) ∧
  (∀ e : X.E, Geo p (X.π e) → ∃ f : X.π.ker, MulAut.conjNormal e (X.c 0) = f * X.c 0 * f⁻¹) ∧ (∀ (e : X.E) (x : X.π.ker), x⁻¹ * MulAut.conjNormal e x ∈ frattiniSeries₂ X.π.ker l 1) ∧
  ∃ (C : MultiplicityOne₂.Cv l) (lab : Fin 1 → HPlace C.k C.L) (al : _) (ph : _) (e : X.E), X.π e = F ∧ IsGenus C.k C.L 1 ∧ MultiplicityOne₂.FrobeniusMarkingWitness X.π X.c C (Set.range lab) lab Q al ph e
end
end

end PuncturedLineSections
end G
end PadicSections
