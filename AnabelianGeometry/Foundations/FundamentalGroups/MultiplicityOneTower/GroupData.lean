import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B FrattiniFrame

def Link {l n : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {Qm G : Type} [Group Qm] [Group G] [TopologicalSpace G]
    (V : FramedCuspidalLevel C n Qm G) (X : VirtualCurveGroupData l) : Prop :=
  ∃ (ι : X.E ≃ₜ* V.E) (hn : X.n = n), (∀ z, z ∈ X.F ↔ ι z ∈ V.π.ker) ∧ (∀ i, ι (X.c i) = (V.c (Fin.cast hn i) : V.E)) ∧
    (∀ d, X.dQ d % l = 1) ∧ ∀ i S lab Q al ph e, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e → ∀ y, y ∉ S →
      (∃ W, CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ph 1 W) → ∃ d eb, ι (X.dE d) = e ∧ HasFullDatumAt (C i) S lab Q ph y (X.full d) eb ∧
        ∀ g, ι (X.mark d g : X.E) = (al (eb g) : V.E)
end MultiplicityOne₂
end G
end PadicSections
