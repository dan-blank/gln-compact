import AnabelianGeometry.ProPReciprocityLaw.Cusps.Statement
import AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Statement


namespace MainClauses.AnabelianReciprocity.ProP

open CategoryTheory AnabelianReciprocityLaw

def ProPReciprocityAtEveryPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K), IsProHyperbolic p X →
    (IsPuncturedCurve p X ↔ HasWeilLayers p X) ∧ (IsPuncturedCurve p X ↔ HasAutomorphicLayers p X) ∧
      ∀ C C', IsGroupOfCurve p X (.id K _) C → IsGroupOfCurve p X (.id K _) C' → Nonempty (C ≅ C')

def ClosedProPReciprocityAtEveryPrime : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K), 2 ≤ g →
    IsProSurfaceGroup p g X.Δ → X.cuspGroups = ∅ →
    (IsCurve p X ↔ HasWeilLayers p X) ∧ (IsCurve p X ↔ HasAutomorphicLayers p X) ∧
      ∀ C C', IsGroupOf p X C → IsGroupOf p X C' → Nonempty (C ≅ C')

end MainClauses.AnabelianReciprocity.ProP
