import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09

namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
open ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def A0 (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E], Mx (cy p K Ω) g n P E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    (X : Mx (cy p K Ω) g n P E), p ≠ 2 → 3 ≤ 2 * g + n → T p g n K Ω P E X
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
