import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
noncomputable section

def valuationRingExtends : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] (ι : K →+* Ω) (P : ValuationSubring K),
    ∃ O : ValuationSubring Ω, O.comap ι = P

def trdegOneIsFunctionField : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]
    (R : IntermediateField k Ω), R.FG → Algebra.trdeg k R = 1 → ∀ u : R, Transcendental k u →
    ∃ (_ : Algebra (RatFunc k) R) (_ : IsScalarTower k (RatFunc k) R), FiniteDimensional (RatFunc k) R ∧
      algebraMap (RatFunc k) R RatFunc.X = u

end
end AbsoluteGrothendieck.TowerFormsPoints.ComponentSums
