import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.Statement

namespace AbcNumberFields.E.MachineQ
open AbcFoundations

def ScaleParameterPos : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

end AbcNumberFields.E.MachineQ
