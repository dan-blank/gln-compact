import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace V

open B

def WeilPairingPerfectPrimeLevel : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (l : ℕ), l.Prime → (l : k) ≠ 0 →
  (∀ (F : Type) [Field F] [Algebra k F], IsFunField k F → ∀ z : PicardZero k F, ∃ w : PicardZero k F, l • w = z) →
  ∀ (F : Type) [Field F] [Algebra k F], IsFunField k F → ∀ e : PicardZero k F → PicardZero k F → k,
    IsWeilPairingOfLevel l e → ∀ x : PicardZero k F, l • x = 0 → x ≠ 0 → ∃ y : PicardZero k F, l • y = 0 ∧ e x y ≠ 1

end V
end PadicSections
