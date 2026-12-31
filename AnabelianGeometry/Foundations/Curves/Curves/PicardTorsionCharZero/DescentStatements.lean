import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.AlgebraicNumbersStatements
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

namespace PadicSections
namespace K

def PicZeroTorsionCardCharZero : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F]
  [Algebra k F], B.IsFunField k F → ∀ g : ℕ, B.IsGenus k F g → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    Finite (B.Pic0Tors k F N) ∧ Nat.card (B.Pic0Tors k F N) = N ^ (2 * g)

theorem eq_gen_of_isGenus {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    (h : B.IsFunField k F) {g : ℕ} (hg : B.IsGenus k F g) : g = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F := by
  have hgen : (g : ℤ) = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen k F :=
    AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.eq_genus_of_isRiemannGenus (riemannRoch_genus_of_isGenus (placesDiscreteOfDegreeOne_of_isFunField V.CBaseT_base h) hg)
  exact_mod_cast hgen

end K
end PadicSections
