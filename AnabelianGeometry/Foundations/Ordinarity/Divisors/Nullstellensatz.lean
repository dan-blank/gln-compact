import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem inL_add_mul₃ {D E : HDiv k F} {a b : F} (ha : InL D a) (hb : InL E b) :
    InL (D + E) (a * b) := fun V t ht => by
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (Voc_unif_ne_zero V ht)]
  exact mul_le_mul' (ha V t ht) (hb V t ht)

theorem zpow_le_zpow_of_le_one_of_le {G : Type*} [LinearOrderedCommGroupWithZero G] {x : G} (hx0 : x ≠ 0)
    (hx1 : x ≤ 1) {a b : ℤ} (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  rw [zpow_add₀ hx0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one' hx1 n)

theorem inL_mono_of_forall_le₃ {D E : HDiv k F} (hDE : ∀ V, D V ≤ E V) {a : F} (ha : InL D a) :
    InL E a := fun V t ht =>
  (ha V t ht).trans (zpow_le_zpow_of_le_one_of_le (Voc_unif_ne_zero V ht) ht.1.le (by have := hDE V; omega))

theorem inL_const (c : k) : InL (0 : HDiv k F) (algebraMap k F c) := fun V t ht => by
  rw [Finsupp.zero_apply, neg_zero, zpow_zero]
  exact (V.1.valuation_le_one_iff _).2 (V.2.1 c)


end O
end PadicSections
