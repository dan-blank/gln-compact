import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.IdeleDivisors

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def principalIdeleOfFunction (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) (a : Kˣ) (Da : B.HDiv ka K)
    (h : B.IsDivOf ka K (a : K) Da) : Ide ka K :=
  ⟨fun _ => a, Da.finite_support.subset fun v hv h0 => by
    obtain ⟨t, ht⟩ := hu v
    exact hv (by rw [h v t ht, h0, zpow_zero])⟩

theorem isIdDiv_zpow {x : Ide ka K} {D : B.HDiv ka K} (h : IsIdDiv x D) (k : ℤ) :
    IsIdDiv (x ^ k) (k • D) := by
  intro V t ht
  rw [Subgroup.coe_zpow, Pi.pow_apply, Units.val_zpow_eq_zpow_val, map_zpow₀, h V t ht,
    Finsupp.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]

end FunctionFieldLFunctionRoots
end G
end PadicSections
