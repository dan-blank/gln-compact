import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspAction

noncomputable section

namespace PadicSections
namespace G

open B

theorem succ_apply {R : Type} [Ring R] (ph : R ≃+* R) (n : ℕ) (x : R) :
    (ph ^ (n + 1)) x = ph ((ph ^ n) x) := by
  rw [pow_succ']; rfl

theorem ringEquiv_pow_zero_apply₂ {R : Type} [Ring R] (ph : R ≃+* R) (x : R) :
    (ph ^ 0) x = x := by
  rw [pow_zero]; rfl

theorem ringEquiv_pow_apply_eq_iterate₄ {R : Type} [Ring R] (ph : R ≃+* R) (n : ℕ) (x : R) :
    (ph ^ n) x = (⇑ph)^[n] x := by
  induction n generalizing x with
  | zero => exact ringEquiv_pow_zero_apply₂ ph x
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, succ_apply]


end G
end PadicSections

end
