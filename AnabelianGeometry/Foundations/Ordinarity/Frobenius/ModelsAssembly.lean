import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem exists_finiteFieldModel_of_descent (q : ℕ) (h0 : FrobeniusDescentToFiniteField.{u} q) (h1 : FunctionFieldHasPlace₂.{u})
    (h2 : PlaceFixedByFrobeniusPow.{u} q) : FiniteFieldModelExists.{u} q := by
  intro k F _ _ _ _ _ hq hk hF
  obtain ⟨s, pi, hs, hc, hg⟩ := h0 k F hq hk hF
  obtain ⟨V⟩ := h1 k F hF
  obtain ⟨n, hn, hV⟩ := h2 k F hq hk hF s pi hs hc hg V
  have key : ∀ (j : ℕ) (c : k),
      (ConstantPreservingAutPowers.pow pi j).σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ (s * j))) := by
    intro j c
    induction j with
    | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
    | succ j ih => rw [ConstantPreservingAutPowers.pow_succ_apply, ih, hc, ← pow_mul, ← pow_add, Nat.mul_succ]
  have hgen : IntermediateField.adjoin k {x : F | (ConstantPreservingAutPowers.pow pi n).σ x = x} = ⊤ := by
    rw [eq_top_iff, ← hg]
    exact IntermediateField.adjoin.mono _ _ _ fun x hx => ConstantPreservingAutPowers.pow_fix pi x hx n
  exact ⟨⟨s * n, Nat.mul_pos hs hn, ConstantPreservingAutPowers.pow pi n, key n, hgen, V, hV⟩⟩

end O
end PadicSections
