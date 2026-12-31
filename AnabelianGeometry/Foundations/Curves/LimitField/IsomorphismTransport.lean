import Mathlib
import AnabelianGeometry.Foundations.Curves.FixedFieldModel.EchelonBasis
import AnabelianGeometry.Foundations.Curves.FixedFieldModel.TorsionDivisors

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel
namespace PlaceTransportAlgEquiv

open B

variable {k N N' : Type} [Field k] [Field N] [Algebra k N] [Field N'] [Algebra k N'] (e : N ≃ₐ[k] N')

theorem hth (c : k) : e.toRingEquiv (algebraMap k N c) = algebraMap k N' ((RingEquiv.refl k) c) := by
  simp

theorem val_uniq (V : HPlace k N) (f : N) (a b : k) (ha : V.1.valuation (f - algebraMap k N a) < 1)
    (hb : V.1.valuation (f - algebraMap k N b) < 1) : a = b := by
  by_contra hab
  have h1 : V.1.valuation (algebraMap k N (a - b)) < 1 := by
    have : algebraMap k N (a - b) = (f - algebraMap k N b) - (f - algebraMap k N a) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb ha)
  have hne : algebraMap k N (a - b) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap k N).injective]; exact sub_ne_zero.2 hab
  have h2 : V.1.valuation (algebraMap k N (a - b))⁻¹ ≤ 1 := by
    rw [← map_inv₀]
    exact (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  rw [map_inv₀] at h2
  have hp : 0 < V.1.valuation (algebraMap k N (a - b)) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hne
  have := (inv_le_one₀ hp).1 h2
  exact absurd h1 (not_lt.2 this)

theorem val_spec (V : HPlace k N) (f : N) (h : ∃ a : k, V.1.valuation (f - algebraMap k N a) < 1) :
    V.1.valuation (f - algebraMap k N (valueAtPlace V f)) < 1 := by
  unfold valueAtPlace; rw [dif_pos h]; exact h.choose_spec

theorem val_eq (V : HPlace k N) (f : N) (a : k) (h : V.1.valuation (f - algebraMap k N a) < 1) :
    valueAtPlace V f = a :=
  val_uniq V f _ _ (val_spec V f ⟨a, h⟩) h

end PlaceTransportAlgEquiv
end MarkedCurveModel
end G
end PadicSections
