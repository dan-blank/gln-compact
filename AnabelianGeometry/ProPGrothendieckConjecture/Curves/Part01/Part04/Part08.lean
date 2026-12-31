import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S Module Polynomial
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {W W' : ValuationSubring X.E} {V : Subgroup X.F} {a b z y : X.E}
theorem l3_ev (w : IsPlaceTrivialOnConstants X.k W) {c d} (h : X.HasValueAtPlace₈ W a c) (g : X.HasValueAtPlace₈ W b d) : X.HasValueAtPlace₈ W (a + b) (c + d) ∧ X.HasValueAtPlace₈ W (a * b) (c * d) ∧ X.HasValueAtPlace₈ W (-a) (-c) ∧ W.valuation a ≤ 1 ∧ (W.valuation a < 1 ↔ c = 0) := by
  have k : ∀ c, W.valuation (algebraMap X.k X.E c) ≤ 1 := fun c => (W.valuation_le_one_iff _).2 (w.2 _ (isAlgebraic_algebraMap c))
  have l : W.valuation a ≤ 1 := by simpa using W.valuation.map_add_le h.le (k c)
  unfold CharPTower.HasValueAtPlace₈ at *
  refine ⟨?_, ?_, ?_, l, fun o => value_at_place_unique w h (by simpa [CharPTower.HasValueAtPlace₈] using o), fun o => by simpa [o] using h⟩
  · rw [map_add, add_sub_add_comm]; exact W.valuation.map_add_lt h g
  · rw [map_mul, show ∀ c d, a * b - c * d = a * (b - d) + d * (a - c) from fun _ _ => by ring]
    exact W.valuation.map_add_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' l).trans_lt g) (by rw [map_mul]; exact (mul_le_of_le_one_left' (k d)).trans_lt h)
  · rwa [map_neg, neg_sub_neg, Valuation.map_sub_swap]
variable (rr : ∀ D : levelPlaces₂ X V →₀ ℤ, 0 < D.degree → finrank X.k (l3L D) = D.degree)
include rr
variable {A B : levelPlaces₂ X V →₀ ℤ} (i : oneAndIndependentOverPolynomials X.k z y) (A0 : 0 ≤ A) (B0 : 0 ≤ B) (A2 : A.degree = 2) (B2 : B.degree = 2) (zA : z ∈ l3L A) (yB : y ∈ l3L B)
include A0 B0 zA yB
include i A2 B2
end ProPGrothendieck.CurveTowers.A.H
