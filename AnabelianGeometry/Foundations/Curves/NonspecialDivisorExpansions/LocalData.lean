import Mathlib
import AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def HPsEnt {g : ℕ} (p : ℕ) (j : Fin g) (s : ℕ) (a : ℕ → k) : MvPowerSeries (Fin g) k :=
  fun m => if m = Finsupp.single j (m j) then a (p * m j + s) else 0

def NonspecialDivisorLocalData (p g : ℕ) (B : HDiv k F) (t : F) (b : Fin g → HPlace k F) (c : Fin g → k)
    (gb : Fin g × Fin (p - 1) → F) (a : Fin g × Fin (p - 1) → Fin g → ℕ → k) : Prop :=
  Function.Injective b ∧ B = DivisorOfPlaces b ∧ (∀ j, IsUnif (b j) (t - algebraMap k F (c j))) ∧
    (∀ r, gb r ∈ LSp ((p : ℤ) • B)) ∧
    (∀ f ∈ LSp ((p : ℤ) • B), ∃ c0 : k, ∃ μ : Fin g × Fin (p - 1) → k,
      f = algebraMap k F c0 + ∑ r, μ r • gb r) ∧
    (∀ (μ : Fin g × Fin (p - 1) → k) (c0 : k), ∑ r, μ r • gb r = algebraMap k F c0 → μ = 0) ∧
    ∀ r j, IsSer (b j) (t - algebraMap k F (c j)) ((t - algebraMap k F (c j)) ^ p * gb r) (a r j)

end G
end PadicSections

end
