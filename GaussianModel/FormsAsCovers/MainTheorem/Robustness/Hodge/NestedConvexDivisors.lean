import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.SlightDivisors
import GaussianModel.FormsAsCovers.MainTheorem.Transport.TransportedSheaves
import GaussianModel.FormsAsCovers.MainTheorem.Model.Basic
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.NarrowEquations

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Tests.Filtration
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {p q g h₁ h₂ : Deg H}

variable (X) in
structure AreClose (N D₁ D₂ : P → ℝ) : Prop where
  narrow : IsConvex N
  left : IsConvex D₁
  right : IsConvex D₂
  le : D₁ ≤ D₂
  pos : 0 < X.vol N
  vol : 2 * ((d + 1) * (X.vol (D₂ + N) - X.vol (D₁ + N))) < X.vol N

theorem AreClose.denominator {N D₁ D₂} (c : AreClose X N D₁ D₂) (Y : X.Over) :
    ∃ s ∈ Y.all.sec N, IsUnit s ∧ ∀ U, IsConvex U → ∀ V, V + (D₁ + N) ≤ U + D₂ → ∀ t ∈ Y.all.sec V, t * s ∈ Y.all.sec U :=
  (Infinity.True.Finite.exists_narrow (T := Y.tower) (X.exists_near c.narrow) (X.exists_near c.right) (X.exists_near (Divisors.add_mem c.left c.narrow)) c.pos
    (by rw [sup_of_le_left (add_le_add_left c.le N)]; exact c.vol)).imp fun _ ⟨m, u, k⟩ => ⟨m, u, fun U n => k U (X.exists_near n)⟩

end FormsAsCovers.Summit.Robustness.Hodge
