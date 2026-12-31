import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.PadicLogarithm

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open Module AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MultivariableSenOperator.Stmt
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ}
variable {lg : ℂ_[p] → ℂ_[p]} (L : MeasureValuedCocycles.IsPadicLogOnNormOne lg)
include L
theorem lg_one₃ : lg 1 = 0 := by
  have := L.1 1 1 norm_one norm_one
  rw [mul_one] at this
  simpa using this
theorem lg_prod_of_norm_eq_one {I : Type} (s : Finset I) (u : I → ℂ_[p]) (n1 : ∀ i ∈ s, ‖u i‖ = 1) : lg (∏ i ∈ s, u i) = ∑ i ∈ s, lg (u i) ∧ ‖∏ i ∈ s, u i‖ = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lg_one₃ L
  | insert a s na ih =>
    obtain ⟨i1, i2⟩ := ih fun i m => n1 i (Finset.mem_insert_of_mem m)
    have na1 := n1 a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert na, Finset.sum_insert na, L.1 _ _ na1 i2, i1, norm_mul, na1, i2, one_mul]
    exact ⟨rfl, rfl⟩
end ProPGrothendieck.CharacterVariety
