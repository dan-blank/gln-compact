import GaussianModel.Ramanujan.FormalSchemes.Completion.Space
import GaussianModel.Ramanujan.FormalSchemes.Completion.Frame
import GaussianModel.Ramanujan.FormalSchemes.Completion.WeakLefschetz
import GaussianModel.Ramanujan.FormalSchemes.Coverings.Main

namespace RamanujanBound

open TopologicalSpace Filter Variety

variable {k : Type} [Field k] {X : Variety k}

namespace Formal.Example

theorem exists_roots {p d : ℕ} (B : X.PBasis p d) (v : X.Form) {Q : ℕ} (e : Q = p ^ 1) {g : X.G} {f : X.A} (h : f ∈ X.deg (Q • g)) :
    ∃ θ : (Fin d → Fin Q) → X.A, (∀ α, θ α ∈ X.deg (g + B.b • (B.s * v).deg)) ∧
      (B.s * v).val ^ (Q * (B.b + d)) * f = ∑ α, θ α ^ Q * (B.s * v).monomial (fun i => B.u i * v.val) α := by
  subst e
  refine ⟨fun α => v.val ^ B.b * B.θ α f, fun α => X.mul_mem (X.pow_mem v.mem _) (B.θ_mem α h) (by dsimp; module), ?_⟩
  have (α : Fin d → Fin (p ^ 1)) : (B.s * v).monomial (fun i => B.u i * v.val) α = (v.val ^ p ^ 1) ^ d * B.s.monomial B.u α := by
    rw [← Fin.prod_const d, Form.monomial, Form.monomial, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_sub_mul_pow v.val (α i).2.le, Form.val_mul, mul_pow, mul_pow]; ac_rfl
  trans v.val ^ (p ^ 1 * (B.b + d)) * ((B.s.val ^ (B.b + d)) ^ p ^ 1 * f)
  · rw [Form.val_mul]; ring
  rw [← B.sum_θ 1 h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [this]; ring

variable [IsAlgClosed k] [X.Projective] [X.Integral] (D : Data X) (p : ℕ) [hp : Fact p.Prime] [CharP k p]

end Formal.Example

end RamanujanBound
