import GaussianModel.MaassForms.AdicConstants.BoundedMatrices

noncomputable section
namespace Maass.Adic
open Filter Topology Matrix GaussianFoundations Set Module
open Fintype (card)
open scoped Kronecker

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  {α β γ : σ → Type*} {P Q : Cond E ι} {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) (R : Chart ι) (R' : Chart κ)

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (e : m ↪ n)

variable (E) in
def incl : Matrix n m E := submatrix 1 id e

@[simp] theorem incl_transpose_mulVec (x) : (incl E e)ᵀ *ᵥ x = fun u => x (e u) := by ext; simp [incl, mulVec, dotProduct, one_apply]

@[simp] theorem incl_mulVec (x) : incl E e *ᵥ x = Function.extend e x 0 := by
  classical
  ext u; obtain ⟨u, rfl⟩ | h := em (∃ v, e v = u)
  · simp [incl, mulVec, dotProduct, one_apply, e.injective.extend_apply]
  · simp [incl, mulVec, dotProduct, one_apply, h, fun v => Ne.symm (not_exists.1 h v)]

theorem norm_extend_le {x : m → E} {r : ℝ} (p : 0 ≤ r) (h : ∀ u, ‖x u‖ ≤ r) (u) : ‖Function.extend e x 0 u‖ ≤ r := by
  rw [Function.extend_def]; split; exacts [h _, by simpa]

end

section
variable (e : ∀ i, κ i ↪ ι i)

@[simp] theorem null_extend {x : ∀ i, κ i → E} : (Null fun i => Function.extend (e i) (x i) 0) ↔ Null x := by
  classical
  exact ⟨fun h => by simpa only [(e _).injective.extend_apply] using h.comp (e ·), fun h C => (h C).mono fun _ => norm_extend_le _ (Real.exp_nonneg _)⟩

end

end Maass.Adic
