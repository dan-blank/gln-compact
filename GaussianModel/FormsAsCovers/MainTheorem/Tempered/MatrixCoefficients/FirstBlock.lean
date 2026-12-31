import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.BlockCentre
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.NoDiscreteSeries

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity Filter Real
open Newton (invertibles wirtingerDeriv tw)
open Capelli (Mat Weights leftDer leftFunDerivation leftField traceless less_apply envelope)
open Matrix (of)
open Mean (second first point)

variable {k K : ℕ} {σ M x : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {h : Mat 2} {s : ℂ} {D E : Module.End ℂ (Weights (k + 2))}

def split : Fin (k + 2) ≃ Fin 2 ⊕ Fin k := ⟨Fin.cons (.inl 0) (Fin.cons (.inl 1) .inr), Sum.elim top (·.succ.succ), Fin.cases rfl (Fin.cases rfl fun _ => rfl),
  Sum.rec (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) fun _ => rfl⟩

@[simp] theorem split_top (a) : split (top (k := k) a) = .inl a := split.apply_symm_apply (.inl a)

@[simp] theorem split_low (i : Fin k) : split i.succ.succ = .inr i := rfl

@[simp] theorem top_inj {a b} : top (k := k) a = top b ↔ a = b := by rw [← split.injective.eq_iff]; simp

@[simp] theorem top_ne (a) (i : Fin k) : top a ≠ i.succ.succ ∧ i.succ.succ ≠ top a := by fin_cases a <;> simp [top, Fin.ext_iff]

def pt (h : Mat 2) (s : ℂ) : Mat (k + 2) := fun i j => (2 * s / (k + 2)).exp * Matrix.fromBlocks ((-s).exp • of h) 0 0 1 (split i) (split j)

theorem det_pt (h s) : (of (pt (k := k) h s)).det = (of h).det := by
  change ((2 * s / (k + 2)).exp • (Matrix.fromBlocks ((-s).exp • of h) 0 0 1).submatrix split split).det = _
  have : (k + 2 : ℂ) ≠ 0 := by norm_cast
  rw [Matrix.det_smul, Matrix.det_submatrix_equiv_self]; simp [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add, mul_div_cancel₀ _ this, -Matrix.smul_of]

theorem pt_mem (m : h ∈ invertibles 2) (s) : pt (k := k) h s ∈ invertibles _ := (det_pt h s).trans_ne m

def res (s : ℂ) : Weights (k + 2) →ₗ[ℂ] Weights 2 where
  toFun u := ⟨fun h => u (pt h s), fun h m => (u.smooth (pt_mem m s)).comp (f := (pt · s)) h (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => by
    unfold pt; cases split i <;> cases split j <;> dsimp <;> fun_prop), fun h z => u.eq_zero ((det_pt h s).trans z)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem res_apply (s) (u : Weights (k + 2)) (h) : res s u h = u (pt h s) := rfl

def lifts (S : Subalgebra ℂ (Module.End ℂ (Weights (k + 2)))) : Subalgebra ℂ (Module.End ℂ (Weights 2)) where
  carrier := {B | ∃ E ∈ S, ∀ s u, B (res s u) = res s (E u)}
  algebraMap_mem' c := ⟨_, S.algebraMap_mem c, fun _ _ => rfl⟩
  add_mem' := fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, add_mem a b, by simp [x, y]⟩
  mul_mem' := fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, mul_mem a b, by simp [x, y]⟩

end FormsAsCovers.Summit.Tempered.Coef
