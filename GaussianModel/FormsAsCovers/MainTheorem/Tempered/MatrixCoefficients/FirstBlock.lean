import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.BlockCentre
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Descent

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

theorem ext_top {g g' : Mat (k + 2)} (h : ∀ i j : Fin 2 ⊕ Fin k, g (i.elim top (·.succ.succ)) (j.elim top (·.succ.succ)) = g' (i.elim top (·.succ.succ)) (j.elim top (·.succ.succ))) :
    g = g' := funext₂ (split.symm.surjective.forall₂.2 h)

def pt (h : Mat 2) (s : ℂ) : Mat (k + 2) := fun i j => (2 * s / (k + 2)).exp * Matrix.fromBlocks ((-s).exp • of h) 0 0 1 (split i) (split j)

theorem det_pt (h s) : (of (pt (k := k) h s)).det = (of h).det := by
  change ((2 * s / (k + 2)).exp • (Matrix.fromBlocks ((-s).exp • of h) 0 0 1).submatrix split split).det = _
  have : (k + 2 : ℂ) ≠ 0 := by norm_cast
  rw [Matrix.det_smul, Matrix.det_submatrix_equiv_self]; simp [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add, mul_div_cancel₀ _ this, -Matrix.smul_of]

theorem pt_mem (m : h ∈ invertibles 2) (s) : pt (k := k) h s ∈ invertibles _ := (det_pt h s).trans_ne m

theorem second_split (j : Fin (k + 2)) : second j = Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) (split j) - 2 / (k + 2) := by
  obtain ⟨a | i, rfl⟩ := split.symm.surjective j <;> rw [split.apply_symm_apply]
  · fin_cases a <;> simp [split, second, first, top] <;> ring
  · simp [split, second, first, Fin.succ_succ_ne_one]; ring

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

theorem rightF_res (e a b s) (u : Weights (k + 2)) : rightF e a b (res s u) = res s ((rightF e (top a) (top b) - (if a = b then 2⁻¹ else 0 : ℂ) • tr e : Module.End ℂ (Weights (k + 2))) u) := by
  have this (a b) : rightEnd e a b (res s u) = res s (rightEnd e (top a) (top b) u) := Weights.ext fun h m => by
    rw [rightEnd_apply m, res_apply, rightEnd_apply (pt_mem m s)]
    refine Newton.wirtinger_eq_of_eq_on_line ((res s u).diff m) (u.diff (pt_mem m s)) (fun c => congrArg u ?_) _
    apply ext_top; rintro (_ | _) (_ | _) <;> simp [pt]; split_ifs <;> ring
  by_cases h : a = b <;> simp [rightF, tr, traceless, less_apply, this, h]
  simp only [top, Matrix.cons_val_zero, Matrix.cons_val_one]; module

structure Fits (M : ℝ) (h : Mat 2) (x : ℝ) (s : ℂ) : Prop where
  det : h ∈ boundedDeterminantSet 2 M
  le : ‖h‖ ≤ M * exp x
  ge : exp x ≤ M * ‖h‖
  small : x ≤ s.re

variable (σ μ) in
def Tiny (K : ℕ) (D : Module.End ℂ (Weights (k + 2))) : Prop := ∃ N, ∀ ⦃κ : Type⦄ ⦃u : κ → _⦄, IsCoef σ μ N u → ∀ E ∈ envelope (k + 2), ∀ M ≥ 1,
  ∃ C ≥ 0, ∀ i h x s, Fits M h x s → ‖E (D (u i)) (pt h s)‖ ≤ C * exp ((4 * σ - 2 * k - K) * s.re + (K - 2) * x)

theorem Tiny.add : Tiny σ μ K D → Tiny σ μ K E → Tiny σ μ K (D + E)
  | ⟨i, a⟩, ⟨j, b⟩ => ⟨i + j, fun _ _ c B m M one => let ⟨_, p, a⟩ := a (c.mono (by simp)) B m M one; let ⟨_, q, b⟩ := b (c.mono (by simp)) B m M one
    ⟨_, add_nonneg p q, fun i h x s f => by simpa [add_mul] using norm_add_le_of_le (a i h x s f) (b i h x s f)⟩⟩

theorem Tiny.mul (h : Tiny σ μ K D) (m : E ∈ finiteOrder σ μ) : Tiny σ μ K (D * E) := let ⟨N, h⟩ := h; (m N).imp fun _ m _ _ c => h (m c)

theorem Tiny.vanishes (h : Tiny σ μ (K + 1) D) (lt : σ < 4⁻¹) (m : D ∈ centre k) : Vanishes σ μ K D :=
  ⟨m, h.imp fun N h _ u c => (h c 1 (one_mem _) 1 le_rfl).imp fun C ⟨p, le⟩ => ⟨p, fun i t pos l pos' => by
    have size : ‖torus (-t)‖ = exp (t / 2) := le_antisymm (by simp [pi_norm_le_iff_of_nonneg, exp_nonneg, torus, Complex.norm_exp, neg_div]; linarith)
      (le_trans (by simp [torus, Complex.norm_exp, neg_div]) (entry_le _ 1 1))
    rw [show point t l = pt (torus (-t)) (l + t / 2) by
      apply ext_top
      rintro (a | i) (b | j) <;> simp [pt, point, Mean.diag, Matrix.diagonal_apply, second_split, first]
      · fin_cases a <;> fin_cases b <;> simp [top, torus, ← Complex.exp_add] <;> ring_nf
      · simp [Matrix.one_apply]; ring_nf]
    refine (le i _ (t / 2) _ ⟨by simp [boundedDeterminantSet, invertibles, det_torus], by simp [size], by simp [size], by simpa⟩).trans ?_
    gcongr _ * exp ?_; simp; nlinarith [k.cast_nonneg (α := ℝ)]⟩⟩

end FormsAsCovers.Summit.Tempered.Coef
