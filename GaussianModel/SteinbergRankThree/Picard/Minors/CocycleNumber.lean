import GaussianModel.SteinbergRankThree.Picard.Minors.KernelsCurrents
import GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Function Finset

variable [Datum] {ι κ κ' κ₁ κ₂ S S' α : Type} {n : ℕ}

namespace Admissible

variable [MulAction (ι → Γ) S] [MulAction (ι → Γ) S'] {F F' : (ι → G) → S → ℝ}

theorem const (c : ℝ) : Admissible fun (_ : ι → G) (_ : S) => c := ⟨by simp, by simp, fun _ => ⟨_, fun _ => le_rfl⟩⟩

theorem add (h : Admissible F) (k : Admissible F') : Admissible fun g s => F g s + F' g s :=
  ⟨by simp [h.smul, k.smul], fun s => (h.2 s).add (k.2 s), fun s =>
    let ⟨_, a⟩ := h.3 s; let ⟨_, b⟩ := k.3 s; ⟨_, fun g => (abs_add_le ..).trans (add_le_add (a g) (b g))⟩⟩

theorem mul (h : Admissible F) (k : Admissible F') : Admissible fun g s => F g s * F' g s :=
  ⟨by simp [h.smul, k.smul], fun s => (h.2 s).mul (k.2 s), fun s =>
    let ⟨_, a⟩ := h.3 s; let ⟨_, b⟩ := k.3 s; ⟨_, fun g => norm_mul_le_of_le (a₁ := F g s) (a g) (b g)⟩⟩

theorem sub (h : Admissible F) (k : Admissible F') : Admissible fun g s => F g s - F' g s := by
  simpa [sub_eq_add_neg] using h.add ((const (-1)).mul k)

theorem sum (t : Finset α) {F : α → (ι → G) → S → ℝ} (h : ∀ a, Admissible (F a)) : Admissible fun g s => ∑ a ∈ t, F a g s := by
  induction t using Finset.cons_induction with
  | empty => exact const 0
  | cons a t _ k => simpa using (h a).add k

theorem prod (t : Finset α) {F : α → (ι → G) → S → ℝ} (h : ∀ a, Admissible (F a)) : Admissible fun g s => ∏ a ∈ t, F a g s := by
  induction t using Finset.cons_induction with
  | empty => exact const 1
  | cons a t _ k => simpa using (h a).mul k

theorem comp (h : Admissible F) (f : S' → S) (e : ∀ (γ : ι → Γ) s, f (γ • s) = γ • f s) : Admissible fun g s => F g (f s) :=
  ⟨by simp [e, h.smul], fun _ => h.2 _, fun _ => h.3 _⟩

end Admissible

def affineOn (p : Pt ι → Prop) : Submodule ℝ (Pt ι → ℝ) where
  carrier := {f | AffineOn p f}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, add_mem a b, by simp +contextual [e, f]⟩
  smul_mem' c _ := fun ⟨_, a, e⟩ => ⟨_, Submodule.smul_mem _ c a, by simp +contextual [e]⟩

namespace AffineOn

variable {p q : Pt ι → Prop} {f g : Pt ι → ℝ}

theorem congr (h : AffineOn p f) (e : ∀ x, q x → p x ∧ g x = f x) : AffineOn q g :=
  h.imp fun _ => .imp_right fun h x m => (e x m).2.trans (h x (e x m).1)

theorem mono (h : AffineOn p f) (l : ∀ x, q x → p x) : AffineOn q f := h.congr (by simpa)

theorem add (h : AffineOn p f) (k : AffineOn p g) : AffineOn p fun x => f x + g x := (affineOn p).add_mem h k

theorem sub (h : AffineOn p f) (k : AffineOn p g) : AffineOn p fun x => f x - g x := (affineOn p).sub_mem h k

theorem mul (h : AffineOn p f) (c : ℝ) : AffineOn p fun x => c * f x := (affineOn p).smul_mem c h

theorem sum (t : Finset α) {f : α → Pt ι → ℝ} (h : ∀ a, AffineOn p (f a)) : AffineOn p fun x => ∑ a ∈ t, f a x :=
  sum_fn t f ▸ (affineOn p).sum_mem fun a _ => h a

end AffineOn

theorem Together.mono {v : κ → Corner ι} {x : κ' → Pt ι} {w : κ₁ → Corner ι} {y : κ₂ → Pt ι} (h : Together v x) (a : ∀ j, ∃ k, v k = w j)
    (b : ∀ j, ∃ k, x k = y j) : Together w y := fun i => (h i).mono fun _ =>
  .imp (fun ⟨j, e⟩ => (a j).imp fun _ f => by rwa [f]) fun ⟨j, e⟩ => (b j).imp fun _ f => by rwa [f]

variable [Finite ι] {M : Mesh ι}

theorem Mesh.together {v : κ → Corner ι} {x : κ' → Pt ι} (z) (a : ∀ j, (v j).Sees z) (b : ∀ k, M.hat (x k) z ≠ 0) : Together v x :=
  fun i => (z i).isSimplex.mono (by rintro _ (⟨j, rfl⟩ | ⟨k, n⟩); exacts [(a j i).ne', (M.pos_of_hat (b k) n).ne'])

theorem Mesh.sees_lead {x z} (h : M.hat x z ≠ 0) : (lead x).Sees z := fun i => M.pos_of_hat h (Minors.sees_lead x i).ne'

variable [DecidableEq κ]

namespace Current

variable (B : Current κ M) {F F' : Kernel ι κ}

theorem congr (h : ∀ g v x, M.Spans v x → F g v x = F' g v x) : B.map F = B.map F' := by
  rw [← sub_eq_zero, ← map_sub]; exact B.null fun g v => Submodule.subset_span (.apart fun x s => sub_eq_zero.2 (h g v x s))

theorem sum (s : Finset α) (c : α → ℝ) (F : α → Kernel ι κ) : B.map (fun g v x => ∑ a ∈ s, c a * F a g v x) = ∑ a ∈ s, c a * B.map (F a) := by
  simp only [← smul_eq_mul, ← map_smul, ← map_sum]; exact B.congr (by simp)

variable (e : Fin (n + 1) ≃ Option κ)

end Current

end SteinbergRankThree.Picard.Minors
