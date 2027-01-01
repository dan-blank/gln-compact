import GaussianModel.Foundations.Existence.VonNeumannAlgebra.PolarDecomposition

noncomputable section
namespace GaussianFoundations.Existence.Model
open Filter Topology Submodule Function
open scoped InnerProductSpace ComplexOrder
variable {N M : Type} [TracialVonNeumannAlgebra N] [TracialVonNeumannAlgebra M] {r s t : Set N} {x y z : N} {a : ℕ → N}

abbrev hilbert (s : Set N) : Submodule ℂ (L2 N) := ((span ℂ s).map (toL2 (N := N)).toLinearMap).topologicalClosure

def Spans (s : Set N) (x : N) : Prop := toL2 x ∈ hilbert s

theorem spans_iff_closure : Spans s x ↔ toL2 x ∈ closure (toL2 '' (span ℂ s : Set N)) := .rfl
namespace Spans

theorem mem (h : x ∈ s) : Spans s x := spans_iff_closure.2 (subset_closure ⟨x, subset_span h, rfl⟩)
theorem zero : Spans s 0 := by simp [Spans]
theorem add (h : Spans s x) (k : Spans s y) : Spans s (x + y) := by rw [Spans, map_add]; exact add_mem h k
theorem smul (c : ℂ) (h : Spans s x) : Spans s (c • x) := by rw [Spans, _root_.map_smul]; exact smul_mem _ c h
theorem conv (h : ∀ n, Spans s (a n)) (k : Conv atTop a x) : Spans s x := (isClosed_topologicalClosure _).mem_of_tendsto k (.of_forall h)

@[elab_as_elim] theorem induction {p : N → Prop} (h : Spans s x) (mem : ∀ x ∈ s, p x) (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (c : ℂ) x, p x → p (c • x)) (conv : ∀ (a : ℕ → N) x, (∀ n, p (a n)) → Conv atTop a x → p x) : p x := by
  obtain ⟨v, m, t⟩ := mem_closure_iff_seq_limit.1 (spans_iff_closure.1 h)
  choose a m e using m
  exact conv a x (fun n => span_induction mem zero (fun x y _ _ => add x y) (fun c x _ => smul c x) (m n)) (by simpa [Conv, e])

theorem map (h : Spans s x) {t : Set M} (f : N →ₗ[ℂ] M) (c : ∀ (a : ℕ → N) x, Conv atTop a x → Conv atTop (fun n => f (a n)) (f x))
    (k : ∀ x ∈ s, Spans t (f x)) : Spans t (f x) :=
  h.induction k (by simpa using zero) (fun _ _ h k => by simpa using h.add k) (fun c _ h => by simpa using h.smul c) fun a x h t => conv h (c a x t)

theorem trans (h : Spans s x) (k : ∀ x ∈ s, Spans t x) : Spans t x := h.map .id (fun _ _ => id) k
theorem mono (h : Spans s x) (l : s ⊆ t) : Spans t x := h.trans fun _ m => mem (l m)

theorem mul (h : Spans s x) (k : Spans t y) (m : ∀ x ∈ s, ∀ y ∈ t, x * y ∈ r) : Spans r (x * y) :=
  h.map (.mulRight ℂ y) (fun _ _ t => t.mul_const y) fun x h => k.map (.mulLeft ℂ x) (fun _ _ t => t.const_mul x) fun y k => mem (m x h y k)

end Spans

variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

end GaussianFoundations.Existence.Model
