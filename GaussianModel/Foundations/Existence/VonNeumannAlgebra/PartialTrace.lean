import GaussianModel.Foundations.Existence.VonNeumannAlgebra.ConditionalExpectation
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Subspace

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology Equiv Set
variable {N : Type} [Hermitian N] {x y z : N} {S T R : Set Site} {g h : Perm Site}

theorem move_move (g h : Perm Site) (x : N) : move g (move h x) = move (g * h) x := by rw [map_mul]; rfl
@[gcongr] theorem alg_mono (l : S ⊆ T) : alg (N := N) S ≤ alg T := fun _ ⟨R, k, e⟩ => ⟨R, k.trans l, e⟩
theorem move_fixed (m : x ∈ alg S) (f : ∀ s ∈ S, g s = s) : move g x = x := let ⟨_, l, _, e⟩ := m; e g fun s k => f s (l k)

theorem exists_countable_alg (m : x ∈ alg S) : ∃ T ⊆ S, T.Countable ∧ x ∈ alg T := let ⟨T, l, c, e⟩ := m; ⟨T, l, c, T, le_rfl, c, e⟩
theorem move_congr (m : x ∈ alg S) (e : ∀ s ∈ S, g s = h s) : move g x = move h x := by
  nth_rw 2 [← move_fixed (g := h⁻¹ * g) m (by simp +contextual [e])]; rw [move_move, mul_inv_cancel_left]

theorem move_mem (m : x ∈ alg S) (g : Perm Site) : move g x ∈ alg (g '' S) :=
  let ⟨T, l, c, m⟩ := exists_countable_alg m
  ⟨g '' T, image_mono l, c.image g, fun h f => (move_move ..).trans (move_congr m fun s k => f _ ⟨s, k, rfl⟩)⟩

@[simp] theorem move_mem_iff : move g x ∈ alg (g '' S) ↔ x ∈ alg S :=
  ⟨fun m => by simpa [move_move, ← image_comp, -map_inv] using move_mem m g⁻¹, (move_mem · g)⟩

instance : IsVonNeumannSubalgebra (alg (N := N) S) := ⟨fun t m => by
  choose T l c m using fun n => exists_countable_alg (m n)
  exact ⟨_, iUnion_subset l, countable_iUnion c, fun g f =>
    (t.map (τ_move g)).eq t (.of_forall fun n => move_fixed (alg_mono (subset_iUnion T n) (m n)) f)⟩⟩

variable [Constants N] {A B : Sp N}

end GaussianFoundations.Existence
