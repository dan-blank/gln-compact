import GaussianModel.SteinbergRankThree.PadicHalfSpace.Simplices.Panels
import Mathlib.LinearAlgebra.Matrix.Transvection

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Pointwise Matrix
open Function Set Filter Hs

variable [Datum]

namespace Vertex

variable {u v w : Vertex} {S : Set Vertex}

open Matrix in
theorem mem_subgroup_of_rotation_of_panel_stabiliser {H : Subgroup (GL (Fin 3) ℚ_[ℓ])} (r : rotationAt ℓ ∈ H)
    (h : ∀ k, corner k 0 = corner 1 0 → corner k 2 = corner 1 2 → k ∈ H) (g) : g ∈ H := by
  let M := H.toSubmonoid.map (Units.coeHom _)
  suffices g.1 ∈ M from let ⟨k, m, e⟩ := this; Units.ext e ▸ m
  have of {m n} (a : m ∈ M) (e : m = n) : n ∈ M := e ▸ a
  have int (m : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (k : ((∀ i j, ‖m i j‖ ≤ 1) ∧ ‖m.det‖ = 1) ∧ ‖m 0 2‖ < 1 ∧ ‖m 1 2‖ < 1) : m ∈ M :=
    have q := (mem_maximalAt (k := .mkOfDetNeZero m (norm_ne_zero_iff.1 (by simp [k.1.2])))).2 k.1
    ⟨_, h _ (by simp [corner_zero, (mem_maximalAt_iff_origin.1 q).1]) ((corner_two_iff q).2 k.2), rfl⟩
  have n := NeZero.ne (ℓ : ℚ_[ℓ])
  have ρ : !![0, 0, (ℓ : ℚ_[ℓ]); 1, 0, 0; 0, 1, 0] ∈ M := ⟨_, r, rfl⟩
  have ρ' : !![0, 1, 0; 0, 0, 1; (ℓ : ℚ_[ℓ])⁻¹, 0, 0] ∈ M :=
    ⟨_, H.inv_mem r, Units.inv_eq_of_mul_eq_one_right (by simp [val_rotationAt, one_fin_three, n])⟩
  clear_value M
  have σ := int !![0, 1, 0; 1, 0, 0; 0, 0, 1] (by simp [Fin.forall_fin_succ, det_fin_three])
  have τ : !![1, 0, 0; 0, 0, 1; 0, 1, 0] ∈ M := of (mul_mem (mul_mem ρ σ) ρ') (by simp [n])
  have s {m} (a : m ∈ M) := mul_mem (mul_mem σ a) σ
  have t {m} (a : m ∈ M) := mul_mem (mul_mem τ a) τ
  have p (k : ℤ) : !![(ℓ : ℚ_[ℓ]) ^ k, 0, 0; 0, 1, 0; 0, 0, 1] ∈ M := by
    induction k with
    | zero => exact of M.one_mem (by simp [one_fin_three])
    | succ k a => exact of (mul_mem a (mul_mem (mul_mem ρ τ) σ)) (by simp [zpow_add_one₀ n])
    | pred k a => exact of (mul_mem a (mul_mem (mul_mem σ τ) ρ')) (by simp [zpow_sub_one₀ n])
  have d {c : ℚ_[ℓ]} (z : c ≠ 0) : !![c, 0, 0; 0, 1, 0; 0, 0, 1] ∈ M := by
    obtain ⟨u, k, e, rfl⟩ : ∃ (u : ℚ_[ℓ]) (k : ℤ), ‖u‖ = 1 ∧ u * (ℓ : ℚ_[ℓ]) ^ k = c := ⟨_, c.valuation,
      by rw [norm_div, Padic.norm_p_zpow, ← Padic.norm_eq_zpow_neg_valuation z, div_self (by simpa)], div_mul_cancel₀ _ (zpow_ne_zero _ n)⟩
    exact of (mul_mem (int !![u, 0, 0; 0, 1, 0; 0, 0, 1] (by simp [Fin.forall_fin_succ, det_fin_three, e])) (p k)) (by simp)
  refine diagonal_transvection_induction_of_det_ne_zero (· ∈ M) _ g.det_ne_zero (fun D z => ?_) (fun ⟨i, j, k, c⟩ => ?_) fun _ _ _ _ => mul_mem
  · have d (i) : _ := d (Finset.prod_ne_zero_iff.1 (det_diagonal (d := D) ▸ z) i (by simp))
    exact of (mul_mem (mul_mem (d 0) (s (d 1))) (t (s (d 2)))) (by rw [eta_fin_three (diagonal D)]; simp)
  have a : !![1, 0, 0; c, 1, 0; 0, 0, 1] ∈ M := by
    rcases eq_or_ne c 0 with rfl | z
    · exact d one_ne_zero
    exact of (mul_mem (mul_mem (d (inv_ne_zero z)) (int !![1, 0, 0; 1, 1, 0; 0, 0, 1] (by simp [Fin.forall_fin_succ, det_fin_three]))) (d z))
      (by simp [z])
  rw [TransvectionStruct.toMatrix_mk, eta_fin_three (transvection i j c), transvection]
  fin_cases i <;> fin_cases j <;> simp at k ⊢
  exacts [by simpa using s a, by simpa using t (s a), a, by simpa using s (t (s a)), by simpa using t a, by simpa using s (t a)]

theorem gallery {p : Vertex → Vertex → Vertex → Prop} (a : ∀ u v w, p u v w → p v w u) (b : ∀ u v w, p u v w → p v u w)
    (c : ∀ u v w x, IsChamber u v w → IsChamber u v x → p u v w → p u v x) (h : IsChamber u v w) (k : p u v w) :
    ∀ u v w, IsChamber u v w → p u v w := by
  let P (s) := p (corner s 2) (corner s 0) (corner s 1)
  let H : Subgroup (GL (Fin 3) ℚ_[ℓ]) :=
    { carrier := {g | ∀ s, P (s * g) ↔ P s}
      one_mem' := by simp
      mul_mem' := fun a b s => by rw [← mul_assoc, b, a]
      inv_mem' := fun a s => by rw [← a, inv_mul_cancel_right] }
  have all : ∀ g, g ∈ H := by
    refine mem_subgroup_of_rotation_of_panel_stabiliser (fun s => ?_) fun k x y s => ?_
    · simp only [P, corner_rotation]; exact ⟨fun h => a _ _ _ (a _ _ _ h), a _ _ _⟩
    have i := (isChamber_corner s).rotate.rotate
    have j := (isChamber_corner (s * k)).rotate.rotate
    simp only [P, ← smul_corner s k, x, y, ← corner_eq_smul] at j ⊢
    exact ⟨c _ _ _ _ j i, c _ _ _ _ i j⟩
  have e {u v w} (h : IsChamber u v w) : p u v w ↔ P 1 := by
    obtain ⟨s, e⟩ | ⟨s, e⟩ := h.exists_corner <;> rw [← all s 1] <;> simp only [P, one_mul, e]
    exacts [⟨fun h => a _ _ _ (a _ _ _ h), a _ _ _⟩, ⟨fun h => b _ _ _ (a _ _ _ h), fun h => b _ _ _ (a _ _ _ h)⟩]
  exact fun _ _ _ i => (e i).2 ((e h).1 k)

end Vertex
end SteinbergRankThree.Half
