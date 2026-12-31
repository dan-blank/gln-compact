import GaussianModel.Foundations.Existence.VonNeumannAlgebra.PartialTrace

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology Equiv

variable {N : Type} [Hermitian N] {x y p q v : N}

variable [Constants N] {A B : Sp N} {c : ℝ}

theorem exists_small (p : 0 < c) : ∃ A : Sp N, 0 < rk A ∧ rk A < c := by
  obtain ⟨x, s, z, n⟩ : ∃ x : N, IsSelfAdjoint x ∧ tr x = 0 ∧ x ≠ 0 := by
    obtain ⟨x, n⟩ := Hermitian.not_scalar (N := N)
    contrapose! n
    exact LinearMap.congr_fun (LinearMap.ext_on (f := .id) (g := τ.smulRight 1) CStarAlgebra.span_nonneg fun y (p : 0 ≤ y) => by
      simpa [τ_eq_tr (.of_nonneg p), sub_eq_zero] using n (y - tr y • 1) (by simp [IsSelfAdjoint, p.star_eq]) (by simp)) x
  rw [← CFC.posPart_sub_negPart x] at z n
  rw [map_sub, sub_eq_zero] at z
  have a : x⁺ ≠ 0 := fun h => n (by simp [h, eq_zero_of_tr (CFC.negPart_nonneg x) (by simp [← z, h])])
  have b : x⁻ ≠ 0 := fun h => a (eq_zero_of_tr (CFC.posPart_nonneg x) (by simp [z, h]))
  have pos {x : N} (h : x ≠ 0) : 0 < rank x := (rank_nonneg x).lt_of_ne' (by simpa)
  obtain ⟨m, l⟩ := exists_pow_lt_of_lt_one p (y := rank x⁺) (by have := le_rank_mul x⁺ x⁻; simp at this; linarith [pos b])
  suffices ∃ y : N, rank y = rank x⁺ ^ m from let ⟨y, e⟩ := this; ⟨im y, by simp [e, l, pow_pos (pos a)]⟩
  clear l
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m h =>
    obtain ⟨y, e⟩ := h
    obtain ⟨S, c, m⟩ := exists_alg y
    obtain ⟨g, -, k⟩ := exists_move_off x⁺ Set.countable_empty c (by simp)
    exact ⟨_, (rank_mul_of_disjoint m k disjoint_compl_right).trans (by simp [e, pow_succ])⟩

end GaussianFoundations.Existence
