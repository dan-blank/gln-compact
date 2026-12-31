import ForMathlib.LinearAlgebra.Determinant.MaximalDeterminantBasis

open Module Set Submodule

section Echelon

variable {L ι κ : Type*} [Field L] {m : ℕ}

structure Submodule.IsEchelonBasis (V : Submodule L (ι → L)) (e : Fin m → ι → L) (π : Fin m → ι) :
    Prop where
  mem : ∀ s, e s ∈ V
  pivot : ∀ s s', e s (π s') = if s = s' then 1 else 0
  eq_sum : ∀ v ∈ V, v = ∑ s, v (π s) • e s

theorem Submodule.exists_isEchelonBasis_entry_le_weight_div [Finite ι] {F Γ : Type*}
    [CommGroupWithZero Γ] [LinearOrder Γ] [PosMulStrictMono Γ] [ZeroLEOneClass Γ] [FunLike F L Γ]
    [MonoidWithZeroHomClass F L Γ] (V : Submodule L (ι → L)) (v : F) {r : ι → Γ}
    (pos : ∀ i, 0 < r i) :
    ∃ (e : Fin (finrank L V) → ι → L) (π : Fin (finrank L V) → ι), V.IsEchelonBasis e π ∧
      ∀ s i, v (e s i) ≤ r i / r (π s) := by
  obtain ⟨e, π, small, pivot⟩ : ∃ (e : Basis (Fin (finrank L V)) L V) (π : Fin (finrank L V) → ι),
      (∀ s i, v ((e s).1 i) * (r i)⁻¹ ≤ (r (π s))⁻¹) ∧
        ∀ s s', (e s).1 (π s') = if s = s' then 1 else 0 :=
    exists_basis_dual_entries_weighted_le v V.injective_subtype (Fintype.card_fin _) fun i ↦
      inv_pos.2 (pos i)
  have eq_sum (y) (hy : y ∈ V) : y = ∑ s, y (π s) • (e s).1 := by
    obtain ⟨c, rfl⟩ : ∃ c : _ → L, y = ∑ s, c s • (e s).1 := e.mem_submodule_iff'.1 hy
    simp [pivot]
  refine ⟨fun s ↦ e s, π, { mem s := (e s).2, pivot, eq_sum }, fun s i ↦ ?_⟩
  rw [div_eq_mul_inv, ← inv_mul_le_iff₀ (pos i), mul_comm]
  exact small s i

theorem ValuationSubring.exists_isEchelonBasis_integral (O : ValuationSubring L) [Finite ι]
    (V : Submodule L (ι → L)) :
    ∃ (m : ℕ) (e : Fin m → ι → L) (π : Fin m → ι), V.IsEchelonBasis e π ∧ ∀ s i, e s i ∈ O :=
  ⟨_, by simpa [O.valuation_le_one_iff] using
    V.exists_isEchelonBasis_entry_le_weight_div O.valuation (r := 1) fun _ ↦ zero_lt_one⟩

theorem Submodule.exists_isEchelonBasis [Finite ι] (V : Submodule L (ι → L)) :
    ∃ (m : ℕ) (e : Fin m → ι → L) (π : Fin m → ι), V.IsEchelonBasis e π := by
  obtain ⟨m, e, π, echelon, -⟩ := (⊤ : ValuationSubring L).exists_isEchelonBasis_integral V
  exact ⟨m, e, π, echelon⟩

namespace Submodule.IsEchelonBasis

variable {V : Submodule L (ι → L)} {e : Fin m → ι → L} {π : Fin m → ι} (h : V.IsEchelonBasis e π)
include h

theorem linearIndependent : LinearIndependent L e :=
  Fintype.linearIndependent_iff.2 fun c hc s ↦ by simpa [h.pivot] using congrFun hc (π s)

theorem span_eq : span L (range e) = V :=
  span_eq_of_le V (range_subset_iff.2 h.mem) fun v hv ↦
    (mem_span_range_iff_exists_fun L).2 ⟨_, (h.eq_sum v hv).symm⟩

theorem finrank_eq : finrank L V = m := by
  rw [← h.span_eq, finrank_span_eq_card h.linearIndependent, Fintype.card_fin]

end Submodule.IsEchelonBasis

end Echelon
