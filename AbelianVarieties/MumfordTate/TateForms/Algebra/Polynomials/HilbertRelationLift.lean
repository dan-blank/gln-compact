import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Shears

open Matrix

namespace MumfordTateTateForms

theorem kHilb_pick {L Γ V : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V] {N : ℕ}
    (P : Γ → V) (w : Fin N → Module.Dual L V) (hw : LinearIndependent L fun d γ => w d (P γ)) :
    ∃ γ : Fin N → Γ, LinearIndependent L (P ∘ γ) := by
  classical
  obtain ⟨κ, ι, -, hsp, hli⟩ := exists_linearIndependent' L P
  haveI : Finite κ := hli.finite
  haveI := Fintype.ofFinite κ
  let Mx : Matrix κ (Fin N) L := fun k d => w d (P (ι k))
  have hinj : Function.Injective (Matrix.mulVecLin Mx) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h1 : ∀ v ∈ Submodule.span L (Set.range (P ∘ ι)), (∑ d, c d • w d) v = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        have := congrFun hc k
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Mx] at this
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Function.comp_apply]
        rw [← this]
        exact Finset.sum_congr rfl fun d _ => mul_comm _ _
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, hx, smul_zero]
    have h2 := Fintype.linearIndependent_iff.1 hw c (by
      funext γ
      have := h1 (P γ) (hsp ▸ Submodule.subset_span ⟨γ, rfl⟩)
      simpa [Finset.sum_apply] using this)
    funext d; exact h2 d
  have hN : N ≤ Fintype.card κ := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  let e : Fin N ↪ κ := (Fin.castLEEmb hN).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨ι ∘ e, hli.comp e e.injective⟩

end MumfordTateTateForms
