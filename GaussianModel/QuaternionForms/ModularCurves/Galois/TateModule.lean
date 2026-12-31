import GaussianModel.QuaternionForms.ModularCurves.Galois.CohomologyLattice
import GaussianModel.QuaternionForms.ModularCurves.Galois.Valuations

noncomputable section
namespace QuaternionForms.Modular
open CongruenceSubgroup Finset Filter Topology Matrix
open GaussianFoundations.Motives (GalQ Qbar IsFrobenius InInertia)

variable {N r ℓ n p : ℕ} [Fact ℓ.Prime]

variable [NeZero N] {χ χ' : Gamma0 N → ℂ}

theorem Conj.exists_algebraic {σ} (c : Conj σ χ χ') : ∃ w w', Has χ w ∧ Has χ' w' ∧ ex w' = mapCoeff σ (ex w) ∧ ∀ α, ∃ x, embed x = (ex w).coeff α := by
  have ⟨_, _, h, _⟩ := c
  obtain ⟨w, h, fin⟩ := h.exists_finite
  obtain ⟨w', k, e⟩ := c.exists_has h
  exact ⟨w, w', h, k, e, fun α => exists_embed <| algebraic_of_finite ((fin.image (·.coeff α)).subset (Set.range_subset_iff.2 fun σ => ⟨_, ⟨σ, rfl⟩, rfl⟩))⟩

theorem Conj.congr {σ τ} (c : Conj σ χ χ') (e : ∀ x, σ (embed x) = τ (embed x)) : Conj τ χ χ' :=
  let ⟨w, w', h, k, c, a⟩ := c.exists_algebraic; ⟨w, w', h, k, by ext α; obtain ⟨x, a⟩ := a α; simp [c, ← a, e]⟩

end QuaternionForms.Modular
