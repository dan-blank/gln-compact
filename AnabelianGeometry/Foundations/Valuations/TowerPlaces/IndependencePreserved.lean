import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.BasisExpansion

noncomputable section

namespace PadicSections
namespace G

theorem coeff_eq_zero_of_sum_algebraMap_mul_eq_zero {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F]
    (hB : IsBaseChangeFunctionField k L A F) {m : ℕ} (e : Fin m → A) (he : LinearIndependent k e) (ℓ : Fin m → L)
    (h0 : ∑ j, algebraMap A F (e j) * algebraMap L F (ℓ j) = 0) : ∀ j, ℓ j = 0 := by
  obtain ⟨s, lam, d, hlam, hd⟩ := exists_linearIndependent_expansion (k := k) ℓ
  have hsum : ∑ γ, (∑ j, d j γ • e j) • algebraMap L F (lam γ) = 0 := by
    rw [← h0]
    simp only [hd, map_sum, Finset.mul_sum, Finset.sum_mul, Algebra.smul_def, map_mul,
      hB.2.2.2.2.1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hA := (Fintype.linearIndependent_iff.1 (hB.2.2.2.2.2.1 (Fin s) lam hlam)) _ hsum
  have hdj : ∀ j γ, d j γ = 0 := fun j γ =>
    (Fintype.linearIndependent_iff.1 he) (fun j => d j γ) (hA γ) j
  intro j
  rw [hd j]
  simp [hdj]

end G
end PadicSections
