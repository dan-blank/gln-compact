import GaussianModel.FormsAsCovers.GenericFibre.Descent.RoofLayers
import GaussianModel.FormsAsCovers.GenericFibre.Descent.FibreFunctionAction

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound FormsAsCovers.Shear.Good

variable {C M : Type*} [Category C] [Abelian C] [Category M] [Abelian M] {δ : C → ℝ} {O P Q X : C} {A η : ℝ} {R R' : Type*} [Ring R] [Ring R'] {ξ : R}
  {S : Set R} {n : ℕ}

theorem Separated.map {Λ : Bool → R} (a : R →+* R') : Separated n Λ → Separated n fun s => a (Λ s) := fun ⟨N, k, z, h⟩ =>
  ⟨N, k, z, fun s => by simpa [apply_ite a] using congrArg a (h s)⟩

theorem Separated.half {Λ : Bool → End P} (h : Separated n Λ) (div : ∀ N : ℤ, N ≠ 0 → Mono (N • 𝟙 Q)) {t : X ⟶ P ⊞ P} {p : P ⊞ P ⟶ Q}
    (z : ∀ j ≤ n, t ≫ (both Λ ^ j : End _) ≫ p = 0) : t ≫ biprod.fst ≫ biprod.inl ≫ p = 0 := by
  obtain ⟨N, k, ne, h⟩ := h
  have := div N ne
  have e : ∑ j ∈ .range (n + 1), k j • (both Λ ^ j).asHom = biprod.map (N • 𝟙 P) (0 : P ⟶ P) := by
    have := congrArg both (show ∑ j ∈ .range (n + 1), k j • Λ ^ j = fun s => cond s (N • 1) 0 from funext fun s => by simpa using h s)
    simp only [map_sum, map_zsmul, map_pow] at this
    exact this
  have : t ≫ biprod.map (N • 𝟙 P) (0 : P ⟶ P) ≫ p = 0 := by
    rw [← e, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i m => by rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, z i (by grind), smul_zero]
  exact zero_of_comp_mono (N • 𝟙 Q) (by simpa [biprod.map_eq] using this)

variable [SemiLength C] [SemiLength M] {K : C ⥤ M} [K.Additive]

end FormsAsCovers.GenericFibreTheory
