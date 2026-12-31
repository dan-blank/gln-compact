import GaussianModel.FormsAsCovers.Boundary.Whittaker.PiatetskiShapiroShalika

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp Grand.Cusp.Bessel
variable {E : Type} [Field E] {n : ℕ}

theorem exists_row_eq {ξ : Fin n → E} (ne : ξ ≠ 0) (l) : ∃ γ : GL (Fin n) E, Pi.single l 1 ᵥ* γ.1 = ξ := by
  have move (i) (η : Fin n → E) (ne : η i ≠ 0) : ∃ γ : GL (Fin n) E, Pi.single i 1 ᵥ* γ.1 = η :=
    ⟨.mkOfDetNeZero (updateRow 1 i η) (by simpa [← cramer_transpose_apply]), by simp; exact updateRow_self⟩
  obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨a, ea⟩ := move l 1 one_ne_zero
  obtain ⟨b, eb⟩ := move i 1 one_ne_zero
  obtain ⟨c, ec⟩ := move i ξ ne
  exact ⟨a * (b⁻¹ * c), by rw [Units.val_mul, ← vecMul_vecMul, ea, ← eb, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_left, ec]⟩

variable [NumberField E]

theorem rat_single (i : Fin n) : rat (Pi.single i (1 : E)) = Pi.single i 1 := by ext1 j; by_cases h : j = i <;> simp [h]

end FormsAsCovers.Boundary.Whittaker
