import GaussianModel.SteinbergRankThree.Shimura.Defs

noncomputable section
namespace SteinbergRankThree.Separation
open Filter Topology GaussianFoundations.Ideles
open scoped MatrixGroups

def slope (p : ℕ) [Fact p.Prime] : SL(3, ℚ_[p]) := ⟨Matrix.diagonal ![(p : ℚ_[p]) ^ 2, (p : ℚ_[p])⁻¹, (p : ℚ_[p])⁻¹], by
  have : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp [Fin.prod_univ_three]; field_simp⟩

variable [Datum]

end SteinbergRankThree.Separation
