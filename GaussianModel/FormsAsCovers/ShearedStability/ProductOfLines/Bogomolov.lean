import GaussianModel.FormsAsCovers.ShearedStability.ShearedCentralCharge

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set Filter Topology RamanujanBound RamanujanBound.Slicing
open scoped ComplexConjugate

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]

structure Constants where
  (rows : Finset ℤ) (coeff : ℤ → ℂ) (upper : ℝ) (lower : ℤ → ℝ)

def Constants.prod {D M : Type*} (k : Constants) (row : ℤ → M → D) (ζ : D → ℂ) (E : M) : ℂ := ∑ n ∈ k.rows, k.coeff n * ζ (row n E)

variable [IsTriangulated D] [IsTriangulated M] {k : Constants} {C d y : ℝ} {row : ℤ → M → D} {σ σ' : Stability D} {τ τ' : Stability M} {E : M}

end FormsAsCovers.Shear
