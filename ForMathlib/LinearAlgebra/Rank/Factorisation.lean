import ForMathlib.LinearAlgebra.Subspace.Avoidance
import ForMathlib.LinearAlgebra.MatrixPolynomial
import ForMathlib.LinearAlgebra.Rank.Basic
import ForMathlib.LinearAlgebra.Determinant.Bounds
import ForMathlib.Polynomial.Multivariate.TotalDegree

namespace Matrix

variable {K m n r : Type*} [Field K] [Fintype m] [Fintype n] [Fintype r] {M : Matrix m n K}

variable [DecidableEq r]

theorem exists_range_mulVecLin_eq {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (L : Submodule R (κ → R)) :
    ∃ ψ : Matrix κ κ R, LinearMap.range ψ.mulVecLin = L := by
  obtain ⟨f⟩ : Nonempty (Fin (Module.finrank R L) ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using L.finrank_le)
  let g := (Module.finBasis R L).equivFun.symm.toLinearMap ∘ₗ LinearMap.funLeft R R f
  have surj : Function.Surjective g := (Module.finBasis R L).equivFun.symm.surjective.comp
    (LinearMap.funLeft_surjective_of_injective R R f f.injective)
  refine ⟨LinearMap.toMatrix' (L.subtype ∘ₗ g), ?_⟩
  rw [← toLin'_apply', toLin'_toMatrix',
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr surj), L.range_subtype]

end Matrix
