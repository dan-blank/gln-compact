import ForMathlib.LinearAlgebra.BaseChange.RealSpan

noncomputable section

namespace Matrix

variable {ι κ : Type}

def vecEquiv (ι R : Type) [CommSemiring R] : Matrix ι ι R ≃ₗ[R] (ι × ι → R) :=
  .ofBijective ⟨⟨vec, vec_add⟩, vec_smul⟩ vec_bijective

@[simp]
theorem vecEquiv_apply {ι R : Type} [CommSemiring R] (a : Matrix ι ι R) : vecEquiv ι R a = vec a :=
  rfl

end Matrix
