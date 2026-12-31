import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.AutomaticContinuity

noncomputable section

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology P.Disc IsLocalRing TensorProduct

variable {p : ℕ} [Fact p.Prime] {O R A C ι : Type} [CommRing O] [Algebra O (PadicAlgCl p)] [CommRing R] [Algebra O R]
  [CommRing A] [Algebra (PadicAlgCl p) A] [NormedField C] [NormedAlgebra (PadicAlgCl p) C]

variable [hO : IsInt p O] {X : Set (R →ₐ[O] PadicAlgCl p)}

variable [CA.IsCNL O] [IsDomain O] [CA.IsCNL R] [Nonempty (R →ₐ[O] O)]

def pair (l : A →ₗ[PadicAlgCl p] C) : A ⊗[PadicAlgCl p] C →ₗ[PadicAlgCl p] C := LinearMap.mul' _ C ∘ₗ l.rTensor C

@[simp] theorem pair_tmul (l : A →ₗ[PadicAlgCl p] C) (a c) : pair l (a ⊗ₜ c) = l a * c := rfl

variable {f : R →+* A} {φ ψ : (R →ₐ[O] PadicAlgCl p) → C} {v w : A ⊗[PadicAlgCl p] C}

variable (hf : ∀ l : A →ₗ[PadicAlgCl p] C, Lin p O fun a => l (f a))
include hf

end ArtinSoluble.D.BoundaryPointRing
