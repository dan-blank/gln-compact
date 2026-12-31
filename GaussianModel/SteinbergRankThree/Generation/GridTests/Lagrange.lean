import GaussianModel.SteinbergRankThree.Generation.LeafTests

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Patch
open Half Submodule
open scoped NNReal

variable [Datum] {𝕜 : Coef} {X ι G : Type} {m M : Submodule 𝕜.int (X → Cl)} {f g : X → Cl} {t τ t' τ' : ι → X → Cl}

scoped instance (priority := high) : Algebra 𝕜.int (X → Cl) := inferInstance
scoped instance (priority := high) : IdemCommSemiring (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : IdemSemiring (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : CommSemiring (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : CommMonoid (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : Monoid (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : MulLeftMono (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : MulRightMono (Submodule 𝕜.int (X → Cl)) := inferInstance
scoped instance (priority := high) : IsScalarTower 𝕜.int (X → Cl) (X → Cl) := inferInstance

def ind (u : X → G) (w : G) : X → Cl := (u ⁻¹' {w}).indicator 1

variable {L j N e a : ℕ} {ζ : 𝕜.int} {V : X → Cl} {v η δ : Fin 2 → X → Cl}
  (hV : V ∈ m) (hv : ∀ i, v i ∈ m) (he : e = gridDegree ℓ 4 j (2 * N)) (ha : (L + 1) * e + 2 * (L + j) * N ≤ a)
include hV hv he ha

end SteinbergRankThree.CoordinateGeneration.Patch
