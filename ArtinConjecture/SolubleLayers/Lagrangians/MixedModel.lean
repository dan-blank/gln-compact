import ArtinConjecture.SolubleLayers.Lagrangians.Heisenberg
import ArtinConjecture.SolubleLayers.Lagrangians.HermitianTensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset Module
open scoped Classical
variable {F R W V E Ω : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing R]
  [AddCommGroup W] [Module F W] [Herm F W] [Fintype W] [AddCommGroup V] [Module F V] [Herm F V] [Fintype V]
  [AddCommGroup E] [Module F E] [Herm F E] [Fintype E] [AddCommGroup Ω] [Module R Ω]
  {ψ : Psi F R} (T : Tens F W V E) (H : Heis E Ω ψ) {A : Submodule F W} {b : ℕ} {φ v : Ω}

def transvection₂ {y : V} (hy : ⟪y, y⟫ = 0) (c : skewAdjoint F) : Uni F V :=
  Uni.of (LinearMap.id + c.1⁻¹ • (hermitianFormLinearLeft y).smulRight y : V →ₗ[F] V) fun x z => by simp [hy]; ring
@[simp] lemma transvection₂_apply {y : V} (hy : ⟪y, y⟫ = 0) (c : skewAdjoint F) (x : V) : (transvection₂ hy c).1 x = x + c.1⁻¹ • ⟪x, y⟫ • y := rfl

def hsum (A : MaximalIsotropic F W) (v : Ω) : Ω := ∑ B : MaximalIsotropic F V, H.proj (T.lag A B) v

def hvec (v : Ω) : Ω := hsum T H (Classical.arbitrary _) v

variable (hW : finrank F W = 2 * b + 1) (hV : finrank F V = 2 * b + 1) (hv : H.Inv v)
include hW hV hv
end ArtinSoluble.T.Weil
