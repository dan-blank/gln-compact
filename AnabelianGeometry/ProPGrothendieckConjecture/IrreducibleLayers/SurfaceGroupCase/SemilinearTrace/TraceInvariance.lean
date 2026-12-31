import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FoxMatrixStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.OperatorExistence

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module
open ProPGrothendieck.SurfaceGroupOuterActions (matrixRepTensor continuous_matrixRepTensor)
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {E D : Type} [Group E] [CommRing D] [Algebra ℚ_[p] D] (ζ : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (E →* Matrix ι ι ℚ_[p]) → Matrix ι ι D)
  {V V' V'' W W' W'' : Type} [AddCommGroup V] [Module ℚ_[p] V] [Module.Finite ℚ_[p] V] [AddCommGroup V'] [Module ℚ_[p] V'] [Module.Finite ℚ_[p] V'] [AddCommGroup V''] [Module ℚ_[p] V''] [Module.Finite ℚ_[p] V'']
  [AddCommGroup W] [Module ℚ_[p] W] [Module D W] [IsScalarTower ℚ_[p] D W] [AddCommGroup W'] [Module ℚ_[p] W'] [Module D W'] [IsScalarTower ℚ_[p] D W']
def dualRepMatrixHom (ρ : E →* End ℚ_[p] V) : E →* Matrix (Fin (finrank ℚ_[p] V)) (Fin (finrank ℚ_[p] V)) ℚ_[p] where
  toFun e := (LinearMap.toMatrix (finBasis ℚ_[p] V) (finBasis ℚ_[p] V) (ρ e⁻¹))ᵀ
  map_one' := by simp
  map_mul' a b := by simp [LinearMap.toMatrix_mul]
def J2F [TopologicalSpace E] : Prop := ζ Unit 1 = 1 ∧ ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (ρ : E →* Matrix ι ι ℚ_[p]) (ρ' : E →* Matrix κ κ ℚ_[p]), Continuous ρ → Continuous ρ' →
  (∀ A : Matrix κ ι ℚ_[p], (∀ e, A * ρ e = ρ' e * A) → A.map (algebraMap _ D) * ζ ι ρ = ζ κ ρ' * A.map (algebraMap _ D)) ∧ ζ _ (matrixRepTensor ρ ρ') = ζ ι ρ ⊗ₖ ζ κ ρ'
variable {ζ} {ρ : E →* End ℚ_[p] V} {ρ' : E →* End ℚ_[p] V'} {ρ'' : E →* End ℚ_[p] V''}
variable [TopologicalSpace E] (h : J2F ζ) (c : Continuous (dualRepMatrixHom ρ))
include h c
omit c
variable {R n : Type} [CommRing R] [Algebra ℚ_[p] R] [Module.Finite ℚ_[p] R] [Fintype n] [DecidableEq n] (σ : E →* (R ≃ₐ[ℚ_[p]] R))
end ProPGrothendieck.IR
