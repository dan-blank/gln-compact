import ArtinConjecture.GaloisFields.Families.ComplexIndependence.ElementHomotopy
import ArtinConjecture.GaloisFields.Families.ComplexIndependence.MatrixHomotopy
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam Matrix
open ArtinGaloisProofs.CochainHomotopyLifting (Hq ev dd nx)
noncomputable section
namespace ArtinGaloisProofs.CochainReductionModIdeal
variable {A A' : Type} [CommRing A] [CommRing A'] {σ : A →+* A'}

structure Red (σ : A →+* A') (X : CochainComplex (ModuleCat.{0} A) ℕ) (Y : CochainComplex (ModuleCat.{0} A') ℕ) where
  q : ∀ i, X.X i →+ Y.X i
  σsurj : Function.Surjective σ
  surj : ∀ i, Function.Surjective (q i)
  smul : ∀ i (a : A) (x : X.X i), q i (a • x) = σ a • q i x
  comm : ∀ i j (x : X.X i), q j (dd X i j x) = dd Y i j (q i x)
  kernelLe : ∀ i (x : X.X i), q i x = 0 → x ∈ RingHom.ker σ • (⊤ : Submodule A (X.X i))

variable {X X₂ X₃ : CochainComplex (ModuleCat.{0} A) ℕ} {Y Y₂ Y₃ : CochainComplex (ModuleCat.{0} A') ℕ}

def Over (r : Red σ X Y) (r₂ : Red σ X₂ Y₂) (φ : X ⟶ X₂) (φ' : Y ⟶ Y₂) : Prop :=
  ∀ i x, ev φ' i (r.q i x) = r₂.q i (ev φ i x)

theorem Over.comp {r : Red σ X Y} {r₂ : Red σ X₂ Y₂} {r₃ : Red σ X₃ Y₃} {φ : X ⟶ X₂} {φ' : Y ⟶ Y₂}
    {ψ : X₂ ⟶ X₃} {ψ' : Y₂ ⟶ Y₃} (h : Over r r₂ φ φ') (h' : Over r₂ r₃ ψ ψ') : Over r r₃ (φ ≫ ψ) (φ' ≫ ψ') := by
  intro i x
  show ev ψ' i (ev φ' i (r.q i x)) = r₃.q i (ev ψ i (ev φ i x))
  rw [h, h']

theorem Over.id (r : Red σ X Y) : Over r r (𝟙 X) (𝟙 Y) := fun _ _ => rfl

end ArtinGaloisProofs.CochainReductionModIdeal
