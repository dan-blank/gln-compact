import Mathlib
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace ArtinGaloisProofs.f5lem5

variable {R : Type} [CommRing R] [HasFiniteBiproducts (CochainComplex (ModuleCat R) ℕ)]

noncomputable def degIso {J : Type} [Fintype J] (C : J → CochainComplex (ModuleCat R) ℕ) (k : ℕ) :
    (⨁ C).X k ≅ ModuleCat.of R (∀ j, (C j).X k) :=
  (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) k).mapBiproduct C ≪≫
    ModuleCat.biproductIsoPi _

theorem deg_zero {J : Type} [Fintype J] (C : J → CochainComplex (ModuleCat R) ℕ) (k : ℕ)
    (h : ∀ j, IsZero ((C j).X k)) : IsZero ((⨁ C).X k) := by
  refine IsZero.of_iso ?_ (degIso C k)
  rw [ModuleCat.isZero_iff_subsingleton]
  have : ∀ j, Subsingleton ((C j).X k) := fun j => ModuleCat.isZero_iff_subsingleton.mp (h j)
  infer_instance

end ArtinGaloisProofs.f5lem5
