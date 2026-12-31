import AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.Model

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open Polynomial

structure LineExpansionData (O k R E : Type) [CommRing O] [Field k] [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] where
  (π : O) (p f : ℕ) (r : O →+* k) (τ : k →*₀ O) (t : R) (F : R →ₐ[O] R) (δ : Derivation O R R) (ι : LaurentSeries O →ₐ[O] E) (co : ℤ → (E →ₗ[O] O)) (lb : Option k → (R →ₐ[O] E))
end FrobeniusSlopes
end G
end PadicSections
