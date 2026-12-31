import AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.LineExpansions

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open Polynomial

structure Cu (O k R E W Z : Type) [CommRing O] [CommRing R] [CommRing E] [Algebra O E] [CommRing W] [Algebra O W] [Algebra R W] where
  (pb : PowerBasis R W) (f : O[X][X]) (F : W →ₐ[O] W) (δ : Derivation O W W) (β : Finset k) (x y : Z → k) (fr : Z ≃ Z) (l : Z → (W →ₐ[O] E))
end FrobeniusSlopes
end G
end PadicSections
